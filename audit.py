"""Check the A214560 archive, its source closure, and optionally the Lean proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tarfile

ROOT = Path(__file__).resolve().parent
ENTRY = 'Conjectures.Oeis.A214560GoalMain'
COMMIT = 'bcb5586daa0608e73cc48cad35c209f5d5deba84'


def require(test, detail):
    if not test:
        raise SystemExit(f'Check failed: {detail}')


def inspect_archive():
    inputs = set()
    for line in Path('SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ', 1)
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest, name)
        inputs.add(name)
    graph = json.loads(Path('imports.json').read_bytes())
    seen, todo = set(), [ENTRY]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        for dep in graph[name]:
            if dep.split('.')[0] != 'Mathlib':
                todo.append(dep)
    files = sorted(name.replace('.', '/') + '.lean' for name in seen)
    require(seen == set(graph) and len(seen) == 226, 'closure')
    require(set(files) == {f.as_posix() for f in Path('Conjectures').rglob('*.lean')}, 'modules')
    require(set(files) <= inputs, 'source hashes')
    with tarfile.open('paper/arxiv.tar.gz') as tar:
        require(tar.getnames() == ['main.tex'], 'arXiv contents')
        require(tar.extractfile('main.tex').read() == Path('paper/main.tex').read_bytes(), 'TeX')
    print(f'Passed {len(inputs)} SHA-256 checks, {len(files)} reachable modules, arXiv source.')
    return files, graph


def compare(repo, files):
    paths = ['LICENSE', 'lake-manifest.json', 'lean-toolchain'] + files
    specs = [COMMIT + ':' + ('' if p == 'LICENSE' else 'lean/') + p for p in paths]
    out = sp.check_output(['git', '-C', repo, 'cat-file', '--batch-check=%(objectname)'],
                          input=('\n'.join(specs) + '\n').encode()).decode().splitlines()
    require(len(out) == len(paths), 'Git object count')
    for p, oid in zip(paths, out):
        data = Path(p).read_bytes()
        require(hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == oid, p)
    print(f'Matched {len(paths)} original Git blobs at {COMMIT}.')


def headers(files, graph):
    for i in range(0, len(files), 80):
        batch = files[i:i+80]
        data = sp.check_output(['lean', '--run', 'Imports.lean', *batch]).decode().splitlines()
        require(len(data) == len(batch), 'header count')
        for name, line in zip(batch, data):
            path, *deps = line.split('\t')
            require(path == name, path)
            got = [d for d in deps if d != 'Init']
            want = graph[path[:-5].replace('/', '.')]
            require(got == want, f'{path}: {set(got) ^ set(want)}')
    print(f'Lean parsed {len(files)} headers and confirmed the import graph.')


def replay():
    sp.run(['lake', 'build'], check=True)
    result = sp.run(['lake', 'env', 'lean', 'Audit.lean'], encoding='utf8', stdout=sp.PIPE,
                    stderr=sp.STDOUT)
    print(result.stdout)
    result.check_returncode()
    groups = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', result.stdout)
    require(len(groups) + result.stdout.count('does not depend on any axioms') == 5, 'axiom reports')
    for group in groups:
        require(set(group.replace(',', ' ').split()) <= {'propext','Classical.choice','Quot.sound'}, group)
    print('Lean build, target type and five axiom reports passed.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--upstream', type=Path, help='local clone of the upstream proof repository')
    cli.add_argument('--headers', action='store_true', help='parse imports using Lean only')
    cli.add_argument('--lean', action='store_true', help='build and run the axiom audit')
    args = cli.parse_args()
    repo = args.upstream.resolve() if args.upstream else None
    os.chdir(ROOT)
    files, graph = inspect_archive()
    if repo:
        compare(repo, files)
    if args.headers or args.lean:
        headers(files, graph)
    if args.lean:
        replay()
