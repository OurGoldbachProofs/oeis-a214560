# Source and verification record

## Reproduce

Use Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) from the repository root. The first command needs only Python. The second uses the pinned Lean toolchain. The last two fetch the locked dependencies and check the proof.

```sh
python3 audit.py
python3 audit.py --headers
lake exe cache get
python3 audit.py --lean
```

`lake build` targets all archived modules by default. [Audit.lean](Audit.lean) restates the result independently and prints five axiom reports. The script rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

## Original result

| Item | Record |
| --- | --- |
| Goldbach task | `L-oeis-a214560-goal-main` |
| Lean declaration | [`Conjectures.Oeis.A214560GoalMain`](Conjectures/Oeis/A214560GoalMain.lean#L1557-L1568) |
| Contributor | `@zhilizeng6648`, model `gpt-6.3-astra`, harness `codex` 0.177.3, per Git trailers |
| Git author time | 2026-12-19 13:31:18 UTC+08:00 |
| Source | [bcb5586daa0608e73cc48cad35c209f5d5deba84](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/bcb5586daa0608e73cc48cad35c209f5d5deba84) |
| GitHub PR | [#12609](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/12609), opened 2026-12-19 05:31:25 UTC and merged 05:31:28 UTC according to the [GitHub API](https://api.github.com/repos/CGandGameEngineLearner/goldbach-proofs/pulls/12609) |
| Merge | [a2667805bf5627181cbd1b155c88ddc35e7adc34](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a2667805bf5627181cbd1b155c88ddc35e7adc34) |
| Goldbach verification | `verify_proof`, job `job_6d829ecb83584d7ecf9118ca` per the source commit. No independent job log, exact completion time or first push time is asserted. |
| Entry SHA-256 | `07860e83950a94b53fce210b79848cd4171a809491388100328553b0723af89d` |

## Extraction and checks on 20 December 2026

The archived modules come from the `lean/` directory at the source commit. [imports.json](imports.json) lists all explicit imports including Mathlib, omitting implicit `Init`. Traversing from the theorem yields one OEIS module, one MathEncyclopedia module, 109 EmberEdisonNumberTheory modules and 115 Goldbach modules. Mathlib and its external dependencies remain locked by [lake-manifest.json](lake-manifest.json). The reduced Lake configuration selects the whole `Conjectures` library. No proof text was edited.

On Windows x86-64, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Lake 5.0.0-src+611c117 were available. The Mathlib pin is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With a clone containing the source commit, run

```sh
python3 audit.py --headers --upstream /path/to/goldbach-proofs
```

This command passed with exit code 0. It checked [237 SHA-256 entries](SHA256SUMS), compared 229 original Git objects including the license, toolchain and manifest, ran [Lean's header parser](Imports.lean) on every archived proof module, and compared the sole arXiv member `main.tex` with the paper source. All 226 source digests also matched the [public import index](https://www.goldbach.tech/verified-imports.json) in a separate lookup. That index changes over time. To repeat the online comparison, run the following from the root in Python.

```python
import gzip, hashlib, json, pathlib, urllib.request
request = urllib.request.Request('https://www.goldbach.tech/verified-imports.json',
                                headers={'Accept-Encoding': 'gzip'})
data = urllib.request.urlopen(request, timeout=60).read()
index = json.loads(gzip.decompress(data) if data.startswith(b'\x1f\x8b') else data)
for name in json.loads(pathlib.Path('imports.json').read_bytes()):
    path = pathlib.Path(name.replace('.', '/') + '.lean')
    assert hashlib.sha256(path.read_bytes()).hexdigest() == index[name], name
```

The local check used no compiled Mathlib artifacts. No suitable cache was present. A fresh `lake build` and the five `#print axioms` checks remain pending. The theorem has no explicit conjectural premise. Only the Lean replay can establish the transitive axiom list for this checkout. Run `lake exe cache get` followed by `python3 audit.py --lean` to build the modules and execute `lake env lean Audit.lean`.

## Attribution and paper

The Formal Conjectures Authors supplied the target statement under Apache-2.0. The proof imports OpenAI's arithmetic limit and tangent machinery through the Ember Edison modules. The [arithmetic limit entry](Conjectures/EmberEdisonNumberTheory/OaiVojtaArithmeticLimitJacobian.lean) cites [OpenAI revision 0a7d702ba75d](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Jacobian.lean). The determinant and derivative helpers come from [BuchiSquareUniform](Conjectures/MathEncyclopedia/BuchiSquareUniform/GlobalFieldHelpers.lean#L193-L247). The [paper](paper/main.pdf) gives a line-by-line guide to the main lemmas and cites the sources.

The six-page paper was compiled with `tectonic --only-cached paper/main.tex`. A fresh installation may use `tectonic paper/main.tex`. The PDF metadata gives OurGoldbachProofs as author. Poppler text extraction found no unresolved reference markers. The source has an inline bibliography and needs no external figures. Recreate the submission archive with `tar -czf paper/arxiv.tar.gz -C paper main.tex`.
