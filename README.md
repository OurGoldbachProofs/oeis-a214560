# Zero digits in the binary expansions of squares (OEIS A214560)

For every fixed nonnegative integer $r$, **only finitely many squares have at most $r$ zeros** in their binary expansion without leading zeros. This repository contains the [Lean 4 proof](Conjectures/Oeis/A214560GoalMain.lean#L1547-L1568) contributed by [@zhilizeng6648](https://github.com/zhilizeng6648), its 225 local dependencies, and a paper explaining the argument.

[Read the paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [arXiv source bundle](paper/arxiv.tar.gz) · [Evidence and attribution](VERIFICATION.md)

The SHA-256 hashes of all 226 modules matched the [Goldbach verified import index](https://www.goldbach.tech/verified-imports.json) on 20 December 2026. Lean 4.36.0 parsed their import headers locally. A fresh build and axiom reports for this extraction remain pending.

**中文摘要**　对每个固定的非负整数 $r$，二进制表示中至多含有 $r$ 个零的完全平方数只有有限多个，计算时不补前导零。仓库收录英文论文、Lean 证明和全部项目内依赖。226 个模块的摘要与 Goldbach 受信索引一致，已用 Lean 解析导入关系。独立构建与公理报告尚待完成。

## The problem

Alex Ratushnyak's [OEIS entry](https://oeis.org/A214560) defines $a(0)=1$ and counts zeros in the binary expansion of $n^2$ for $n>0$. For example, $7^2=(110001)_2$ gives $a(7)=3$. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/214560.lean) asks whether

$$\forall r\in\mathbb N,\quad \exists i\in\mathbb N,\quad \forall n>i,\quad a(n)>r.$$

The proof supplies this qualitative assertion without an explicit threshold. [Yi Yu's preprint of 3 December 2026](https://doi.org/10.5281/zenodo.24769568) gives an eventual lower bound of four and studies the positions of zeros near each end. The theorem here covers every fixed lower bound. It makes no assertion about positions. A search of OEIS and indexed web results for A214560 and the binary-square zero-count conjecture through 20 December 2026 located no earlier complete solution. This limited search establishes no priority claim.

## Argument

An infinite family with exactly $k$ zero positions would satisfy $n^2+1+\sum_{j=1}^k2^{e_j}=2^N$, where $N$ is the bit length. In an ordered ultrapower the normalized exponents give rational weights for a derivation. The [arithmetic limit](Conjectures/EmberEdisonNumberTheory/OaiVojtaArithmeticLimitJacobian.lean) and tangent metric results yield a derivative bound through a determinant argument. Repeated shifts of the derivation then force a finite eigenspace decomposition by the product formula. In weight zero, the square identity becomes a square plus one plus a sum of positive powers equal to zero. Sections 3–6 of the paper give the details and distinguish the imported estimates from the digit argument.

## Reproduce

Use Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) from the repository root. The first command needs only Python. The second uses the pinned Lean toolchain. The last two fetch the locked dependencies and check the proof.

```sh
python3 audit.py
python3 audit.py --headers
lake exe cache get
python3 audit.py --lean
```

`lake build` targets all archived modules by default. [Audit.lean](Audit.lean) restates the result independently and prints five axiom reports. The script rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. See [verification details](VERIFICATION.md) for the upstream comparison.

## Citation and license

OurGoldbachProofs, *Zero digits in the binary expansions of squares*, 20 December 2026. Please also credit [@zhilizeng6648's original Lean submission](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/bcb5586daa0608e73cc48cad35c209f5d5deba84) and the upstream libraries documented in the paper. The arXiv bundle is provided for reproducibility. No arXiv identifier is claimed.

[Apache License 2.0](LICENSE). Original file headers and upstream credits are preserved.
