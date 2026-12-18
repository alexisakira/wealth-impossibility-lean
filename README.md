# Lean proofs for "An Impossibility Theorem for Wealth in Heterogeneous-agent Models with Limited Heterogeneity"

[![Lean](https://github.com/alexisakira/wealth-impossibility-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alexisakira/wealth-impossibility-lean/actions/workflows/lean.yml)

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of the results in

* John Stachurski and Alexis Akira Toda, "[An Impossibility Theorem for Wealth in Heterogeneous-agent
  Models with Limited Heterogeneity](https://doi.org/10.1016/j.jet.2019.04.001)", *Journal of Economic
  Theory* 182 (2019), 1–24,
* as corrected by the [corrigendum](https://doi.org/10.1016/j.jet.2020.105066), *Journal of Economic
  Theory* 188 (2020), 105066.

Where the corrigendum changes a result, the corrected version is formalized: Assumptions 2' and
3', Lemma 1 and Proposition 5' of the corrigendum replace Assumptions 2 and 3 and
Proposition 5 of the paper.

All of Sections 2–4 and the appendices are formalized: the tail theorem (Theorem 3), the
Coleman operator and policy iteration (Lemmas 12–14 and Proposition 4), Lemma 11, the
corrigendum's Lemma 1 and Proposition 5', Proposition 6, the impossibility theorem (Theorem 8),
and the Pareto example (Theorem 9). Results are cited by their numbers in the published papers.
Optimality of the fixed point of the Coleman operator (Euler equation, transversality, overtaking) is proved for finite `Z` with
`β < 1` and `E y' < ∞`, using the companion project
[wealth-preference-lean](https://github.com/alexisakira/wealth-preference-lean), a dependency
fetched by `lake`.

`PaperResults.lean` lists every formalized result, in paper order, with the Lean
theorems that prove it, and checks that none uses `sorry` (a missing proof) or an axiom beyond
the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). CI runs this
check on every push. `ROADMAP.md` lists the status of every result, the modeling choices, what is
taken as a hypothesis, and the issues found in the source.

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's notation.

## Folder structure

| Path | Content |
|---|---|
| `WealthImpossibility/Tail.lean` | Moment generating function, light/heavy tails, exponential and polynomial decay rates; remark after Definition 1, Lemma 2, eq. (4) |
| `WealthImpossibility/TailBound.lean` | Theorem 3(1)–(3) |
| `WealthImpossibility/Coleman.lean` | Model (Assumptions 1, 2'), candidate policies `𝒞`, Coleman operator `K`; Lemma 13, Lemma 14, uniqueness of the fixed point |
| `WealthImpossibility/Existence.lean` | Proposition 4: existence of the fixed point by policy iteration (includes the completeness argument of Lemma 12) |
| `WealthImpossibility/Optimal.lean` | Proposition 4: the fixed point is the optimal policy, via the companion formalization [wealth-preference-lean](https://github.com/alexisakira/wealth-preference-lean) of Ma and Toda, "Wealth Preferences and the Upper Tail of Consumption" |
| `WealthImpossibility/BRRA.lean` | Lemma 11(1)–(2), and the scaling bound `u'(λx) ≤ λ^{-γ} u'(x)` under Assumption 3' |
| `WealthImpossibility/Corrigendum.lean` | Corrigendum Lemma 1 and Proposition 5'; the AR(1) bound, eq. (1), and Proposition 6 |
| `WealthImpossibility/Impossibility.lean` | Theorem 8: supermartingale argument for `βR ≤ 1`, and the tail conclusions |
| `WealthImpossibility/Pareto.lean` | Theorem 9: existence of equilibrium, `R = 1/β` with equal discount factors, Pareto tails with `α_j > 1` |
| `ROADMAP.md` | Status of every result, modeling choices, and issues found in the source |
| `PaperResults.lean` | Lists each result, in paper order, with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |
| `CITATION.cff` | How to cite (GitHub's "Cite this repository" button) |
| `LICENSE` | Apache License 2.0 |

## How to build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
several GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan (skip if `elan --version` works); open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 3. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/wealth-impossibility-lean wealth-impossibility
cd C:\lean\wealth-impossibility
lake exe cache get
lake build

# 4. Check every result, in paper order
lake env lean PaperResults.lean
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# then, in a new terminal:
git clone https://github.com/alexisakira/wealth-impossibility-lean
cd wealth-impossibility-lean
lake exe cache get
lake build
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours.

The last command prints one line per result, for example

```
OK  Lemma 2: prob_gt_le_mgfE_mul_exp
```

A missing proof or a nonstandard axiom gives an error instead.

## Dependencies

* Mathlib (tag v4.35.0).
* [wealth-preference-lean](https://github.com/alexisakira/wealth-preference-lean) (branch `main`),
  for the optimality of the Coleman fixed point. `lake` fetches it.

## Not formalized here

* Chamberlain and Wilson (2000, Theorem 4), used for the case `βR = 1` under Assumption 4: it
  enters as a hypothesis.
* The general-equilibrium step "aggregate consumption cannot diverge" in Theorem 8: it
  enters as the hypothesis that consumption does not tend to infinity almost surely.
* The original Proposition 5 and Lemma 10, whose proof the corrigendum replaces; the
  applications (Examples 1–4 after Theorem 8), which are informal.

## Citation

If you use these proofs, please cite the paper. GitHub's "Cite this repository" button
(from `CITATION.cff`) gives the reference in BibTeX and APA.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Alexis Akira Toda.
