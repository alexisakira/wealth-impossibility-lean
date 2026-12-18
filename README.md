# Lean proofs for "An Impossibility Theorem for Wealth in Heterogeneous-agent Models with Limited Heterogeneity"

Machine-checked proofs (Lean 4 + Mathlib) of the results in

* John Stachurski and Alexis Akira Toda, "[An Impossibility Theorem for Wealth in Heterogeneous-agent Models with Limited Heterogeneity](https://doi.org/10.1016/j.jet.2019.04.001)", *Journal of Economic Theory* 182 (2019) 1–24,
* as corrected by the [corrigendum](https://doi.org/10.1016/j.jet.2020.105066), *Journal of Economic Theory* (2020) 105066.

Where the corrigendum changes a result, the corrected version is formalized: Assumptions 2' and
3', Lemma 1 and Proposition 5' of the corrigendum replace Assumptions 2 and 3 and
Proposition 5 (`prop:PIH`) of the paper.

All of Sections 2–4 and the appendices are formalized: the tail theorem `thm:tailbound`, the
Coleman operator and policy iteration (`lem:selfmap`, `lem:contraction`, `prop:politer`),
`lem:BRRA`, the corrigendum's Lemma 1 and Proposition 5', `prop:IF`, the impossibility theorem
`thm:impossible`, and the Pareto example `thm:Pareto`. Optimality of the fixed point of the
Coleman operator (Euler equation, transversality, overtaking) is proved for finite `Z` with
`β < 1` and `E y' < ∞`, using the companion project
[wealth-preference-lean](https://github.com/alexisakira/wealth-preference-lean), a dependency
fetched by `lake`. The modeling choices and what is taken as
a hypothesis are listed in `ROADMAP.md`.

## Folder structure

| File | Content |
|---|---|
| `WealthImpossibility/Tail.lean` | Moment generating function, light/heavy tails, exponential and polynomial decay rates; remark after Definition 1, `lem:exptail`, eq. (expdecay) |
| `WealthImpossibility/TailBound.lean` | Theorem `thm:tailbound` (i)–(iii) |
| `WealthImpossibility/Coleman.lean` | Model (Assumptions 1, 2'), candidate policies `𝒞`, Coleman operator `K`; `lem:selfmap`, `lem:contraction`, uniqueness of the fixed point |
| `WealthImpossibility/Existence.lean` | `prop:politer`: existence of the fixed point by policy iteration (includes the completeness argument of `lem:metric`) |
| `WealthImpossibility/Optimal.lean` | `prop:politer`: the fixed point is the optimal policy, via the companion formalization [wealth-preference-lean](https://github.com/alexisakira/wealth-preference-lean) of Ma and Toda, "Wealth Preferences and the Upper Tail of Consumption" |
| `WealthImpossibility/BRRA.lean` | `lem:BRRA` (1), (2), and the scaling bound `u'(λx) ≤ λ^{-γ} u'(x)` under Assumption 3' |
| `WealthImpossibility/Corrigendum.lean` | Corrigendum Lemma 1 and Proposition 5'; the AR(1) bound (accumulate) and `prop:IF` |
| `WealthImpossibility/Impossibility.lean` | `thm:impossible`: supermartingale argument for `βR ≤ 1`, and the tail conclusions |
| `WealthImpossibility/Pareto.lean` | `thm:Pareto`: existence of equilibrium, `R = 1/β` with equal discount factors, Pareto tails with `α_j > 1` |
| `ROADMAP.md` | Status of every result, modeling choices, and issues found in the source |
| `PaperResults.lean` | Lists each result with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |

## How to build (Windows)

Clone the repository into a folder outside Dropbox, for example `C:\lean\wealth-impossibility`:
the build folder `.lake\` is several GB. In PowerShell:

```
# 1. Lean version manager elan (skip if `elan --version` works)
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 2. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/wealth-impossibility-lean wealth-impossibility
cd C:\lean\wealth-impossibility
lake exe cache get
lake build

# 3. Check every result, in paper order
lake env lean PaperResults.lean
```

## Dependencies

* Mathlib (tag v4.35.0).

## Not formalized here

* Chamberlain and Wilson (2000, Theorem 4), used for the case `βR = 1` under Assumption
  `asmp:CW`: it enters as a hypothesis.
* The general-equilibrium step "aggregate consumption cannot diverge" in `thm:impossible`: it
  enters as the hypothesis that consumption does not tend to infinity almost surely.
* The original Proposition 5 (`prop:PIH`) and Lemma `lem:clb`, whose proof the corrigendum
  replaces; the applications (examples after `thm:impossible`), which are informal.
