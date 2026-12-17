# Roadmap

Sources: Stachurski and Toda (2019, JET 182, 1–24), "An impossibility theorem for wealth in
heterogeneous-agent models with limited heterogeneity" (`thintail_05_JET.tex`), and the
corrigendum (2020, JET 105066, `impossibility_corrigendum2_JET.tex`).

Labels below are the LaTeX labels in the paper. Status: ○ not started, ✱ in progress, ✓ done.

## Proposed scope

### Part A. Tail thickness (Section 2)

| Result | Content | Status |
|---|---|---|
| Remark after Def. 1 | A Pareto lower bound `P(X>x) ≥ A x^{-α}` implies `E[e^{sX}] = ∞` for every `s > 0` | ○ |
| `lem:exptail` | Chernoff bound `P(X>x) ≤ M_X(s) e^{-sx}` | ○ |
| eq. (expdecay) | `limsup (1/x) log P(X>x) ≤ -λ` | ○ |
| `thm:tailbound` (i) | Compact support is inherited | ○ |
| `thm:tailbound` (ii) | Uniform light tails inherited, decay rate `λ' ≥ (1-ρ)λ` (Hölder) | ○ |
| `thm:tailbound` (iii) | Polynomial decay rate `α' ≥ α` (Minkowski in `Lˢ`) | ○ |

### Part B. Possibility result (Section 4)

| Result | Content | Status |
|---|---|---|
| `thm:Pareto` existence | Market-clearing equation `f(R) = 0` has a root in `(1, R̄)` (IVT) | ○ |
| `thm:Pareto` (ii) | Equal discount factors force `R = 1/β` and constant wealth | ○ |
| `thm:Pareto` (i) | Some `β_j R > 1`; type-`j` tail `P(w ≥ x) = (x/w_{j0})^{-α_j}` on the grid `x = G_j^n w_{j0}`; `α_j > 1` | ○ |
| eq. (clear) | Algebra from (account), (wj0), (Wj) to (clear) | ○ |

### Part C. Consumption lower bound and AR(1) wealth bound (Section 3, corrected)

Setting of Assumption 2′ of the corrigendum: `Z` finite with transition matrix `Π`, `η` i.i.d.,
so `E[f(z',η') | z] = Σ_{z'} Π(z,z') ∫ f(z',η) dμ(η)`.

| Result | Content | Status |
|---|---|---|
| `lem:BRRA` (1), (2) | BRRA ⇔ (almost) condition (consratio), via `-log κ = ∫₁^{y/x} γ(xs)/s ds` | ○ |
| `lem:metric` | `(𝒞, ρ)` is a complete metric space | ○ |
| `lem:selfmap` | Coleman operator `K` well defined, maps `𝒞` to `𝒞`, monotone | ○ |
| `lem:contraction` | `ρ(Kc, Kd) ≤ βR ρ(c, d)` (proof only cited in the paper) | ○ |
| `prop:politer` (fixed-point part) | `K` has a unique fixed point, the limit of `Kⁿc₀` | ○ |
| Corrigendum Lemma 1 | `u'(a) ≥ βR u'(R(1-m)a)` ⇒ `c(a,z) ≥ ma` | ○ |
| Corrigendum Prop. 5′ | Under global BRRA (`γ < ∞`) and `1 ≤ R < 1/β`: `c(a,z) ≥ ma`, `m = 1 - (βR)^{1/γ}/R` | ○ |
| `prop:IF` (corrected) | `a_{t+1} ≤ ρ a_t + y_{t+1}` and the tail conclusions, via `thm:tailbound` | ○ |
| `lem:clb` | Optimal policy with income ≥ policy without income | ○ |

Modeling choice: "the optimal consumption policy" is taken to be the fixed point of `K`.
That this fixed point solves the income fluctuation problem (Ma, Stachurski and Toda 2020,
Theorem 2.2) is not formalized.

### Part D. Impossibility theorem (`thm:impossible`)

| Result | Content | Status |
|---|---|---|
| `βR ≤ 1` | If `(βR)^t u'(c_t)` is a nonnegative supermartingale and `βR > 1`, then `c_t → ∞` a.s. (martingale convergence) | ○ |
| `βR < 1` case | Combine with Part C | ○ |

The case `βR = 1` rests on Chamberlain and Wilson (2000, Theorem 4) and would be taken as a
hypothesis. The general-equilibrium setup (aggregate consumption, finite mean wealth) is modeled
only as far as the step "consumption cannot diverge".

## Not formalized

* Original Proposition 5 (`prop:PIH`, asymptotic BRRA, `c(a,z) ≥ ma` for large `a`): its proof
  is wrong (corrigendum), and it is replaced by Proposition 5′.
* Applications (Aiyagari, Quadrini, Castañeda et al., Cagetti–De Nardi examples): informal.
* The equality in (expdecay) (Widder) and the polynomial decay equality: stated without proof
  in the paper and not used.

## Issues noticed so far in the source

* Step 1 of the proof of `prop:PIH`, eq. (liminf2): `u(x)` should be `u'(x)`.
* Proof of `lem:metric`: `‖u'∘c - φ‖ + ‖u'∘c - φ‖` should be `‖u'∘c - φ‖ + ‖u'∘d - φ‖`.
