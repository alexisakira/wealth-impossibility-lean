import Mathlib

/-!
# Theorem `thm:Pareto`: heterogeneous discount factors generate Pareto tails (Section 4)

Agent types `j ∈ ι` (a nonempty finite type) with population shares `π_j > 0` (`share`), birth/death
probability `p_j ∈ (0,1)`, endowment `y_j > 0`, discount factor `β_j ∈ (0,1)` and relative risk
aversion `γ_j > 0`. Given the gross risk-free rate `R`:

* effective rate `R̃_j = R/(1-p_j)` and wealth growth factor `G_j = (β_j R)^{1/γ_j}`
  (eq. (wdynamics); the CRRA consumption rule is taken from the literature, not derived);
* initial wealth `w_{j0} = Σ_t R̃_j^{-t} y_j = R̃_j y_j/(R̃_j - 1)` (eq. (wj0)), `w0_eq_tsum`;
* average wealth `W_j = p_j w_{j0}/(1 - (1-p_j)G_j)` (eq. (Wj)), derived here as the mean of
  `G_j^n w_{j0}` over the geometric age distribution `P(age = n) = p_j(1-p_j)^n`
  (`meanW_eq_tsum`), instead of from the accounting identity (account);
* excess demand `f(R) = Σ_j π_j (W_j - w_{j0})` (eq. (clear)), `excess_eq`.

An equilibrium rate is a root of `f` in the domain where these formulas are valid:
`R > 0`, `R̃_j > 1` and `(1-p_j)G_j < 1` for all `j` (`Valid`). The paper looks for roots in
`[1, R̄)`, where `R̄ = min_j [β_j(1-p_j)^{γ_j}]⁻¹`; this interval lies inside the valid domain.

Results:
* `one_lt_Rbar`, `exists_equilibrium`: a root exists in `(1, R̄)`;
* `equal_discount`: if all `β_j = β`, every valid root is `R = 1/β`, and then `G_j = 1`;
* `distinct_discount`: if the `β_j` are not all equal, at every valid root some `β_j R > 1`
  (and some `β_k R < 1`);
* `geometric_tail`, `pareto_on_grid`, `one_lt_alpha`: the Pareto tail of a type with
  `β_j R > 1`: `P(w ≥ G_j^n w_{j0}) = (1-p_j)^n = (G_j^n w_{j0}/w_{j0})^{-α_j}` with
  `α_j = -γ_j log(1-p_j)/log(β_j R) > 1` (eq. (zeta)).
-/

open Filter Topology Real Set Finset

namespace WealthImpossibility.Pareto

/-- Parameters of the economy with `J` agent types. -/
structure Params (ι : Type*) where
  share : ι → ℝ
  β : ι → ℝ
  p : ι → ℝ
  y : ι → ℝ
  γ : ι → ℝ
  hπ : ∀ j, 0 < share j
  hβ0 : ∀ j, 0 < β j
  hβ1 : ∀ j, β j < 1
  hp0 : ∀ j, 0 < p j
  hp1 : ∀ j, p j < 1
  hy : ∀ j, 0 < y j
  hγ : ∀ j, 0 < γ j

variable {ι : Type*} (P : Params ι)

namespace Params

/-- Growth factor of wealth, `G_j = (β_j R)^{1/γ_j}`. -/
noncomputable def G (j : ι) (R : ℝ) : ℝ := (P.β j * R) ^ (P.γ j)⁻¹

/-- Effective gross risk-free rate `R̃_j = R/(1-p_j)`. -/
noncomputable def Rt (j : ι) (R : ℝ) : ℝ := R / (1 - P.p j)

/-- Initial wealth `w_{j0} = R̃_j y_j/(R̃_j - 1)`. -/
noncomputable def w0 (j : ι) (R : ℝ) : ℝ := P.Rt j R / (P.Rt j R - 1) * P.y j

/-- Average wealth `W_j = p_j w_{j0}/(1 - (1-p_j)G_j)`. -/
noncomputable def W (j : ι) (R : ℝ) : ℝ := P.p j * P.w0 j R / (1 - (1 - P.p j) * P.G j R)

/-- The summand of eq. (clear). -/
noncomputable def term (j : ι) (R : ℝ) : ℝ :=
  P.share j * (R * P.y j * (P.G j R - 1) / ((P.Rt j R - 1) * (1 - (1 - P.p j) * P.G j R)))

/-- Excess demand for the risk-free asset, the right-hand side of eq. (clear). -/
noncomputable def f [Fintype ι] (R : ℝ) : ℝ := ∑ j, P.term j R

/-- Upper bound of type `j`: `[β_j(1-p_j)^{γ_j}]⁻¹`. -/
noncomputable def bound (j : ι) : ℝ := (P.β j * (1 - P.p j) ^ P.γ j)⁻¹

/-- `R̄ = min_j [β_j(1-p_j)^{γ_j}]⁻¹`. -/
noncomputable def Rbar [Fintype ι] [Nonempty ι] : ℝ := Finset.univ.inf' Finset.univ_nonempty P.bound

/-- Domain where the formulas for `w_{j0}` and `W_j` are valid. -/
def Valid [Fintype ι] (R : ℝ) : Prop :=
  0 < R ∧ ∀ j, 1 - P.p j < R ∧ (1 - P.p j) * P.G j R < 1

end Params

open Params

variable {P}

lemma one_sub_p_pos (j : ι) : 0 < 1 - P.p j := by linarith [P.hp1 j]

lemma G_pos (j : ι) {R : ℝ} (hR : 0 < R) : 0 < P.G j R :=
  rpow_pos_of_pos (mul_pos (P.hβ0 j) hR) _

lemma Rt_sub_one_pos (j : ι) {R : ℝ} (h : 1 - P.p j < R) : 0 < P.Rt j R - 1 := by
  have := one_sub_p_pos (P := P) j
  rw [Rt, sub_pos, one_lt_div this]
  exact h

/-- `G_j < 1 ↔ β_j R < 1`, and similarly for `>` and `=`. -/
lemma G_lt_one_iff (j : ι) {R : ℝ} (hR : 0 < R) : P.G j R < 1 ↔ P.β j * R < 1 := by
  have hx : 0 ≤ P.β j * R := (mul_pos (P.hβ0 j) hR).le
  rw [G, rpow_inv_lt_iff_of_pos hx zero_le_one (P.hγ j), one_rpow]

lemma one_lt_G_iff (j : ι) {R : ℝ} (hR : 0 < R) : 1 < P.G j R ↔ 1 < P.β j * R := by
  have hx : 0 ≤ P.β j * R := (mul_pos (P.hβ0 j) hR).le
  rw [G, ← not_le, rpow_inv_le_iff_of_pos hx zero_le_one (P.hγ j), one_rpow, not_le]

lemma G_le_one_iff (j : ι) {R : ℝ} (hR : 0 < R) : P.G j R ≤ 1 ↔ P.β j * R ≤ 1 := by
  rw [← not_lt, one_lt_G_iff j hR, not_lt]

/-- `(1-p_j)G_j < 1 ↔ R < [β_j(1-p_j)^{γ_j}]⁻¹`. -/
lemma lt_one_iff_lt_bound (j : ι) {R : ℝ} (hR : 0 < R) :
    (1 - P.p j) * P.G j R < 1 ↔ R < P.bound j := by
  have hq := one_sub_p_pos (P := P) j
  have hx : 0 ≤ P.β j * R := (mul_pos (P.hβ0 j) hR).le
  have hb : 0 < P.β j * (1 - P.p j) ^ P.γ j := mul_pos (P.hβ0 j) (rpow_pos_of_pos hq _)
  have hbd : P.bound j = 1 / (1 - P.p j) ^ P.γ j / P.β j := by
    rw [bound]; field_simp
  rw [← lt_div_iff₀' hq, G, rpow_inv_lt_iff_of_pos hx (by positivity) (P.hγ j),
    div_rpow zero_le_one hq.le, one_rpow, hbd, lt_div_iff₀' (P.hβ0 j)]

lemma le_one_iff_le_bound (j : ι) {R : ℝ} (hR : 0 < R) :
    (1 - P.p j) * P.G j R ≤ 1 ↔ R ≤ P.bound j := by
  have hq := one_sub_p_pos (P := P) j
  have hx : 0 ≤ P.β j * R := (mul_pos (P.hβ0 j) hR).le
  have hb : 0 < P.β j * (1 - P.p j) ^ P.γ j := mul_pos (P.hβ0 j) (rpow_pos_of_pos hq _)
  have hbd : P.bound j = 1 / (1 - P.p j) ^ P.γ j / P.β j := by
    rw [bound]; field_simp
  rw [← le_div_iff₀' hq, G, rpow_inv_le_iff_of_pos hx (by positivity) (P.hγ j),
    div_rpow zero_le_one hq.le, one_rpow, hbd, le_div_iff₀' (P.hβ0 j)]

lemma one_lt_bound (j : ι) : 1 < P.bound j := by
  have hq := one_sub_p_pos (P := P) j
  have h1 : (1 - P.p j) ^ P.γ j < 1 := rpow_lt_one hq.le (by linarith [P.hp0 j]) (P.hγ j)
  have hb : 0 < P.β j * (1 - P.p j) ^ P.γ j := mul_pos (P.hβ0 j) (rpow_pos_of_pos hq _)
  rw [bound, one_lt_inv₀ hb]
  calc P.β j * (1 - P.p j) ^ P.γ j < 1 * 1 :=
        mul_lt_mul'' (P.hβ1 j) h1 (P.hβ0 j).le (rpow_pos_of_pos hq _).le
    _ = 1 := one_mul 1

variable [Fintype ι]

/-- `R̄ > 1`. -/
theorem one_lt_Rbar [Nonempty ι] : 1 < P.Rbar :=
  (Finset.lt_inf'_iff _).2 fun j _ => one_lt_bound j

lemma Rbar_le_bound [Nonempty ι] (j : ι) : P.Rbar ≤ P.bound j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- Every `R ∈ [1, R̄)` is in the valid domain. -/
theorem valid_of_mem_Ico [Nonempty ι] {R : ℝ} (h1 : 1 ≤ R) (h2 : R < P.Rbar) : P.Valid R := by
  have hR : 0 < R := by linarith
  refine ⟨hR, fun j => ⟨by linarith [P.hp0 j], ?_⟩⟩
  exact (lt_one_iff_lt_bound j hR).2 (lt_of_lt_of_le h2 (Rbar_le_bound j))

/-! ### Wealth accounting -/

omit [Fintype ι] in
/-- **Eq. (wj0).** `Σ_t R̃^{-t} y = R̃ y/(R̃ - 1)` when `R̃ > 1`. -/
theorem w0_eq_tsum (j : ι) {R : ℝ} (h : 1 - P.p j < R) :
    ∑' t : ℕ, (P.Rt j R)⁻¹ ^ t * P.y j = P.w0 j R := by
  have hpos := Rt_sub_one_pos (P := P) j h
  have hRt : 1 < P.Rt j R := by linarith
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hRt), w0]
  congr 1
  field_simp

omit [Fintype ι] in
/-- **Eq. (Wj).** Mean wealth over the geometric age distribution:
`Σ_n p(1-p)^n G^n w_{j0} = p w_{j0}/(1 - (1-p)G)` when `(1-p)G < 1`. -/
theorem meanW_eq_tsum (j : ι) {R : ℝ} (hR : 0 < R) (h : (1 - P.p j) * P.G j R < 1) :
    ∑' n : ℕ, P.p j * (1 - P.p j) ^ n * (P.G j R ^ n * P.w0 j R) = P.W j R := by
  have hq := one_sub_p_pos (P := P) j
  have hG := G_pos (P := P) j hR
  have : ∀ n : ℕ, P.p j * (1 - P.p j) ^ n * (P.G j R ^ n * P.w0 j R) =
      ((1 - P.p j) * P.G j R) ^ n * (P.p j * P.w0 j R) := fun n => by rw [mul_pow]; ring
  simp_rw [this]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) h, W]
  ring

omit [Fintype ι] in
/-- **Eq. (clear).** `W_j - w_{j0} = R y_j (G_j - 1)/((R̃_j - 1)(1 - (1-p_j)G_j))`. -/
theorem excess_eq (j : ι) {R : ℝ} (h1 : 1 - P.p j < R) (h2 : (1 - P.p j) * P.G j R < 1) :
    P.share j * (P.W j R - P.w0 j R) = P.term j R := by
  have hq := one_sub_p_pos (P := P) j
  have hRt := Rt_sub_one_pos (P := P) j h1
  have hD : 0 < 1 - (1 - P.p j) * P.G j R := by linarith
  have hRt' : P.Rt j R * (1 - P.p j) = R := by rw [Rt]; field_simp
  rw [term, W, w0]
  generalize P.G j R = G at *
  generalize P.Rt j R = t at *
  rw [← hRt']
  field_simp
  ring

/-- Market clearing in the form of eq. (clear): `Σ_j π_j (W_j - w_{j0}) = f(R)`. -/
theorem clearing_eq {R : ℝ} (hR : P.Valid R) :
    ∑ j, P.share j * (P.W j R - P.w0 j R) = P.f R :=
  Finset.sum_congr rfl fun j _ => excess_eq j (hR.2 j).1 (hR.2 j).2

/-! ### Signs of the summands -/

lemma term_neg {j : ι} {R : ℝ} (hR : P.Valid R) (h : P.β j * R < 1) : P.term j R < 0 := by
  have hG := (G_lt_one_iff j hR.1).2 h
  have hRt := Rt_sub_one_pos (P := P) j (hR.2 j).1
  have hD : 0 < 1 - (1 - P.p j) * P.G j R := by linarith [(hR.2 j).2]
  exact mul_neg_of_pos_of_neg (P.hπ j) (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hR.1 (P.hy j)) (by linarith)) (mul_pos hRt hD))

lemma term_pos {j : ι} {R : ℝ} (hR : P.Valid R) (h : 1 < P.β j * R) : 0 < P.term j R := by
  have hG := (one_lt_G_iff j hR.1).2 h
  have hRt := Rt_sub_one_pos (P := P) j (hR.2 j).1
  have hD : 0 < 1 - (1 - P.p j) * P.G j R := by linarith [(hR.2 j).2]
  exact mul_pos (P.hπ j) (div_pos (mul_pos (mul_pos hR.1 (P.hy j)) (by linarith))
    (mul_pos hRt hD))

lemma term_nonpos {j : ι} {R : ℝ} (hR : P.Valid R) (h : P.β j * R ≤ 1) : P.term j R ≤ 0 := by
  have hG := (G_le_one_iff j hR.1).2 h
  have hRt := Rt_sub_one_pos (P := P) j (hR.2 j).1
  have hD : 0 < 1 - (1 - P.p j) * P.G j R := by linarith [(hR.2 j).2]
  exact mul_nonpos_of_nonneg_of_nonpos (P.hπ j).le (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hR.1 (P.hy j)).le (by linarith))
    (mul_pos hRt hD).le)

lemma term_eq_zero_iff {j : ι} {R : ℝ} (hR : P.Valid R) : P.term j R = 0 ↔ P.β j * R = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy (P.β j * R) 1 with h' | h' | h'
    · exact absurd h (term_neg hR h').ne
    · exact h'
    · exact absurd h (term_pos hR h').ne'
  · intro h
    have : P.G j R = 1 := by rw [G, h, one_rpow]
    simp [term, this]

lemma term_nonneg {j : ι} {R : ℝ} (hR : P.Valid R) (h : 1 ≤ P.β j * R) : 0 ≤ P.term j R := by
  rcases h.lt_or_eq with h | h
  · exact (term_pos hR h).le
  · exact ((term_eq_zero_iff hR).2 h.symm).ge

/-! ### Theorem `thm:Pareto` (ii) and the first claim of (i) -/

/-- **Theorem `thm:Pareto` (ii).** If all discount factors are equal to `b`, every valid
equilibrium rate is `R = 1/b`, and then `G_j = 1`: individual wealth is constant. -/
theorem equal_discount [Nonempty ι] {b : ℝ} (hb : ∀ j, P.β j = b) {R : ℝ} (hR : P.Valid R)
    (hf : P.f R = 0) : R = 1 / b ∧ ∀ j, P.G j R = 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hb0 : 0 < b := hb j₀ ▸ P.hβ0 j₀
  have hbR : b * R = 1 := by
    rcases lt_trichotomy (b * R) 1 with h | h | h
    · have : P.f R < 0 := Finset.sum_neg (fun j _ => term_neg hR (by rw [hb]; exact h))
          Finset.univ_nonempty
      linarith
    · exact h
    · have : 0 < P.f R := Finset.sum_pos (fun j _ => term_pos hR (by rw [hb]; exact h))
          Finset.univ_nonempty
      linarith
  refine ⟨by field_simp; linarith, fun j => ?_⟩
  rw [G, hb, hbR, one_rpow]

/-- **Theorem `thm:Pareto` (i), first claim.** If the discount factors are not all equal, then at
every valid equilibrium rate some type has `β_j R > 1` (and some type has `β_k R < 1`). -/
theorem distinct_discount {j₁ j₂ : ι} (hne : P.β j₁ ≠ P.β j₂) {R : ℝ} (hR : P.Valid R)
    (hf : P.f R = 0) : (∃ j, 1 < P.β j * R) ∧ (∃ k, P.β k * R < 1) := by
  have hall : ∀ j, P.β j * R = 1 → ∀ k, P.β k * R = 1 → P.β j = P.β k := by
    intro j hj k hk
    have := hR.1
    have : P.β j * R = P.β k * R := hj.trans hk.symm
    exact mul_right_cancel₀ hR.1.ne' this
  constructor
  · by_contra h
    push Not at h
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => term_nonpos hR (h j))).1 hf
    have e1 := (term_eq_zero_iff hR).1 (hzero j₁ (mem_univ _))
    have e2 := (term_eq_zero_iff hR).1 (hzero j₂ (mem_univ _))
    exact hne (hall _ e1 _ e2)
  · by_contra h
    push Not at h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg hR (h j))).1 hf
    have e1 := (term_eq_zero_iff hR).1 (hzero j₁ (mem_univ _))
    have e2 := (term_eq_zero_iff hR).1 (hzero j₂ (mem_univ _))
    exact hne (hall _ e1 _ e2)

/-! ### Existence of an equilibrium -/

omit [Fintype ι] in
lemma G_continuous (j : ι) : Continuous (P.G j) :=
  (continuous_rpow_const (inv_pos.2 (P.hγ j)).le).comp (continuous_const.mul continuous_id)

omit [Fintype ι] in
lemma term_continuousAt {j : ι} {R : ℝ} (h1 : 1 - P.p j < R) (h2 : (1 - P.p j) * P.G j R ≠ 1) :
    ContinuousAt (P.term j) R := by
  have hRt := Rt_sub_one_pos (P := P) j h1
  have hq := one_sub_p_pos (P := P) j
  have hGc := (G_continuous (P := P) j).continuousAt (x := R)
  unfold term Rt
  refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ ?_)
  · exact ((continuousAt_id.mul continuousAt_const).mul (hGc.sub continuousAt_const))
  · exact ((continuousAt_id.div_const _).sub continuousAt_const).mul
      (continuousAt_const.sub (continuousAt_const.mul hGc))
  · refine mul_ne_zero hRt.ne' (sub_ne_zero.2 (Ne.symm h2))

/-- `f(1) < 0`. -/
lemma f_one_neg [Nonempty ι] : P.f 1 < 0 := by
  have hv := valid_of_mem_Ico (P := P) le_rfl one_lt_Rbar
  exact Finset.sum_neg (fun j _ => term_neg hv (by rw [mul_one]; exact P.hβ1 j))
    Finset.univ_nonempty

/-- Each summand is eventually bounded below as `R ↑ R̄`. -/
lemma term_eventually_ge [Nonempty ι] (j : ι) :
    ∃ c, ∀ᶠ R in 𝓝[<] P.Rbar, c ≤ P.term j R := by
  have hRb1 := one_lt_Rbar (P := P)
  rcases (Rbar_le_bound (P := P) j).lt_or_eq with hlt | heq
  · have h2 : (1 - P.p j) * P.G j P.Rbar ≠ 1 :=
      ((lt_one_iff_lt_bound j (by linarith)).2 hlt).ne
    have hc := (term_continuousAt (P := P) (by linarith [P.hp0 j]) h2).tendsto
    refine ⟨P.term j P.Rbar - 1, ?_⟩
    exact (hc.eventually (Ioi_mem_nhds (by linarith : P.term j P.Rbar - 1 < P.term j P.Rbar))
      |>.filter_mono nhdsWithin_le_nhds).mono fun R hR => le_of_lt hR
  · -- Tie: `R̄ = bound_j`, so `(1-p_j)G_j(R̄) = 1`, `G_j(R̄) > 1` and `β_j R̄ > 1`.
    have hR0 : (0 : ℝ) < P.Rbar := by linarith
    have hq := one_sub_p_pos (P := P) j
    have heq1 : (1 - P.p j) * P.G j P.Rbar = 1 := by
      refine le_antisymm ((le_one_iff_le_bound j hR0).2 heq.le) (not_lt.1 ?_)
      rw [lt_one_iff_lt_bound j hR0, heq]; exact lt_irrefl _
    have hGb : 1 < P.G j P.Rbar := by
      nlinarith [P.hp0 j, G_pos (P := P) j hR0]
    have hβR : 1 < P.β j * P.Rbar := (one_lt_G_iff j hR0).1 hGb
    have hev : ∀ᶠ R in 𝓝[<] P.Rbar, 1 < P.β j * R :=
      (((continuous_const.mul continuous_id).tendsto P.Rbar).eventually
        (Ioi_mem_nhds hβR)).filter_mono nhdsWithin_le_nhds
    refine ⟨0, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hRb1, hev] with R hR hβ
    exact (term_pos (valid_of_mem_Ico (P := P) hR.1.le hR.2) hβ).le

/-- As `R ↑ R̄`, excess demand `f(R) → +∞`. -/
theorem f_tendsto_atTop [Nonempty ι] : Tendsto P.f (𝓝[<] P.Rbar) atTop := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P.bound
  have hRbar : P.Rbar = P.bound j₀ := hj₀
  have hRb1 := one_lt_Rbar (P := P)
  have hR0 : (0 : ℝ) < P.Rbar := by linarith
  have hq := one_sub_p_pos (P := P) j₀
  have heq1 : (1 - P.p j₀) * P.G j₀ P.Rbar = 1 := by
    refine le_antisymm ((le_one_iff_le_bound j₀ hR0).2 hRbar.le) (not_lt.1 ?_)
    rw [lt_one_iff_lt_bound j₀ hR0, hRbar]; exact lt_irrefl _
  have hGb : 1 < P.G j₀ P.Rbar := by nlinarith [P.hp0 j₀, G_pos (P := P) j₀ hR0]
  have hRt := Rt_sub_one_pos (P := P) j₀ (by linarith [P.hp0 j₀] : 1 - P.p j₀ < P.Rbar)
  have hGc := (G_continuous (P := P) j₀).continuousAt (x := P.Rbar)
  -- `term j₀ = A · D⁻¹` with `A → A(R̄) > 0` and `D ↓ 0`.
  set A : ℝ → ℝ := fun R => P.share j₀ * (R * P.y j₀ * (P.G j₀ R - 1)) / (P.Rt j₀ R - 1)
  set D : ℝ → ℝ := fun R => 1 - (1 - P.p j₀) * P.G j₀ R
  have hAc : ContinuousAt A P.Rbar := by
    simp only [A, Rt]
    exact (continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).mul
      (hGc.sub continuousAt_const))).div ((continuousAt_id.div_const _).sub continuousAt_const)
      (by simpa [Rt] using hRt.ne')
  have hApos : 0 < A P.Rbar := by
    simp only [A]
    exact div_pos (mul_pos (P.hπ j₀) (mul_pos (mul_pos hR0 (P.hy j₀)) (by linarith))) hRt
  have hD : Tendsto D (𝓝[<] P.Rbar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto D (𝓝 P.Rbar) (𝓝 (D P.Rbar)) :=
        (continuousAt_const.sub (continuousAt_const.mul hGc)).tendsto
      have hD0 : D P.Rbar = 0 := by simp only [D]; linarith
      rw [hD0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hRb1] with R hR
      have hv := valid_of_mem_Ico (P := P) hR.1.le hR.2
      show 0 < 1 - (1 - P.p j₀) * P.G j₀ R
      linarith [(hv.2 j₀).2]
  have hterm : Tendsto (P.term j₀) (𝓝[<] P.Rbar) atTop := by
    have := (hAc.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hApos
      (tendsto_inv_nhdsGT_zero.comp hD)
    refine this.congr fun R => ?_
    show A R * (D R)⁻¹ = P.term j₀ R
    simp only [A, D, term, div_eq_mul_inv, mul_inv]
    ring
  choose c hc using fun j => term_eventually_ge (P := P) j
  have hrest : ∀ᶠ R in 𝓝[<] P.Rbar,
      ∑ j ∈ Finset.univ.erase j₀, c j ≤ ∑ j ∈ Finset.univ.erase j₀, P.term j R := by
    filter_upwards [eventually_all.2 hc] with R hR
    exact Finset.sum_le_sum fun j _ => hR j
  have := tendsto_atTop_add_right_of_le' _ _ hterm hrest
  refine this.congr fun R => ?_
  rw [Params.f]
  exact Finset.add_sum_erase Finset.univ (fun j => P.term j R) (Finset.mem_univ j₀)

/-- **Theorem `thm:Pareto`, existence.** A stationary equilibrium exists: there is
`R ∈ (1, R̄)` with `f(R) = 0`. -/
theorem exists_equilibrium [Nonempty ι] : ∃ R, 1 < R ∧ R < P.Rbar ∧ P.f R = 0 := by
  have hRb1 := one_lt_Rbar (P := P)
  have hev := ((f_tendsto_atTop (P := P)).eventually (eventually_gt_atTop 0)).and
    (Ioo_mem_nhdsLT hRb1)
  obtain ⟨R₁, hpos, hR₁⟩ := hev.exists
  have hcont : ContinuousOn P.f (Icc 1 R₁) := by
    intro R hR
    have hv := valid_of_mem_Ico (P := P) hR.1 (lt_of_le_of_lt hR.2 hR₁.2)
    refine ContinuousAt.continuousWithinAt ?_
    exact tendsto_finsetSum _ fun j _ => (term_continuousAt (hv.2 j).1 (hv.2 j).2.ne).tendsto
  obtain ⟨R, hR, hfR⟩ := intermediate_value_Ioo hR₁.1.le hcont ⟨f_one_neg, hpos⟩
  exact ⟨R, hR.1, hR.2.trans hR₁.2, hfR⟩

/-! ### Pareto tail of a type with `β_j R > 1` -/

/-- Survival probabilities of the geometric age distribution:
`P(age ≥ n) = Σ_{k ≥ n} p(1-p)^k = (1-p)^n`. -/
theorem geometric_tail {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑' k : ℕ, p * (1 - p) ^ (k + n) = (1 - p) ^ n := by
  have : ∀ k : ℕ, p * (1 - p) ^ (k + n) = (1 - p) ^ k * (p * (1 - p) ^ n) := fun k => by
    rw [pow_add]; ring
  simp_rw [this]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel]
  have := hp0.ne'
  field_simp

/-- With growth factor `G > 1`, wealth `G^k w₀` of an agent of age `k` is at least `G^n w₀` iff
`k ≥ n`. Hence `P(w ≥ G^n w₀) = Σ_k p(1-p)^k 1{G^k w₀ ≥ G^n w₀} = (1-p)^n`. -/
theorem prob_wealth_ge {p G w₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hG : 1 < G) (hw : 0 < w₀)
    (n : ℕ) :
    ∑' k : ℕ, (if G ^ n * w₀ ≤ G ^ k * w₀ then p * (1 - p) ^ k else 0) = (1 - p) ^ n := by
  have hiff : ∀ k : ℕ, G ^ n * w₀ ≤ G ^ k * w₀ ↔ n ≤ k := fun k => by
    rw [mul_le_mul_iff_left₀ hw, pow_le_pow_iff_right₀ hG]
  simp_rw [hiff]
  have hsum : Summable (fun k : ℕ => if n ≤ k then p * (1 - p) ^ k else 0) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => ?_) ((summable_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)).mul_left p)
    split_ifs
    · exact le_rfl
    · positivity
  rw [← hsum.sum_add_tsum_nat_add n]
  have h1 : ∑ k ∈ Finset.range n, (if n ≤ k then p * (1 - p) ^ k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => ite_eq_right_iff.2 fun h => absurd h (by simpa using hk)
  have h2 : ∀ k : ℕ, (if n ≤ k + n then p * (1 - p) ^ (k + n) else 0) = p * (1 - p) ^ (k + n) :=
    fun k => ite_eq_left_iff.2 fun h => absurd (by omega) h
  rw [h1, zero_add]
  simp_rw [h2]
  exact geometric_tail hp0 hp1 n

/-- On the grid `x = G^n w₀`, the tail probability is exactly Pareto:
`(1-p)^n = (x/w₀)^{-α}` with `α = -log(1-p)/log G`. -/
theorem pareto_on_grid {p G w₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hG : 1 < G) (hw : 0 < w₀)
    (n : ℕ) :
    (1 - p) ^ n = (G ^ n * w₀ / w₀) ^ (-(-log (1 - p) / log G)) := by
  have hlogG : 0 < log G := log_pos hG
  have hq : 0 < 1 - p := by linarith
  rw [mul_div_cancel_right₀ _ hw.ne', rpow_def_of_pos (pow_pos (by linarith) n), log_pow]
  conv_lhs => rw [← exp_log (pow_pos hq n), log_pow]
  congr 1
  field_simp

omit [Fintype ι] in
/-- The Pareto exponent in the paper's form: with `G = (βR)^{1/γ}`,
`-log(1-p)/log G = -γ log(1-p)/log(βR)` (eq. (zeta)). -/
theorem alpha_eq (j : ι) {R : ℝ} (hR : 0 < R) (h : 1 < P.β j * R) :
    -log (1 - P.p j) / log (P.G j R) = -P.γ j * log (1 - P.p j) / log (P.β j * R) := by
  have hγ := P.hγ j
  have hlog : 0 < log (P.β j * R) := log_pos h
  rw [G, log_rpow (mul_pos (P.hβ0 j) hR)]
  field_simp

/-- **Eq. (zeta).** For a type with `β_j R > 1` in a valid equilibrium, `α_j > 1`. -/
theorem one_lt_alpha (j : ι) {R : ℝ} (hR : P.Valid R) (h : 1 < P.β j * R) :
    1 < -log (1 - P.p j) / log (P.G j R) := by
  have hq := one_sub_p_pos (P := P) j
  have hG := (one_lt_G_iff j hR.1).2 h
  have hlogG : 0 < log (P.G j R) := log_pos hG
  have hlt : log ((1 - P.p j) * P.G j R) < 0 :=
    log_neg (mul_pos hq (G_pos j hR.1)) (hR.2 j).2
  rw [log_mul hq.ne' (G_pos j hR.1).ne'] at hlt
  rw [lt_div_iff₀ hlogG]
  linarith

end WealthImpossibility.Pareto
