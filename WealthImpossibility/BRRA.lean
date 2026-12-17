import Mathlib

/-!
# Bounded relative risk aversion (Lemma `lem:BRRA`, and the scaling bound used in Prop. 5')

Marginal utility `u' = up` is positive and strictly decreasing on `(0, ∞)`, with derivative
`u'' = upd` there. The local relative risk aversion is `γ(x) = -x u''(x)/u'(x)` (eq. (RRA)).

The key identity of the paper, eq. (logalpha),
`log u'(x) - log u'(y) = ∫_1^{y/x} γ(xs)/s ds`, is used only through the inequalities it implies.
We obtain these from the monotonicity of `s ↦ log u'(s) + M log s`, whose derivative is
`(M - γ(s))/s`.

* `up_le_rpow_mul`: if `γ ≤ γ̄` on `(0, ∞)` (Assumption 3' of the corrigendum), then
  `u'(λx) ≤ λ^{-γ̄} u'(x)` for `λ ∈ (0, 1]`. This is the step "the proof of Lemma 11 in ST
  implies `y/x ≥ κ^{-1/γ}`" in the proof of Proposition 5'.
* `ConsRatio`: condition (consratio), `liminf_{x→∞} (u')⁻¹(κ u'(x))/x > 1` for every
  `κ ∈ (0, 1)`, stated without the inverse function: there are `c > 1` and `x̄` such that
  `y/x ≥ c` whenever `x ≥ x̄`, `y > 0` and `u'(y) = κ u'(x)`.
* `consRatio_of_limsup_lt_top`: Lemma `lem:BRRA` (1).
* `ratio_lt_of_tendsto_top`, `exists_preimage`, `not_consRatio_of_tendsto_top`:
  Lemma `lem:BRRA` (2) (this direction also uses `u'(∞) = 0`).
-/

open Real Set Filter Topology

namespace WealthImpossibility.BRRA

variable {up upd : ℝ → ℝ}

/-- If `γ ≤ M` on `[x₀, ∞)`, then `s ↦ log u'(s) + M log s` is increasing there. -/
lemma monotoneOn_log_add (hup : ∀ x, 0 < x → 0 < up x)
    (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    {M x₀ : ℝ} (hx₀ : 0 < x₀) (hγ : ∀ x, x₀ ≤ x → -x * upd x / up x ≤ M) :
    MonotoneOn (fun s => log (up s) + M * log s) (Ici x₀) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun s => log (up s) + M * log s)
      (upd x / up x + M * x⁻¹) x :=
    fun x hx => ((hder x hx).log (hup x hx).ne').add ((hasDerivAt_log hx.ne').const_mul M)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => upd x / up x + M * x⁻¹)
    (convex_Ici x₀)
    (fun x hx => (hd x (lt_of_lt_of_le hx₀ hx)).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hd x (lt_trans hx₀ hx)).hasDerivWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hx₀ hx
    have h := hγ x hx.le
    have h1 : -(upd x / up x) * x ≤ M := by
      have : -x * upd x / up x = -(upd x / up x) * x := by ring
      linarith
    have h2 : -(upd x / up x) ≤ M / x := (le_div_iff₀ hx0).2 h1
    rw [← div_eq_mul_inv]
    linarith

/-- If `γ ≥ M` on `[x₀, ∞)`, then `s ↦ log u'(s) + M log s` is decreasing there. -/
lemma antitoneOn_log_add (hup : ∀ x, 0 < x → 0 < up x)
    (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    {M x₀ : ℝ} (hx₀ : 0 < x₀) (hγ : ∀ x, x₀ ≤ x → M ≤ -x * upd x / up x) :
    AntitoneOn (fun s => log (up s) + M * log s) (Ici x₀) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun s => log (up s) + M * log s)
      (upd x / up x + M * x⁻¹) x :=
    fun x hx => ((hder x hx).log (hup x hx).ne').add ((hasDerivAt_log hx.ne').const_mul M)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => upd x / up x + M * x⁻¹)
    (convex_Ici x₀)
    (fun x hx => (hd x (lt_of_lt_of_le hx₀ hx)).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hd x (lt_trans hx₀ hx)).hasDerivWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hx₀ hx
    have h := hγ x hx.le
    have h1 : M ≤ -(upd x / up x) * x := by
      have : -x * upd x / up x = -(upd x / up x) * x := by ring
      linarith
    have h2 : M / x ≤ -(upd x / up x) := (div_le_iff₀ hx0).2 h1
    rw [← div_eq_mul_inv]
    linarith

/-- **Scaling bound under global BRRA.** If `γ(x) ≤ γ̄` for all `x > 0`, then
`u'(λx) ≤ λ^{-γ̄} u'(x)` for all `x > 0` and `λ ∈ (0, 1]`. -/
theorem up_le_rpow_mul (hup : ∀ x, 0 < x → 0 < up x)
    (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    {γ : ℝ} (hγ : ∀ x, 0 < x → -x * upd x / up x ≤ γ) {x l : ℝ} (hx : 0 < x) (hl0 : 0 < l)
    (hl1 : l ≤ 1) : up (l * x) ≤ l ^ (-γ) * up x := by
  have hlx : 0 < l * x := mul_pos hl0 hx
  have hmono := monotoneOn_log_add hup hder hlx (fun s hs => hγ s (lt_of_lt_of_le hlx hs))
  have hle : l * x ≤ x := by nlinarith
  have := hmono (mem_Ici.2 le_rfl) (show x ∈ Ici (l * x) from hle) hle
  simp only at this
  rw [log_mul hl0.ne' hx.ne'] at this
  have hlog : log (up (l * x)) ≤ log (up x) + log l * (-γ) := by linarith
  calc up (l * x) = exp (log (up (l * x))) := (exp_log (hup _ hlx)).symm
    _ ≤ exp (log (up x) + log l * (-γ)) := exp_le_exp.2 hlog
    _ = l ^ (-γ) * up x := by rw [exp_add, exp_log (hup x hx), rpow_def_of_pos hl0, mul_comm]

/-- Condition (consratio): for every `κ ∈ (0, 1)`,
`liminf_{x→∞} (u')⁻¹(κ u'(x))/x > 1`. -/
def ConsRatio (up : ℝ → ℝ) : Prop :=
  ∀ κ, 0 < κ → κ < 1 → ∃ c > 1, ∃ x₀, ∀ x ≥ x₀, ∀ y > 0, up y = κ * up x → c ≤ y / x

/-- **Lemma `lem:BRRA` (1), quantitative form.** If `γ ≤ M` on `[x₀, ∞)` with `M > 0`, then
`y/x ≥ κ^{-1/M}` whenever `x ≥ x₀`, `y > 0` and `u'(y) = κ u'(x)` (eq. (liminf1)). -/
theorem ratio_ge (hup : ∀ x, 0 < x → 0 < up x) (hanti : StrictAntiOn up (Ioi 0))
    (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    {M x₀ : ℝ} (hM : 0 < M) (hx₀ : 0 < x₀) (hγ : ∀ x, x₀ ≤ x → -x * upd x / up x ≤ M)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {x y : ℝ} (hx : x₀ ≤ x) (hy : 0 < y)
    (hxy : up y = κ * up x) : κ ^ (-1 / M) ≤ y / x := by
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hupx := hup x hx0
  have hlt : up y < up x := by rw [hxy]; nlinarith
  have hxy' : x < y := (hanti.lt_iff_gt hy hx0).1 hlt
  have hmono := monotoneOn_log_add hup hder hx₀ hγ
  have := hmono (show x ∈ Ici x₀ from hx) (show y ∈ Ici x₀ from hx.trans hxy'.le) hxy'.le
  simp only at this
  rw [hxy, log_mul hκ0.ne' hupx.ne'] at this
  have hlog : -log κ / M ≤ log (y / x) := by
    rw [log_div hy.ne' hx0.ne', div_le_iff₀ hM]
    linarith
  calc κ ^ (-1 / M) = exp (-log κ / M) := by rw [rpow_def_of_pos hκ0]; ring_nf
    _ ≤ exp (log (y / x)) := exp_le_exp.2 hlog
    _ = y / x := exp_log (div_pos hy hx0)

/-- **Lemma `lem:BRRA` (1).** If `limsup_{x→∞} γ(x) < ∞` (that is, `γ ≤ M` on some `[x₀, ∞)`),
condition (consratio) holds. -/
theorem consRatio_of_limsup_lt_top (hup : ∀ x, 0 < x → 0 < up x)
    (hanti : StrictAntiOn up (Ioi 0)) (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    (hγ : ∃ M x₀, 0 < x₀ ∧ ∀ x, x₀ ≤ x → -x * upd x / up x ≤ M) : ConsRatio up := by
  obtain ⟨M, x₀, hx₀, hγ⟩ := hγ
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hγ' : ∀ x, x₀ ≤ x → -x * upd x / up x ≤ M' := fun x hx => (hγ x hx).trans (le_max_left _ _)
  intro κ hκ0 hκ1
  refine ⟨κ ^ (-1 / M'), ?_, x₀, fun x hx y hy hxy => ratio_ge hup hanti hder hM' hx₀ hγ' hκ0 hκ1
    hx hy hxy⟩
  exact one_lt_rpow_of_pos_of_lt_one_of_neg hκ0 hκ1 (div_neg_of_neg_of_pos (by norm_num) hM')

/-- **Lemma `lem:BRRA` (2), quantitative form.** If `γ(x) → ∞`, then for every `κ ∈ (0, 1)` and
`c > 1`, eventually `y/x < c` whenever `u'(y) = κ u'(x)`. -/
theorem ratio_lt_of_tendsto_top (hup : ∀ x, 0 < x → 0 < up x)
    (hanti : StrictAntiOn up (Ioi 0)) (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    (hγ : ∀ M, ∃ x₀, 0 < x₀ ∧ ∀ x, x₀ ≤ x → M ≤ -x * upd x / up x)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {c : ℝ} (hc : 1 < c) :
    ∃ x₀, ∀ x ≥ x₀, ∀ y > 0, up y = κ * up x → y / x < c := by
  have hlogc : 0 < log c := log_pos hc
  have hlogκ : log κ < 0 := log_neg hκ0 hκ1
  set M := -2 * log κ / log c
  have hM : 0 < M := div_pos (by linarith) hlogc
  obtain ⟨x₀, hx₀, hγ⟩ := hγ M
  refine ⟨x₀, fun x hx y hy hxy => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hupx := hup x hx0
  have hlt : up y < up x := by rw [hxy]; nlinarith
  have hxy' : x < y := (hanti.lt_iff_gt hy hx0).1 hlt
  have hanti' := antitoneOn_log_add hup hder hx₀ hγ
  have := hanti' (show x ∈ Ici x₀ from hx) (show y ∈ Ici x₀ from hx.trans hxy'.le) hxy'.le
  simp only at this
  rw [hxy, log_mul hκ0.ne' hupx.ne'] at this
  -- `M log(y/x) ≤ -log κ`, so `log(y/x) ≤ log c / 2 < log c`.
  have hlog : log (y / x) ≤ log c / 2 := by
    rw [log_div hy.ne' hx0.ne']
    have h1 : M * (log y - log x) ≤ -log κ := by linarith
    have h2 : M * (log c / 2) = -log κ := by
      simp only [M]; field_simp
    by_contra h
    have := mul_lt_mul_of_pos_left (not_le.1 h) hM
    linarith
  have := (log_lt_log_iff (div_pos hy hx0) (by linarith)).1 (by linarith : log (y / x) < log c)
  exact this

/-- If `u'` is continuous on `(0, ∞)` with `u'(∞) = 0`, then for every `x > 0` and `κ ∈ (0, 1)`
there is `y > 0` with `u'(y) = κ u'(x)`. -/
theorem exists_preimage (hup : ∀ x, 0 < x → 0 < up x) (hcont : ContinuousOn up (Ioi 0))
    (htop : Tendsto up atTop (𝓝 0)) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {x : ℝ} (hx : 0 < x) :
    ∃ y > 0, up y = κ * up x := by
  have hupx := hup x hx
  obtain ⟨b, hb, hbx⟩ := ((htop.eventually (gt_mem_nhds (mul_pos hκ0 hupx))).and
    (eventually_ge_atTop x)).exists
  obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc' hbx (hcont.mono fun s hs => lt_of_lt_of_le hx hs.1)
    ⟨hb.le, by nlinarith⟩
  exact ⟨y, lt_of_lt_of_le hx hy.1, hyeq⟩

/-- **Lemma `lem:BRRA` (2).** If `γ(x) → ∞` (and `u'(∞) = 0`), condition (consratio) fails. -/
theorem not_consRatio_of_tendsto_top (hup : ∀ x, 0 < x → 0 < up x)
    (hanti : StrictAntiOn up (Ioi 0)) (hcont : ContinuousOn up (Ioi 0))
    (htop : Tendsto up atTop (𝓝 0)) (hder : ∀ x, 0 < x → HasDerivAt up (upd x) x)
    (hγ : ∀ M, ∃ x₀, 0 < x₀ ∧ ∀ x, x₀ ≤ x → M ≤ -x * upd x / up x) : ¬ ConsRatio up := by
  intro h
  obtain ⟨c, hc, x₁, hx₁⟩ := h (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨x₂, hx₂⟩ := ratio_lt_of_tendsto_top hup hanti hder hγ (κ := 1 / 2) (by norm_num)
    (by norm_num) hc
  set x := max (max x₁ x₂) 1
  have hx : 0 < x := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨y, hy, hxy⟩ := exists_preimage hup hcont htop (κ := 1 / 2) (by norm_num) (by norm_num) hx
  have h1 := hx₁ x ((le_max_left _ _).trans (le_max_left _ _)) y hy hxy
  have h2 := hx₂ x ((le_max_right _ _).trans (le_max_left _ _)) y hy hxy
  linarith

end WealthImpossibility.BRRA
