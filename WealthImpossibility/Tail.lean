import Mathlib

/-!
# Tail thickness via the moment generating function (Section 2)

For a real random variable `X` on a probability space `(Ω, μ)` we use the moment generating
function with values in `[0, ∞]`, `M_X(s) = E[e^{sX}]` (`mgfE`), and the moments of the positive
part `E[X₊^s]` (`posMoment`, with the convention `0⁰ = 1` of `Real.rpow`).

* `LightTailed`: `M_X(s) < ∞` for some `s > 0` (Definition 1).
* `expDecayRate`: `λ = sup {s ≥ 0 | M_X(s) < ∞}`, eq. (abscissa).
* `polyDecayRate`: `α = sup {s ≥ 0 | E[X₊^s] < ∞}`, eq. (Pareto).
* Uniform versions for a family `(X_t)_{t ∈ 𝒯}`, with `sup_t` in front of the expectation.

Results:
* `not_lightTailed_of_pareto_lower_bound`: the remark after Definition 1.
* `prob_gt_le_mgfE_mul_exp`: Lemma `lem:exptail`.
* `eventually_prob_gt_le_exp`: eq. (expdecay), in the form "for every `s' < λ`,
  eventually `P(X > x) ≤ e^{-s'x}`", which is `limsup (1/x) log P(X > x) ≤ -λ`.
* `prob_gt_le_unifMgf_mul_exp`: the uniform exponential bound for uniformly light tails.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

namespace WealthImpossibility

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Moment generating function `M_X(s) = E[e^{sX}] ∈ [0, ∞]`. -/
noncomputable def mgfE (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (exp (s * X ω)) ∂μ

/-- `X` has a light upper tail: `M_X(s) < ∞` for some `s > 0`. -/
def LightTailed (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ s > 0, mgfE μ X s < ∞

/-- Exponential decay rate `λ = sup {s ≥ 0 | M_X(s) < ∞} ∈ [0, ∞]`. -/
noncomputable def expDecayRate (μ : Measure Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : mgfE μ X s < ∞), ENNReal.ofReal s

/-- Moment of the positive part, `E[X₊^s] ∈ [0, ∞]` (with `0⁰ = 1`). -/
noncomputable def posMoment (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (max (X ω) 0 ^ s) ∂μ

/-- Polynomial decay rate `α = sup {s ≥ 0 | E[X₊^s] < ∞} ∈ [0, ∞]`. -/
noncomputable def polyDecayRate (μ : Measure Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : posMoment μ X s < ∞), ENNReal.ofReal s

section Uniform

variable {ι : Type*}

/-- `M_𝒯(s) = sup_t E[e^{sX_t}]`. -/
noncomputable def unifMgf (μ : Measure Ω) (X : ι → Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ i, mgfE μ (X i) s

/-- The family `(X_t)` is uniformly light-tailed: `M_𝒯(s) < ∞` for some `s > 0`. -/
def UniformlyLightTailed (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∃ s > 0, unifMgf μ X s < ∞

/-- Exponential decay rate of a family: `sup {s ≥ 0 | M_𝒯(s) < ∞}`. -/
noncomputable def unifExpDecayRate (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : unifMgf μ X s < ∞), ENNReal.ofReal s

/-- `sup_t E[(X_t)₊^s]`. -/
noncomputable def unifPosMoment (μ : Measure Ω) (X : ι → Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ i, posMoment μ (X i) s

/-- Polynomial decay rate of a family: `sup {s ≥ 0 | sup_t E[(X_t)₊^s] < ∞}`. -/
noncomputable def unifPolyDecayRate (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : unifPosMoment μ X s < ∞), ENNReal.ofReal s

end Uniform

/-- Markov's inequality in the form used throughout: `e^{sx} P(X > x) ≤ M_X(s)` for `s ≥ 0`. -/
theorem exp_mul_prob_gt_le_mgfE (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) {s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) :
    ENNReal.ofReal (exp (s * x)) * μ {ω | x < X ω} ≤ mgfE μ X s := by
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (exp (s * X ω))) μ :=
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul hX))).aemeasurable
  calc ENNReal.ofReal (exp (s * x)) * μ {ω | x < X ω}
      ≤ ENNReal.ofReal (exp (s * x)) *
          μ {ω | ENNReal.ofReal (exp (s * x)) ≤ ENNReal.ofReal (exp (s * X ω))} := by
        refine mul_le_mul_right (measure_mono fun ω (hω : x < X ω) => ?_) _
        exact ENNReal.ofReal_le_ofReal
          (exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hω) hs))
    _ ≤ mgfE μ X s := mul_meas_ge_le_lintegral₀ hmeas _

/-- **Lemma `lem:exptail`.** `P(X > x) ≤ M_X(s) e^{-sx}` for all `x` and all `s ≥ 0`. -/
theorem prob_gt_le_mgfE_mul_exp (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) {s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) :
    μ {ω | x < X ω} ≤ mgfE μ X s * ENNReal.ofReal (exp (-(s * x))) := by
  have h := exp_mul_prob_gt_le_mgfE μ hX hs x
  have hpos : ENNReal.ofReal (exp (s * x)) ≠ 0 := by simp [exp_pos]
  calc μ {ω | x < X ω}
      = ENNReal.ofReal (exp (-(s * x))) * (ENNReal.ofReal (exp (s * x)) * μ {ω | x < X ω}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (exp (-(s * x))) * mgfE μ X s := by gcongr
    _ = mgfE μ X s * ENNReal.ofReal (exp (-(s * x))) := mul_comm _ _

/-- Uniform version: `sup_t P(X_t > x) ≤ M_𝒯(s) e^{-sx}`. -/
theorem prob_gt_le_unifMgf_mul_exp {ι : Type*} (μ : Measure Ω) {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) (i : ι) :
    μ {ω | x < X i ω} ≤ unifMgf μ X s * ENNReal.ofReal (exp (-(s * x))) :=
  (prob_gt_le_mgfE_mul_exp μ (hX i) hs x).trans (by gcongr; exact le_iSup (fun i => mgfE μ (X i) s) i)

/-- **Remark after Definition 1.** If `P(X > x) ≥ A x^{-α}` for all large `x`, with `A > 0`,
then `E[e^{sX}] = ∞` for every `s > 0`; in particular `X` is heavy-tailed. -/
theorem mgfE_eq_top_of_pareto_lower_bound (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X)
    {A α : ℝ} (hA : 0 < A)
    (hP : ∀ᶠ x in atTop, ENNReal.ofReal (A * x ^ (-α)) ≤ μ {ω | x < X ω})
    {s : ℝ} (hs : 0 < s) : mgfE μ X s = ∞ := by
  rw [← top_le_iff]
  have hlim : Tendsto (fun x : ℝ => A * (exp (s * x) / x ^ α)) atTop atTop :=
    (tendsto_exp_mul_div_rpow_atTop α s hs).const_mul_atTop hA
  have hlim' : Tendsto (fun x : ℝ => ENNReal.ofReal (A * (exp (s * x) / x ^ α))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp hlim
  refine le_of_tendsto hlim' ?_
  filter_upwards [hP, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  calc ENNReal.ofReal (A * (exp (s * x) / x ^ α))
      = ENNReal.ofReal (exp (s * x)) * ENNReal.ofReal (A * x ^ (-α)) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, rpow_neg hx0.le]
        ring_nf
    _ ≤ ENNReal.ofReal (exp (s * x)) * μ {ω | x < X ω} := by gcongr
    _ ≤ mgfE μ X s := exp_mul_prob_gt_le_mgfE μ hX hs.le x

theorem not_lightTailed_of_pareto_lower_bound (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X)
    {A α : ℝ} (hA : 0 < A)
    (hP : ∀ᶠ x in atTop, ENNReal.ofReal (A * x ^ (-α)) ≤ μ {ω | x < X ω}) :
    ¬ LightTailed μ X := by
  rintro ⟨s, hs, hfin⟩
  rw [mgfE_eq_top_of_pareto_lower_bound μ hX hA hP hs] at hfin
  exact lt_irrefl _ hfin

/-- If `s' < λ`, there is `s ∈ (s', ∞)`, `s ≥ 0`, with `M_X(s) < ∞`. -/
theorem exists_mgfE_lt_top_of_lt_expDecayRate (μ : Measure Ω) (X : Ω → ℝ) {s' : ℝ}
    (h : ENNReal.ofReal s' < expDecayRate μ X) :
    ∃ s, s' < s ∧ 0 ≤ s ∧ mgfE μ X s < ∞ := by
  unfold expDecayRate at h
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 h
  obtain ⟨hs0, hs⟩ := lt_iSup_iff.1 hs
  obtain ⟨hfin, hs⟩ := lt_iSup_iff.1 hs
  refine ⟨s, ?_, hs0, hfin⟩
  by_contra hle
  replace hle := not_lt.1 hle
  exact absurd (ENNReal.ofReal_le_ofReal hle) (not_le.2 hs)

/-- **Eq. (expdecay).** For every `s' < λ` and all large `x`, `P(X > x) ≤ e^{-s'x}`.
Equivalently, `limsup_{x→∞} (1/x) log P(X > x) ≤ -λ`. -/
theorem eventually_prob_gt_le_exp (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) {s' : ℝ} (hs' : ENNReal.ofReal s' < expDecayRate μ X) :
    ∀ᶠ x in atTop, μ {ω | x < X ω} ≤ ENNReal.ofReal (exp (-(s' * x))) := by
  obtain ⟨s, hss', hs0, hfin⟩ := exists_mgfE_lt_top_of_lt_expDecayRate μ X hs'
  set C := (mgfE μ X s).toReal
  -- `C e^{-(s - s') x} → 0`, so eventually `C e^{-(s-s')x} ≤ 1`.
  have hlim : Tendsto (fun x : ℝ => C * exp (-((s - s') * x))) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => exp (-((s - s') * x))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (s - s') * x) atTop atTop :=
        tendsto_id.const_mul_atTop (sub_pos.2 hss')
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1 |>.congr (fun x => rfl)
    simpa using this.const_mul C
  filter_upwards [(hlim.eventually (ge_mem_nhds zero_lt_one))] with x hx
  calc μ {ω | x < X ω} ≤ mgfE μ X s * ENNReal.ofReal (exp (-(s * x))) :=
        prob_gt_le_mgfE_mul_exp μ hX hs0 x
    _ = ENNReal.ofReal (C * exp (-((s - s') * x))) * ENNReal.ofReal (exp (-(s' * x))) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, ENNReal.ofReal_mul
          (by positivity), ENNReal.ofReal_toReal hfin.ne]
        ring_nf
    _ ≤ 1 * ENNReal.ofReal (exp (-(s' * x))) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 hx
    _ = _ := one_mul _

end WealthImpossibility
