import WealthImpossibility.Tail

/-!
# Theorem `thm:tailbound`: processes with an AR(1)-type upper bound inherit the tails of shocks

Setting: `φ : ℝ → ℝ` (only its values on `[0, ∞)` matter), with
* `φ ≥ 0` on `[0, ∞)` (the paper has `φ : ℝ₊ → ℝ₊`),
* (i) `φ` bounded above on every bounded set `[0, b]`,
* (ii) `limsup_{x→∞} φ(x)/x ≤ ρ < 1`, stated as: for every `ρ' > ρ`, eventually `φ(x) ≤ ρ' x`.

A nonnegative process `X_0 = X₀ (constant), X_1, X_2, …` and nonnegative shocks `Y_1, Y_2, …`
satisfy `X_t ≤ φ(X_{t-1}) + Y_t` (eq. (ub1)). In Lean the families `{X_t}_{t≥1}` and
`{Y_t}_{t≥1}` are `fun t => X (t+1)` and `fun t => Y (t+1)`.

Proof differences from the paper:
* Part (ii): instead of iterating (ub2) and Hölder's inequality, we use convexity of `exp`
  in one step, `e^{σX_{t+1}} ≤ ρ' e^{σX_t} + (1-ρ') e^{s(Y_{t+1}+M)}` with `σ = (1-ρ')s`,
  and induction. The bound obtained is the same: `E[e^{σX_t}] ≤ max(e^{σX₀}, e^{sM} f(s))`.
* Part (iii): Minkowski's inequality is applied to `X_{t+1} ≤ ρ'X_t + (Y_{t+1} + M)`, as in the
  paper; the hypothesis that `{Y_t}` is heavy-tailed is not needed.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

namespace WealthImpossibility

/-- First step of the proof: `φ(x) ≤ ρ' x + M` for all `x ≥ 0`. -/
theorem exists_affine_bound {φ : ℝ → ℝ} (hφb : ∀ b, ∃ M, ∀ x ∈ Icc 0 b, φ x ≤ M)
    {ρ' : ℝ} (hρ'0 : 0 ≤ ρ') (hφρ : ∀ᶠ x in atTop, φ x ≤ ρ' * x) :
    ∃ M, 0 ≤ M ∧ ∀ x, 0 ≤ x → φ x ≤ ρ' * x + M := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hφρ
  obtain ⟨M, hM⟩ := hφb x₀
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  rcases le_total x x₀ with h | h
  · have := hM x ⟨hx, h⟩
    nlinarith [le_max_left M 0, mul_nonneg hρ'0 hx]
  · have := hx₀ x h
    linarith [le_max_right M 0]

/-- Since `φ ≥ 0`, its asymptotic slope bound `ρ` is nonnegative. -/
theorem nonneg_of_slope_bound {φ : ℝ → ℝ} (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) {ρ : ℝ}
    (hφρ : ∀ ρ' > ρ, ∀ᶠ x in atTop, φ x ≤ ρ' * x) : 0 ≤ ρ := by
  by_contra h
  replace h := not_le.1 h
  obtain ⟨x, hx1, hx2⟩ := ((hφρ (ρ / 2) (by linarith)).and (eventually_gt_atTop 0)).exists
  have := hφ0 x hx2.le
  nlinarith

/-- Iterating `a_{t+1} ≤ r a_t + K` with `K ≤ (1-r) C` and `a_0 ≤ C` keeps `a_t ≤ C`. -/
theorem ennreal_rec_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {a : ℕ → ℝ≥0∞} {K C : ℝ≥0∞}
    (h0 : a 0 ≤ C) (hK : K ≤ ENNReal.ofReal (1 - r) * C)
    (hstep : ∀ t, a (t + 1) ≤ ENNReal.ofReal r * a t + K) : ∀ t, a t ≤ C := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    calc a (t + 1) ≤ ENNReal.ofReal r * a t + K := hstep t
      _ ≤ ENNReal.ofReal r * C + ENNReal.ofReal (1 - r) * C := by gcongr
      _ = C := by
        rw [← add_mul, ← ENNReal.ofReal_add hr0 (by linarith)]
        simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {φ : ℝ → ℝ} {ρ : ℝ} {X Y : ℕ → Ω → ℝ} {X₀ : ℝ}

omit [MeasurableSpace Ω] in
/-- **Theorem `thm:tailbound` (i).** If the shocks are bounded (compact support in `[0, ∞)`),
so is the process. -/
theorem tailbound_bounded (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hφb : ∀ b, ∃ M, ∀ x ∈ Icc 0 b, φ x ≤ M) (hρ1 : ρ < 1)
    (hφρ : ∀ ρ' > ρ, ∀ᶠ x in atTop, φ x ≤ ρ' * x)
    (hX0 : ∀ ω, X 0 ω = X₀) (hX : ∀ t ω, 0 ≤ X t ω)
    (hrec : ∀ t ω, X (t + 1) ω ≤ φ (X t ω) + Y (t + 1) ω)
    (hYb : ∃ B, ∀ t ω, Y (t + 1) ω ≤ B) :
    ∃ B', ∀ t ω, X (t + 1) ω ≤ B' := by
  have hρ0 := nonneg_of_slope_bound hφ0 hφρ
  set ρ' := (ρ + 1) / 2
  have hρ'0 : 0 ≤ ρ' := by positivity
  have hρ'1 : ρ' < 1 := by simp only [ρ']; linarith
  obtain ⟨M, -, hM⟩ := exists_affine_bound hφb hρ'0 (hφρ ρ' (by simp only [ρ']; linarith))
  obtain ⟨B, hB⟩ := hYb
  set C := max X₀ ((B + M) / (1 - ρ'))
  have hpos : 0 < 1 - ρ' := by linarith
  have hC : B + M ≤ (1 - ρ') * C := by
    have := le_max_right X₀ ((B + M) / (1 - ρ'))
    rwa [div_le_iff₀' hpos] at this
  have key : ∀ t ω, X t ω ≤ C := by
    intro t
    induction t with
    | zero => intro ω; rw [hX0]; exact le_max_left _ _
    | succ t ih =>
      intro ω
      have h1 := hrec t ω
      have h2 := hM _ (hX t ω)
      have h3 := hB t ω
      have h4 := mul_le_mul_of_nonneg_left (ih ω) hρ'0
      nlinarith
  exact ⟨C, fun t ω => key (t + 1) ω⟩

/-- The moment generating function bound behind Theorem `thm:tailbound` (ii): if
`sup_t E[e^{sY_t}] < ∞`, `s ≥ 0`, and `ρ < ρ' < 1`, then `sup_t E[e^{(1-ρ')sX_t}] < ∞`. -/
theorem tailbound_unifMgf_lt_top [IsProbabilityMeasure μ]
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hφb : ∀ b, ∃ M, ∀ x ∈ Icc 0 b, φ x ≤ M)
    (hφρ : ∀ ρ' > ρ, ∀ᶠ x in atTop, φ x ≤ ρ' * x)
    (hX0 : ∀ ω, X 0 ω = X₀) (hX : ∀ t ω, 0 ≤ X t ω)
    (hrec : ∀ t ω, X (t + 1) ω ≤ φ (X t ω) + Y (t + 1) ω)
    {s : ℝ} (hs0 : 0 ≤ s) (hfin : unifMgf μ (fun t => Y (t + 1)) s < ∞)
    {ρ' : ℝ} (hρρ' : ρ < ρ') (hρ'1 : ρ' < 1) :
    unifMgf μ (fun t => X (t + 1)) ((1 - ρ') * s) < ∞ := by
  have hρ0 := nonneg_of_slope_bound hφ0 hφρ
  have hρ'0 : 0 ≤ ρ' := by linarith
  obtain ⟨M, -, hM⟩ := exists_affine_bound hφb hρ'0 (hφρ ρ' hρρ')
  set σ := (1 - ρ') * s
  have hσ0 : 0 ≤ σ := mul_nonneg (by linarith) hs0
  set F := unifMgf μ (fun t => Y (t + 1)) s
  set C := max (ENNReal.ofReal (exp (σ * X₀))) (ENNReal.ofReal (exp (s * M)) * F)
  have hCfin : C < ∞ := max_lt ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hmeasX : ∀ t, Measurable (fun ω => ENNReal.ofReal (exp (σ * X t ω))) := fun t =>
    (((hXm t).const_mul σ).exp).ennreal_ofReal
  have hmeasY : ∀ t, Measurable (fun ω => ENNReal.ofReal (exp (s * Y t ω))) := fun t =>
    (((hYm t).const_mul s).exp).ennreal_ofReal
  have hbound : ∀ t, mgfE μ (X t) σ ≤ C := by
    refine ennreal_rec_bound (r := ρ') hρ'0 hρ'1.le (K := ENNReal.ofReal (1 - ρ') *
      (ENNReal.ofReal (exp (s * M)) * F)) ?_ (by gcongr; exact le_max_right _ _) ?_
    · simp only [mgfE, hX0, lintegral_const, measure_univ, mul_one]
      exact le_max_left _ _
    · intro t
      have hpt : ∀ ω, ENNReal.ofReal (exp (σ * X (t + 1) ω)) ≤
          ENNReal.ofReal ρ' * ENNReal.ofReal (exp (σ * X t ω)) +
          ENNReal.ofReal (1 - ρ') *
            (ENNReal.ofReal (exp (s * M)) * ENNReal.ofReal (exp (s * Y (t + 1) ω))) := by
        intro ω
        have hlin : σ * X (t + 1) ω ≤ ρ' * (σ * X t ω) + (1 - ρ') * (s * (Y (t + 1) ω + M)) := by
          have h1 := hrec t ω
          have h2 := hM _ (hX t ω)
          have : X (t + 1) ω ≤ ρ' * X t ω + (Y (t + 1) ω + M) := by linarith
          calc σ * X (t + 1) ω ≤ σ * (ρ' * X t ω + (Y (t + 1) ω + M)) :=
                mul_le_mul_of_nonneg_left this hσ0
            _ = _ := by simp only [σ]; ring
        have hconv := convexOn_exp.2 (mem_univ (σ * X t ω)) (mem_univ (s * (Y (t + 1) ω + M)))
          hρ'0 (by linarith : 0 ≤ 1 - ρ') (by ring)
        simp only [smul_eq_mul] at hconv
        have hexp : exp (σ * X (t + 1) ω) ≤
            ρ' * exp (σ * X t ω) + (1 - ρ') * (exp (s * M) * exp (s * Y (t + 1) ω)) := by
          calc exp (σ * X (t + 1) ω) ≤ exp (ρ' * (σ * X t ω) + (1 - ρ') * (s * (Y (t + 1) ω + M))) :=
                exp_le_exp.2 hlin
            _ ≤ ρ' * exp (σ * X t ω) + (1 - ρ') * exp (s * (Y (t + 1) ω + M)) := hconv
            _ = _ := by rw [← exp_add]; ring_nf
        calc ENNReal.ofReal (exp (σ * X (t + 1) ω))
            ≤ ENNReal.ofReal (ρ' * exp (σ * X t ω) +
                (1 - ρ') * (exp (s * M) * exp (s * Y (t + 1) ω))) := ENNReal.ofReal_le_ofReal hexp
          _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by positivity)),
              ENNReal.ofReal_mul hρ'0, ENNReal.ofReal_mul (by linarith),
              ENNReal.ofReal_mul (exp_pos _).le]
      calc mgfE μ (X (t + 1)) σ
          ≤ ∫⁻ ω, (ENNReal.ofReal ρ' * ENNReal.ofReal (exp (σ * X t ω)) +
              ENNReal.ofReal (1 - ρ') *
                (ENNReal.ofReal (exp (s * M)) * ENNReal.ofReal (exp (s * Y (t + 1) ω)))) ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal ρ' * mgfE μ (X t) σ + ENNReal.ofReal (1 - ρ') *
              (ENNReal.ofReal (exp (s * M)) * mgfE μ (Y (t + 1)) s) := by
            rw [lintegral_add_left ((hmeasX t).const_mul _), lintegral_const_mul _ (hmeasX t),
              lintegral_const_mul _ ((hmeasY (t + 1)).const_mul _),
              lintegral_const_mul _ (hmeasY (t + 1))]
            rfl
        _ ≤ ENNReal.ofReal ρ' * mgfE μ (X t) σ + ENNReal.ofReal (1 - ρ') *
              (ENNReal.ofReal (exp (s * M)) * F) := by
            gcongr
            exact le_iSup (fun t => mgfE μ (Y (t + 1)) s) t
  exact lt_of_le_of_lt (iSup_le fun t => hbound (t + 1)) hCfin

/-- **Theorem `thm:tailbound` (ii).** If `{Y_t}` is uniformly light-tailed with exponential decay
rate `λ`, then `{X_t}` is uniformly light-tailed with exponential decay rate `λ' ≥ (1-ρ)λ`. -/
theorem tailbound_light [IsProbabilityMeasure μ]
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hφb : ∀ b, ∃ M, ∀ x ∈ Icc 0 b, φ x ≤ M) (hρ1 : ρ < 1)
    (hφρ : ∀ ρ' > ρ, ∀ᶠ x in atTop, φ x ≤ ρ' * x)
    (hX0 : ∀ ω, X 0 ω = X₀) (hX : ∀ t ω, 0 ≤ X t ω)
    (hrec : ∀ t ω, X (t + 1) ω ≤ φ (X t ω) + Y (t + 1) ω)
    (hY : UniformlyLightTailed μ (fun t => Y (t + 1))) :
    UniformlyLightTailed μ (fun t => X (t + 1)) ∧
      ENNReal.ofReal (1 - ρ) * unifExpDecayRate μ (fun t => Y (t + 1)) ≤
        unifExpDecayRate μ (fun t => X (t + 1)) := by
  have key : ∀ s, 0 ≤ s → unifMgf μ (fun t => Y (t + 1)) s < ∞ → ∀ ρ' ∈ Ioo ρ 1,
      ENNReal.ofReal ((1 - ρ') * s) ≤ unifExpDecayRate μ (fun t => X (t + 1)) := by
    intro s hs0 hfin ρ' hρ'
    have hσ : 0 ≤ (1 - ρ') * s := mul_nonneg (by linarith [hρ'.2]) hs0
    exact le_iSup_of_le ((1 - ρ') * s) (le_iSup_of_le hσ (le_iSup_of_le
      (tailbound_unifMgf_lt_top hXm hYm hφ0 hφb hφρ hX0 hX hrec hs0 hfin hρ'.1 hρ'.2) le_rfl))
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hfin⟩ := hY
    refine ⟨(1 - (ρ + 1) / 2) * s, mul_pos (by linarith) hs, ?_⟩
    exact tailbound_unifMgf_lt_top hXm hYm hφ0 hφb hφρ hX0 hX hrec hs.le hfin
      (by linarith) (by linarith)
  · rw [unifExpDecayRate, ENNReal.mul_iSup]
    refine iSup_le fun s => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hs0 => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hfin => ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    have hlim : Tendsto (fun ρ' => ENNReal.ofReal ((1 - ρ') * s)) (𝓝[>] ρ)
        (𝓝 (ENNReal.ofReal ((1 - ρ) * s))) :=
      (ENNReal.tendsto_ofReal ((continuous_const.sub continuous_id).mul
        continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hρ1] with ρ' hρ'
    exact key s hs0 hfin ρ' hρ'

/-- For `f ≥ 0`, `E[f₊^q] = ‖f‖_q^q`. -/
theorem posMoment_eq_eLpNorm' {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {q : ℝ} (hq : 0 < q) :
    posMoment μ f q = eLpNorm' f q μ ^ q := by
  rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq, posMoment]
  congr 1
  funext ω
  rw [max_eq_left (hf ω), Real.enorm_of_nonneg (hf ω), ENNReal.ofReal_rpow_of_nonneg (hf ω) hq.le]

/-- The moment bound behind Theorem `thm:tailbound` (iii): for `s ≥ 1`, if
`sup_t E[Y_t^s] < ∞`, then `sup_t E[X_t^s] < ∞` (Minkowski's inequality). -/
theorem tailbound_unifPosMoment_lt_top [IsProbabilityMeasure μ]
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hφb : ∀ b, ∃ M, ∀ x ∈ Icc 0 b, φ x ≤ M) (hρ1 : ρ < 1)
    (hφρ : ∀ ρ' > ρ, ∀ᶠ x in atTop, φ x ≤ ρ' * x)
    (hX₀ : 0 ≤ X₀) (hX0 : ∀ ω, X 0 ω = X₀) (hX : ∀ t ω, 0 ≤ X t ω) (hY : ∀ t ω, 0 ≤ Y t ω)
    (hrec : ∀ t ω, X (t + 1) ω ≤ φ (X t ω) + Y (t + 1) ω)
    {s : ℝ} (hs1 : 1 ≤ s) (hfin : unifPosMoment μ (fun t => Y (t + 1)) s < ∞) :
    unifPosMoment μ (fun t => X (t + 1)) s < ∞ := by
  have hρ0 := nonneg_of_slope_bound hφ0 hφρ
  set ρ' := (ρ + 1) / 2
  have hρ'0 : 0 ≤ ρ' := by positivity
  have hρ'1 : ρ' < 1 := by simp only [ρ']; linarith
  obtain ⟨M, hM0, hM⟩ := exists_affine_bound hφb hρ'0 (hφρ ρ' (by simp only [ρ']; linarith))
  have hs0 : 0 < s := by linarith
  -- `G = sup_t ‖Y_t‖_s < ∞`.
  set G := ⨆ t, eLpNorm' (Y (t + 1)) s μ
  have hGfin : G < ∞ := by
    have hle : ∀ t, eLpNorm' (Y (t + 1)) s μ ≤ unifPosMoment μ (fun t => Y (t + 1)) s ^ (1 / s) := by
      intro t
      have h1 : posMoment μ (Y (t + 1)) s ≤ unifPosMoment μ (fun t => Y (t + 1)) s :=
        le_iSup (fun t => posMoment μ (Y (t + 1)) s) t
      rw [posMoment_eq_eLpNorm' (hY _) hs0] at h1
      calc eLpNorm' (Y (t + 1)) s μ = (eLpNorm' (Y (t + 1)) s μ ^ s) ^ (1 / s) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow h1 (by positivity)
    exact lt_of_le_of_lt (iSup_le hle) (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne)
  set K := G + ENNReal.ofReal M
  have hKfin : K ≠ ∞ := (ENNReal.add_lt_top.2 ⟨hGfin, ENNReal.ofReal_lt_top⟩).ne
  have hpos : ENNReal.ofReal (1 - ρ') ≠ 0 := by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  set C := max (ENNReal.ofReal X₀) (K / ENNReal.ofReal (1 - ρ'))
  have hCfin : C < ∞ := max_lt ENNReal.ofReal_lt_top (ENNReal.div_lt_top hKfin hpos)
  have hstrong : ∀ t, AEStronglyMeasurable (X t) μ := fun t => (hXm t).aestronglyMeasurable
  have hbound : ∀ t, eLpNorm' (X t) s μ ≤ C := by
    refine ennreal_rec_bound (r := ρ') hρ'0 hρ'1.le (K := K) ?_ ?_ ?_
    · have : X 0 = fun _ => X₀ := funext hX0
      rw [this, eLpNorm'_const_of_isProbabilityMeasure _ hs0, Real.enorm_of_nonneg hX₀]
      exact le_max_left _ _
    · calc K = ENNReal.ofReal (1 - ρ') * (K / ENNReal.ofReal (1 - ρ')) :=
            (ENNReal.mul_div_cancel hpos ENNReal.ofReal_ne_top).symm
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · intro t
      have hYM : AEStronglyMeasurable (fun ω => Y (t + 1) ω + M) μ :=
        ((hYm (t + 1)).add_const M).aestronglyMeasurable
      calc eLpNorm' (X (t + 1)) s μ
          ≤ eLpNorm' ((ρ' • X t) + (fun ω => Y (t + 1) ω + M)) s μ := by
            refine eLpNorm'_mono_ae hs0.le (Eventually.of_forall fun ω => ?_)
            have h1 := hrec t ω
            have h2 := hM _ (hX t ω)
            simp only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [abs_of_nonneg (hX _ ω), abs_of_nonneg (by
              have := hX t ω; have := hY (t + 1) ω; positivity)]
            linarith
        _ ≤ eLpNorm' (ρ' • X t) s μ + eLpNorm' (fun ω => Y (t + 1) ω + M) s μ :=
            eLpNorm'_add_le ((hstrong t).const_smul ρ') hYM hs1
        _ ≤ ENNReal.ofReal ρ' * eLpNorm' (X t) s μ +
              (eLpNorm' (Y (t + 1)) s μ + eLpNorm' (fun _ => M) s μ) := by
            gcongr
            · refine (eLpNorm'_const_smul_le hs0).trans ?_
              rw [Real.enorm_of_nonneg hρ'0]
            · exact eLpNorm'_add_le (hYm (t + 1)).aestronglyMeasurable
                aestronglyMeasurable_const hs1
        _ ≤ ENNReal.ofReal ρ' * eLpNorm' (X t) s μ + K := by
            rw [eLpNorm'_const_of_isProbabilityMeasure _ hs0, Real.enorm_of_nonneg hM0]
            exact add_le_add le_rfl
              (add_le_add (le_iSup (fun t => eLpNorm' (Y (t + 1)) s μ) t) le_rfl)
  refine lt_of_le_of_lt (iSup_le fun t => ?_) (ENNReal.rpow_lt_top_of_nonneg hs0.le hCfin.ne)
  rw [posMoment_eq_eLpNorm' (hX _) hs0]
  exact ENNReal.rpow_le_rpow (hbound (t + 1)) hs0.le

/-- **Theorem `thm:tailbound` (iii).** If `sup_t E[Y_t] < ∞`, the polynomial decay rate of
`{X_t}` is at least that of `{Y_t}`: `α' ≥ α`. (The paper also assumes `{Y_t}` heavy-tailed;
this is not needed.) -/
theorem tailbound_heavy [IsProbabilityMeasure μ]
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hφb : ∀ b, ∃ M, ∀ x ∈ Icc 0 b, φ x ≤ M) (hρ1 : ρ < 1)
    (hφρ : ∀ ρ' > ρ, ∀ᶠ x in atTop, φ x ≤ ρ' * x)
    (hX₀ : 0 ≤ X₀) (hX0 : ∀ ω, X 0 ω = X₀) (hX : ∀ t ω, 0 ≤ X t ω) (hY : ∀ t ω, 0 ≤ Y t ω)
    (hrec : ∀ t ω, X (t + 1) ω ≤ φ (X t ω) + Y (t + 1) ω)
    (hY1 : unifPosMoment μ (fun t => Y (t + 1)) 1 < ∞) :
    unifPolyDecayRate μ (fun t => Y (t + 1)) ≤ unifPolyDecayRate μ (fun t => X (t + 1)) := by
  have hmom : ∀ s : ℝ, 1 ≤ s → unifPosMoment μ (fun t => Y (t + 1)) s < ∞ →
      unifPosMoment μ (fun t => X (t + 1)) s < ∞ := fun s hs1 hfin => tailbound_unifPosMoment_lt_top (μ := μ) (s := s) hXm hYm hφ0 hφb hρ1
    hφρ hX₀ hX0 hX hY hrec hs1 hfin
  refine iSup_le fun s => iSup_le fun hs0 => iSup_le fun hfin => ?_
  rcases le_total 1 s with hs1 | hs1
  · exact le_iSup_of_le s (le_iSup_of_le hs0 (le_iSup_of_le (hmom s hs1 hfin) le_rfl))
  · calc ENNReal.ofReal s ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hs1
      _ ≤ _ := le_iSup_of_le (1 : ℝ) (le_iSup_of_le zero_le_one
          (le_iSup (fun _ : unifPosMoment μ (fun t => X (t + 1)) 1 < ∞ => ENNReal.ofReal 1)
            (hmom 1 le_rfl hY1)))

/-- Under `sup_t E[Y_t] < ∞` (and `Y ≥ 0`), the polynomial decay rate of `{Y_t}` is at least 1. -/
theorem one_le_unifPolyDecayRate {Z : ℕ → Ω → ℝ}
    (h1 : unifPosMoment μ Z 1 < ∞) : 1 ≤ unifPolyDecayRate μ Z := by
  rw [← ENNReal.ofReal_one]
  exact le_iSup_of_le (1 : ℝ) (le_iSup_of_le zero_le_one (le_iSup_of_le h1 le_rfl))

end WealthImpossibility
