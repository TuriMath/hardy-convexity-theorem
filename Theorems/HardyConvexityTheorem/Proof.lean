import Theorems.HardyConvexityTheorem.A
import Theorems.HardyConvexityTheorem.B
import Theorems.HardyConvexityTheorem.Equiv

namespace TuriMath.HardyConvexityTheorem.Proof

open Set Real MeasureTheory intervalIntegral

/-- A continuous function on `Iio c` that is below its mean over `t₀ + ρ cos φ` (all small `ρ`)
is convex. -/
theorem convexOn_of_submean (c : ℝ) (m : ℝ → ℝ) (hm : ContinuousOn m (Iio c))
    (h : ∀ t₀ ρ : ℝ, t₀ < c → 0 < ρ → t₀ + ρ < c →
      m t₀ ≤ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, m (t₀ + ρ * Real.cos φ)) :
    ConvexOn ℝ (Iio c) m := by
  rw [convexOn_Iio_iff_chord]
  intro a t b hat htb hbc
  have hab : a < b := hat.trans htb
  have hba : 0 < b - a := by linarith
  -- affine chord `p + q * s`
  set q : ℝ := (m b - m a) / (b - a) with hq
  set p : ℝ := m a - q * a with hp
  have hL : ∀ s, (b - s) / (b - a) * m a + (s - a) / (b - a) * m b = p + q * s := by
    intro s; rw [hp, hq]; field_simp; ring
  rw [hL]
  set D : ℝ → ℝ := fun s => m s - (p + q * s) with hD
  have hDc : ContinuousOn D (Icc a b) := by
    have : ContinuousOn m (Icc a b) := hm.mono (fun s hs => lt_of_le_of_lt hs.2 hbc)
    exact this.sub (by fun_prop)
  have hDa : D a = 0 := by simp only [hD, hp]; ring
  have hDb : D b = 0 := by simp only [hD, hp, hq]; field_simp; ring
  -- sub-mean property for D
  have hsub : ∀ t₀ ρ : ℝ, t₀ < c → 0 < ρ → t₀ + ρ < c →
      D t₀ ≤ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, D (t₀ + ρ * Real.cos φ) := by
    intro t₀ ρ h1 h2 h3
    have hcont : Continuous fun φ : ℝ => m (t₀ + ρ * Real.cos φ) := by
      refine hm.comp_continuous (by fun_prop) (fun φ => ?_)
      have := Real.cos_le_one φ
      simp only [mem_Iio]; nlinarith
    have hmint : IntervalIntegrable (fun φ => m (t₀ + ρ * Real.cos φ)) volume 0 (2 * π) :=
      hcont.intervalIntegrable _ _
    have hcos : ∫ φ in (0 : ℝ)..2 * π, (p + q * (t₀ + ρ * Real.cos φ))
        = 2 * π * (p + q * t₀) := by
      have : ∀ φ : ℝ, p + q * (t₀ + ρ * Real.cos φ) = (p + q * t₀) + (q * ρ) * Real.cos φ := by
        intro φ; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul]
      simp
      ring
    have := h t₀ ρ h1 h2 h3
    have hint : ∫ φ in (0 : ℝ)..2 * π, D (t₀ + ρ * Real.cos φ)
        = (∫ φ in (0 : ℝ)..2 * π, m (t₀ + ρ * Real.cos φ)) - 2 * π * (p + q * t₀) := by
      rw [← hcos, ← intervalIntegral.integral_sub hmint
        (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [hint]
    have hpi : 0 < 2 * π := by positivity
    have key : 1 / (2 * π) * ((∫ φ in (0 : ℝ)..2 * π, m (t₀ + ρ * Real.cos φ))
        - 2 * π * (p + q * t₀)) = 1 / (2 * π) * (∫ φ in (0 : ℝ)..2 * π, m (t₀ + ρ * Real.cos φ))
        - (p + q * t₀) := by field_simp
    rw [key]
    simp only [hD]
    linarith
  -- maximum principle argument
  suffices hle : ∀ s ∈ Icc a b, D s ≤ 0 by
    have := hle t ⟨hat.le, htb.le⟩
    simp only [hD] at this; linarith
  obtain ⟨t', ht'K, ht'max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hDc
  by_contra hcon
  push Not at hcon
  obtain ⟨s₁, hs₁, hs₁pos⟩ := hcon
  set M := D t' with hM
  have hMpos : 0 < M := lt_of_lt_of_le hs₁pos (ht'max hs₁)
  have hS : IsCompact {s ∈ Icc a b | D s = M} :=
    IsCompact.of_isClosed_subset isCompact_Icc
      (hDc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) (fun s hs => hs.1)
  obtain ⟨t₀, ⟨ht₀K, ht₀M⟩, ht₀max⟩ := hS.exists_isMaxOn ⟨t', ht'K, rfl⟩ continuousOn_id
  have hat0 : a < t₀ := by
    rcases ht₀K.1.eq_or_lt with h' | h'
    · exfalso; rw [← h'] at ht₀M; linarith
    · exact h'
  have ht0b : t₀ < b := by
    rcases ht₀K.2.eq_or_lt with h' | h'
    · exfalso; rw [h'] at ht₀M; linarith
    · exact h'
  set ρ := min (t₀ - a) (b - t₀) with hρ
  have hρpos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ1 : ρ ≤ t₀ - a := min_le_left _ _
  have hρ2 : ρ ≤ b - t₀ := min_le_right _ _
  have hmem : ∀ φ : ℝ, t₀ + ρ * Real.cos φ ∈ Icc a b := by
    intro φ
    have h1 := Real.cos_le_one φ
    have h2 := Real.neg_one_le_cos φ
    constructor <;> nlinarith
  have hDle : ∀ φ : ℝ, D (t₀ + ρ * Real.cos φ) ≤ M := fun φ => ht'max (hmem φ)
  have hcontD : Continuous fun φ : ℝ => D (t₀ + ρ * Real.cos φ) := by
    refine (hDc.comp_continuous (by fun_prop) hmem)
  have hs := hsub t₀ ρ (lt_trans ht0b hbc) hρpos (by linarith)
  have hpi : 0 < 2 * π := by positivity
  -- D (t₀ + ρ) < M by maximality of t₀
  have hlt : D (t₀ + ρ) < M := by
    rcases (hDle 0).lt_or_eq with h' | h'
    · simpa using h'
    · exfalso
      have hmemS : t₀ + ρ ∈ {s ∈ Icc a b | D s = M} := ⟨by simpa using hmem 0, by simpa using h'⟩
      have : t₀ + ρ ≤ t₀ := ht₀max hmemS
      linarith
  have hstrict : ∫ φ in (0 : ℝ)..2 * π, D (t₀ + ρ * Real.cos φ)
      < ∫ φ in (0 : ℝ)..2 * π, M := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
      hcontD.continuousOn continuousOn_const (fun φ _ => hDle φ)
    exact ⟨0, ⟨le_rfl, hpi.le⟩, by simpa using hlt⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hstrict
  rw [ht₀M] at hs
  have : (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, D (t₀ + ρ * Real.cos φ) < M := by
    rw [one_div, inv_mul_lt_iff₀ hpi]; linarith
  linarith


/-! ## Holomorphy in logarithmic coordinates -/

/-- `|f (exp w)|`. -/
noncomputable def G (f : ℂ → ℂ) (w : ℂ) : ℝ := ‖f (Complex.exp w)‖

theorem exp_mem_ball {R : ℝ} {w : ℂ} (hR : 0 < R) (hw : w.re < Real.log R) :
    Complex.exp w ∈ Metric.ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, Complex.norm_exp]
  calc Real.exp w.re < Real.exp (Real.log R) := Real.exp_lt_exp.mpr hw
    _ = R := Real.exp_log hR

theorem G_continuousOn {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ContinuousOn (G f) {w : ℂ | w.re < Real.log R} := by
  unfold G
  refine continuous_norm.comp_continuousOn ?_
  exact hf.continuousOn.comp Complex.continuous_exp.continuousOn (fun w hw => exp_mem_ball hR hw)

theorem G_pointwise_submean {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hwρ : w.re + ρ < Real.log R) :
    G f w ≤ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, G f (w + ρ * Complex.exp (φ * Complex.I)) := by
  set g : ℂ → ℂ := fun z => f (Complex.exp z) with hg
  have hgd : DifferentiableOn ℂ g (Metric.closedBall w ρ) := by
    intro z hz
    have hzre : z.re < Real.log R := by
      have := Complex.abs_re_le_norm (z - w)
      have h2 : ‖z - w‖ ≤ ρ := by simpa [dist_eq_norm] using hz
      have h3 : (z - w).re ≤ ρ := (le_abs_self _).trans (this.trans h2)
      simp at h3; linarith
    have : DifferentiableAt ℂ g z :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (exp_mem_ball hR hzre))).comp z
        Complex.differentiable_exp.differentiableAt
    exact this.differentiableWithinAt
  have hdc : DiffContOnCl ℂ g (Metric.ball w |ρ|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_pos hρ, closure_ball w hρ.ne']
    exact hgd
  have h1 := hdc.circleAverage
  have h2 := norm_circleAverage_le_circleAverage_norm (f := g) (c := w) (R := |ρ|)
  rw [abs_of_pos hρ] at h2
  rw [h1] at h2
  simpa [G, Real.circleAverage_def, circleMap, hg, smul_eq_mul, mul_comm] using h2


/-- The mean over the circle, in logarithmic coordinates. -/
noncomputable def mm (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ α in (0 : ℝ)..2 * π, G f ((t : ℂ) + (α : ℂ) * Complex.I)

theorem mm_eq (f : ℂ → ℂ) (t : ℝ) : mm f t = A.integralMean f (Real.exp t) := by
  unfold mm A.integralMean G
  congr 2
  ext α
  rw [Complex.exp_add, Complex.ofReal_exp]

theorem G_periodic (f : ℂ → ℂ) (x : ℝ) :
    Function.Periodic (fun β : ℝ => G f ((x : ℂ) + (β : ℂ) * Complex.I)) (2 * π) := by
  intro β
  simp only [G]
  have : ((x : ℂ) + ((β + 2 * π : ℝ) : ℂ) * Complex.I) = ((x : ℂ) + (β : ℂ) * Complex.I) +
      2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_periodic _]

theorem arg_eq (t₀ ρ α φ : ℝ) :
    ((t₀ : ℂ) + (α : ℂ) * Complex.I) + (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
      = ((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + ((α + ρ * Real.sin φ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]


theorem mm_submean {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (h3 : t₀ + ρ < Real.log R) :
    mm f t₀ ≤ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, mm f (t₀ + ρ * Real.cos φ) := by
  have hpi : 0 < 2 * π := by positivity
  have hGc := G_continuousOn hR hf
  set K : ℝ → ℝ → ℝ := fun α φ =>
    G f (((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + ((α + ρ * Real.sin φ : ℝ) : ℂ) * Complex.I) with hK
  have hKc : Continuous K.uncurry := by
    refine hGc.comp_continuous (by fun_prop) (fun p => ?_)
    have := Real.cos_le_one p.2
    simp only [mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    nlinarith
  have hA : ∀ α : ℝ, G f ((t₀ : ℂ) + (α : ℂ) * Complex.I)
      ≤ (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, K α φ := by
    intro α
    have := G_pointwise_submean hR hf hρ (w := (t₀ : ℂ) + (α : ℂ) * Complex.I) (by simpa using h3)
    simpa only [arg_eq] using this
  have hint1 : Continuous fun α : ℝ => G f ((t₀ : ℂ) + (α : ℂ) * Complex.I) := by
    refine hGc.comp_continuous (by fun_prop) (fun α => ?_)
    have := Real.cos_le_one 0
    simp only [mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith
  have hint2 : Continuous fun α : ℝ => (1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π, K α φ :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hKc 0 _)
  have hB := intervalIntegral.integral_mono_on hpi.le (hint1.intervalIntegrable (μ := volume) _ _)
    (hint2.intervalIntegrable (μ := volume) _ _) (fun α _ => hA α)
  rw [intervalIntegral.integral_const_mul] at hB
  have hswap : ∫ α in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, K α φ
      = ∫ φ in (0 : ℝ)..2 * π, ∫ α in (0 : ℝ)..2 * π, K α φ := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    exact (hKc.continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (by rw [uIoc_of_le hpi.le]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [hswap] at hB
  have hD : ∀ φ : ℝ, ∫ α in (0 : ℝ)..2 * π, K α φ
      = ∫ α in (0 : ℝ)..2 * π, G f (((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + (α : ℂ) * Complex.I) := by
    intro φ
    have hper := G_periodic f (t₀ + ρ * Real.cos φ)
    have e1 : ∫ α in (0 : ℝ)..2 * π, K α φ = ∫ α in (0 : ℝ)..2 * π,
        (fun β : ℝ => G f (((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + (β : ℂ) * Complex.I))
          (α + ρ * Real.sin φ) := rfl
    rw [e1, intervalIntegral.integral_comp_add_right
      (fun β : ℝ => G f (((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + (β : ℂ) * Complex.I))]
    have := hper.intervalIntegral_add_eq (ρ * Real.sin φ) 0
    rw [zero_add] at this
    rw [zero_add, add_comm (2 * π) (ρ * Real.sin φ)]
    exact this
  simp_rw [hD] at hB
  have hmm : ∀ φ : ℝ, mm f (t₀ + ρ * Real.cos φ) = (1 / (2 * π)) *
      ∫ α in (0 : ℝ)..2 * π, G f (((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + (α : ℂ) * Complex.I) :=
    fun φ => rfl
  simp_rw [hmm]
  rw [intervalIntegral.integral_const_mul]
  unfold mm
  calc _ ≤ (1 / (2 * π)) * ((1 / (2 * π)) * ∫ φ in (0 : ℝ)..2 * π,
          ∫ α in (0 : ℝ)..2 * π, G f (((t₀ + ρ * Real.cos φ : ℝ) : ℂ) + (α : ℂ) * Complex.I)) := by
        gcongr
    _ = _ := by ring


/-! ## Monotonicity of a convex function bounded above near `-∞` -/

theorem convex_chord_left {c : ℝ} {m : ℝ → ℝ} (hconv : ConvexOn ℝ (Iio c) m)
    {s t₁ t₂ : ℝ} (hs : s < t₁) (h12 : t₁ < t₂) (h2c : t₂ < c) :
    m t₁ - m t₂ ≤ (t₂ - t₁) / (t₂ - s) * (m s - m t₂) := by
  have := (convexOn_Iio_iff_chord m c).1 hconv s t₁ t₂ hs h12 h2c
  have hne : t₂ - s ≠ 0 := by intro h; linarith
  have e : (t₂ - t₁) / (t₂ - s) + (t₁ - s) / (t₂ - s) = 1 := by
    rw [← add_div, show t₂ - t₁ + (t₁ - s) = t₂ - s by ring]; exact div_self hne
  have e2 : (t₁ - s) / (t₂ - s) = 1 - (t₂ - t₁) / (t₂ - s) := by linarith
  rw [e2] at this
  nlinarith

theorem monotoneOn_of_convex_bdd {c : ℝ} {m : ℝ → ℝ} (hconv : ConvexOn ℝ (Iio c) m)
    (hbdd : ∀ t₂ < c, ∃ B, ∀ s ≤ t₂, m s ≤ B) : MonotoneOn m (Iio c) := by
  intro t₁ h1 t₂ h2 h12
  rcases h12.lt_or_eq with h12 | rfl
  swap; · exact le_rfl
  by_contra hlt
  push Not at hlt
  obtain ⟨B, hB⟩ := hbdd t₂ h2
  set δ := m t₁ - m t₂ with hδ
  have hδpos : 0 < δ := by linarith
  set d := t₂ - t₁ with hd
  have hdpos : 0 < d := by linarith
  set E := |B - m t₂| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  set N := d * E / δ + 1 with hN
  have hN0 : 0 < N := by positivity
  set s := t₁ - N with hs
  have hst : s < t₁ := by linarith
  have key := convex_chord_left hconv hst h12 h2
  have hms : m s - m t₂ ≤ E := by
    have := hB s (by linarith)
    have := le_abs_self (B - m t₂)
    linarith
  have hlam : 0 < (t₂ - t₁) / (t₂ - s) := by apply div_pos <;> linarith
  have hts : t₂ - s = d + N := by rw [hs, hd]; ring
  have h3 : (t₂ - t₁) / (t₂ - s) * (m s - m t₂) ≤ d / (d + N) * E := by
    rw [hts]; exact mul_le_mul_of_nonneg_left hms (by positivity)
  have h4 : d / (d + N) * E < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : d * E = (N - 1) * δ := by rw [hN]; field_simp; ring
    nlinarith
  linarith


/-! ## Mean value facts on circles -/

theorem mean_value_complex {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 r)) :
    Real.circleAverage F 0 r = F 0 := by
  apply DiffContOnCl.circleAverage
  apply DifferentiableOn.diffContOnCl
  rw [abs_of_pos hr, closure_ball 0 hr.ne']
  exact hF

theorem mean_value_re {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 r)) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re
      = (F 0).re := by
  have hCI : CircleIntegrable F 0 r :=
    ContinuousOn.circleIntegrable hr.le (hF.continuousOn.mono Metric.sphere_subset_closedBall)
  have := Complex.reCLM.circleAverage_comp_comm hCI
  rw [mean_value_complex hr hF] at this
  simpa [Real.circleAverage_def, circleMap, smul_eq_mul, one_div] using this

theorem f0_le_mean {R : ℝ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ‖f 0‖ ≤ A.integralMean f r := by
  have h1 := mean_value_complex hr (hf.mono (Metric.closedBall_subset_ball hrR))
  have h2 := norm_circleAverage_le_circleAverage_norm (f := f) (c := 0) (R := r)
  rw [h1] at h2
  refine h2.trans (le_of_eq ?_)
  simp [A.integralMean, Real.circleAverage_def, circleMap, smul_eq_mul, one_div]

theorem mean_le_of_bound {f : ℂ → ℂ} {r B : ℝ} (hB : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ B)
    (hr : 0 ≤ r) (hc : ContinuousOn f (Metric.sphere 0 r)) :
    A.integralMean f r ≤ B := by
  have hpi : 0 < 2 * π := by positivity
  unfold A.integralMean
  have hcont : Continuous fun θ : ℝ => ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    refine continuous_norm.comp (hc.comp_continuous (by fun_prop) (fun θ => ?_))
    simp [abs_of_nonneg hr]
  have : ∫ θ in (0 : ℝ)..2 * π, ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ ∫ θ in (0 : ℝ)..2 * π, B := by
    apply intervalIntegral.integral_mono_on hpi.le (hcont.intervalIntegrable _ _)
      intervalIntegrable_const
    intro θ _
    apply hB
    simp [abs_of_nonneg hr]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  rw [one_div, inv_mul_le_iff₀ hpi]
  linarith


/-! ## Properties of `mm` -/

theorem mm_continuousOn {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ContinuousOn (mm f) (Iio (Real.log R)) := by
  rw [continuousOn_iff_continuous_restrict]
  have hGc := G_continuousOn hR hf
  have hF : Continuous fun p : Iio (Real.log R) × ℝ =>
      G f ((p.1.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    refine hGc.comp_continuous (by fun_prop) (fun p => ?_)
    have h : (p.1.1 : ℝ) < Real.log R := p.1.2
    simp [h]
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (x : Iio (Real.log R)) (t : ℝ) => G f ((x.1 : ℂ) + (t : ℂ) * Complex.I)) hF 0 (2 * π)
  exact continuous_const.mul this

theorem mm_convexOn {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ConvexOn ℝ (Iio (Real.log R)) (mm f) :=
  convexOn_of_submean _ _ (mm_continuousOn hR hf)
    (fun t₀ ρ _ hρ h3 => mm_submean hR hf hρ h3)

theorem mm_bdd {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ∀ t₂ < Real.log R, ∃ B, ∀ s ≤ t₂, mm f s ≤ B := by
  intro t₂ ht₂
  have hlt : Real.exp t₂ < R := by
    calc Real.exp t₂ < Real.exp (Real.log R) := Real.exp_lt_exp.mpr ht₂
      _ = R := Real.exp_log hR
  have hsub : Metric.closedBall (0 : ℂ) (Real.exp t₂) ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hlt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp t₂)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  refine ⟨B, fun s hs => ?_⟩
  rw [mm_eq]
  refine mean_le_of_bound ?_ (Real.exp_pos s).le ?_
  · intro z hz
    apply hB
    rw [mem_closedBall_zero_iff, hz]; exact Real.exp_le_exp.mpr hs
  · exact hf.continuousOn.mono (fun z hz => hsub (by
      rw [mem_sphere_iff_norm, sub_zero] at hz
      rw [mem_closedBall_zero_iff, hz]; exact Real.exp_le_exp.mpr hs))

theorem mean_le_near_zero {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → A.integralMean f r ≤ ‖f 0‖ + ε := by
  have hc : ContinuousAt f 0 := hf.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hR)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min δ R, lt_min hδ hR, fun r hr hrδ => ?_⟩
  have hrR : r < R := lt_of_lt_of_le hrδ (min_le_right _ _)
  have hrδ' : r < δ := lt_of_lt_of_le hrδ (min_le_left _ _)
  refine mean_le_of_bound ?_ hr.le ?_
  · intro z hz
    have h1 := hδ' (x := z) (by rw [dist_zero_right, hz]; exact hrδ')
    rw [dist_eq_norm] at h1
    have h2 := norm_le_insert' (f z) (f 0)
    linarith
  · exact hf.continuousOn.mono (fun z hz => by
      rw [mem_sphere_iff_norm, sub_zero] at hz
      rw [mem_ball_zero_iff, hz]; exact hrR)


/-! ## The equality case -/

theorem exists_unit_mul (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
    · field_simp

theorem real_on_circle {R : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    {r : ℝ} (hr : 0 < r) (hrR : r < R) (hI : A.integralMean f r = ‖f 0‖)
    {c : ℂ} (hc : ‖c‖ = 1) (hcf : c * f 0 = (‖f 0‖ : ℂ)) (z : ℂ) (hz : ‖z‖ = r) :
    (c * f z).im = 0 := by
  have hpi : 0 < 2 * π := by positivity
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hrR
  have hfd : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r) := hf.mono hsub
  have hhd : DifferentiableOn ℂ (fun z => c * f z) (Metric.closedBall (0 : ℂ) r) :=
    (differentiableOn_const c).mul hfd
  have hre := mean_value_re hr hhd
  rw [hcf] at hre
  simp only [Complex.ofReal_re] at hre
  set P : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hP
  have hPc : Continuous P := by fun_prop
  have hPn : ∀ θ, ‖P θ‖ = r := fun θ => by
    simp [hP, abs_of_pos hr]
  have hcontf : Continuous fun θ => f (P θ) :=
    hf.continuousOn.comp_continuous hPc (fun θ => by
      rw [mem_ball_zero_iff, hPn]; exact hrR)
  set u : ℝ → ℝ := fun θ => ‖f (P θ)‖ - (c * f (P θ)).re with hu
  have huc : Continuous u := by
    simp only [hu]
    exact (continuous_norm.comp hcontf).sub
      (Complex.continuous_re.comp (continuous_const.mul hcontf))
  have hu0 : ∀ θ, 0 ≤ u θ := fun θ => by
    simp only [hu]
    have h1 : (c * f (P θ)).re ≤ ‖c * f (P θ)‖ := Complex.re_le_norm _
    rw [norm_mul, hc, one_mul] at h1
    linarith
  have hperu : Function.Periodic u (2 * π) := fun θ => by
    simp only [hu, hP]
    have : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add]
      have : Complex.exp (2 * π * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [this, mul_one]
    rw [this]
  have hint : ∫ θ in (0 : ℝ)..2 * π, u θ = 0 := by
    simp only [hu]
    have i1 : IntervalIntegrable (fun θ => ‖f (P θ)‖) volume 0 (2 * π) :=
      (continuous_norm.comp hcontf).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => (c * f (P θ)).re) volume 0 (2 * π) :=
      (Complex.continuous_re.comp (continuous_const.mul hcontf)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2]
    have h1 : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖f (P θ)‖ = ‖f 0‖ := hI
    have h2 : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, (c * f (P θ)).re = ‖f 0‖ := hre
    have h1' : ∫ θ in (0 : ℝ)..2 * π, ‖f (P θ)‖ = 2 * π * ‖f 0‖ := by
      field_simp at h1; linarith
    have h2' : ∫ θ in (0 : ℝ)..2 * π, (c * f (P θ)).re = 2 * π * ‖f 0‖ := by
      field_simp at h2; linarith
    rw [h1', h2']; ring
  -- `u` vanishes everywhere
  have huz : ∀ θ, u θ = 0 := by
    intro θ
    by_contra hne
    have hpos : 0 < u θ := lt_of_le_of_ne (hu0 θ) (Ne.symm hne)
    have hshift : ∫ x in (θ - π)..(θ - π) + 2 * π, u x = ∫ x in (0 : ℝ)..0 + 2 * π, u x :=
      hperu.intervalIntegral_add_eq _ _
    have hlt : ∫ x in (θ - π)..(θ - π) + 2 * π, (0 : ℝ) < ∫ x in (θ - π)..(θ - π) + 2 * π, u x := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith [Real.pi_pos]) continuousOn_const huc.continuousOn
        (fun x _ => hu0 x)
      exact ⟨θ, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpos⟩
    rw [hshift, zero_add, hint] at hlt
    simp at hlt
  -- conclude
  have hz' : z = P (Complex.arg z) := by
    simp only [hP, ← hz]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm ▸ rfl
  have := huz (Complex.arg z)
  simp only [hu] at this
  rw [← hz'] at this
  have hre' : (c * f z).re = ‖f z‖ := by linarith
  have h3 : |(c * f z).re| = ‖c * f z‖ := by
    rw [hre', abs_of_nonneg (norm_nonneg _), norm_mul, hc, one_mul]
  exact Complex.abs_re_eq_norm.1 h3


theorem false_of_flat {R : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) R, f z = c)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (H : ∀ r : ℝ, 0 < r → r ≤ r₁ → A.integralMean f r = ‖f 0‖) : False := by
  obtain ⟨c, hc, hcf⟩ := exists_unit_mul (f 0)
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hball : Metric.ball (0 : ℂ) R ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 (hr₁.trans hr₁R)
  have hfa : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R) := hf.analyticOnNhd Metric.isOpen_ball
  have hha : AnalyticOnNhd ℂ (fun z => c * f z) (Metric.ball (0 : ℂ) R) :=
    analyticOnNhd_const.mul hfa
  -- `c * f` is real on the small ball
  have him : ∀ z ∈ Metric.ball (0 : ℂ) r₁, (c * f z).im = 0 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    by_cases hz0 : z = 0
    · rw [hz0, hcf]; simp
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      exact real_on_circle hf hzpos (hz.trans hr₁R) (H _ hzpos hz.le) hc hcf z rfl
  have hsubU : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball 0 R := Metric.ball_subset_ball hr₁R.le
  have hhaU : AnalyticOnNhd ℂ (fun z => c * f z) (Metric.ball (0 : ℂ) r₁) := hha.mono hsubU
  have hconstU : ∃ w, ∀ z ∈ Metric.ball (0 : ℂ) r₁, c * f z = w := by
    rcases hhaU.is_constant_or_isOpen (convex_ball (0 : ℂ) r₁).isPreconnected with h | h
    · exact h
    · exfalso
      have hopen := h _ subset_rfl Metric.isOpen_ball
      have hmem : c * f 0 ∈ (fun z => c * f z) '' Metric.ball (0 : ℂ) r₁ :=
        ⟨0, Metric.mem_ball_self hr₁, rfl⟩
      obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.1 hopen _ hmem
      have : c * f 0 + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (c * f 0) ε := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      obtain ⟨z, hz, hzeq⟩ := hball' this
      have h1 := him z hz
      have h2 : (c * f z).im = (c * f 0 + ((ε / 2 : ℝ) : ℂ) * Complex.I).im := congrArg Complex.im hzeq
      rw [h1, Complex.add_im, him 0 (Metric.mem_ball_self hr₁)] at h2
      simp at h2
      linarith
  obtain ⟨w, hw⟩ := hconstU
  have hfeq : ∀ z ∈ Metric.ball (0 : ℂ) r₁, f z = f 0 := by
    intro z hz
    have h1 := hw z hz
    have h2 := hw 0 (Metric.mem_ball_self hr₁)
    exact mul_left_cancel₀ hc0 (h1.trans h2.symm)
  have hev : f =ᶠ[nhds (0 : ℂ)] fun _ => f 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁) hfeq
  have := hfa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self (hr₁.trans hr₁R)) hev
  exact hnc ⟨f 0, this⟩


theorem mm_log {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) : mm f (Real.log r) = A.integralMean f r := by
  rw [mm_eq, Real.exp_log hr]

theorem strictMonoOn_main {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) R, f z = c) :
    StrictMonoOn (A.integralMean f) (Ioo 0 R) := by
  have hconv := mm_convexOn hR hf
  have hmono := monotoneOn_of_convex_bdd hconv (mm_bdd hR hf)
  intro r₁ h₁ r₂ h₂ h12
  have hlog12 : Real.log r₁ < Real.log r₂ := Real.log_lt_log h₁.1 h12
  have hlt2 : Real.log r₂ < Real.log R := Real.log_lt_log h₂.1 h₂.2
  have hlt1 : Real.log r₁ < Real.log R := hlog12.trans hlt2
  have hweak : A.integralMean f r₁ ≤ A.integralMean f r₂ := by
    rw [← mm_log h₁.1, ← mm_log h₂.1]
    exact hmono hlt1 hlt2 hlog12.le
  refine lt_of_le_of_ne hweak (fun heq => ?_)
  -- equality: flat below `r₁`
  have hflat : ∀ r : ℝ, 0 < r → r ≤ r₁ → A.integralMean f r = A.integralMean f r₁ := by
    intro r hr hr1
    rcases hr1.lt_or_eq with hr1 | rfl
    swap; · rfl
    have hs : Real.log r < Real.log r₁ := Real.log_lt_log hr hr1
    have hch := convex_chord_left hconv hs hlog12 hlt2
    rw [mm_log h₁.1, mm_log h₂.1, heq, sub_self] at hch
    have hlam : 0 < (Real.log r₂ - Real.log r₁) / (Real.log r₂ - Real.log r) := by
      apply div_pos <;> linarith
    have hge : mm f (Real.log r₂ ) ≤ mm f (Real.log r) := by
      rw [mm_log h₂.1] at *
      have := (mul_nonneg_iff_of_pos_left hlam).1 hch
      linarith
    have hle : mm f (Real.log r) ≤ mm f (Real.log r₁) :=
      hmono (hs.trans hlt1) hlt1 hs.le
    rw [mm_log hr] at hle
    rw [mm_log hr, mm_log h₂.1] at hge
    rw [mm_log h₁.1] at hle
    linarith
  have hc0 : A.integralMean f r₁ = ‖f 0‖ := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := mean_le_near_zero hR hf hε
      have hr : 0 < min r₁ (δ / 2) := lt_min h₁.1 (by positivity)
      have := hδ' _ hr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [hflat _ hr (min_le_left _ _)] at this
      exact this
    · exact f0_le_mean h₁.1 h₁.2 hf
  exact false_of_flat hf hnc h₁.1 h₁.2
    (fun r hr hr1 => (hflat r hr hr1).trans hc0)

theorem main_aux : A.Statement := by
  intro R f hR hf hnc
  refine ⟨strictMonoOn_main hR hf hnc, ?_⟩
  have : A.integralMean f ∘ Real.exp = mm f := funext fun t => (mm_eq f t).symm
  rw [this]
  exact mm_convexOn hR hf

end TuriMath.HardyConvexityTheorem.Proof

namespace TuriMath.HardyConvexityTheorem

/-- **Hardy's convexity theorem.** -/
theorem main : A.Statement := Proof.main_aux

end TuriMath.HardyConvexityTheorem
