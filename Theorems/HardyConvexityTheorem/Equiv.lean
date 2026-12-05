import Theorems.HardyConvexityTheorem.A
import Theorems.HardyConvexityTheorem.B

/-!
# Hardy's convexity theorem: A ↔ B (Euler)

Matching, not proving: each direction takes the other statement as a hypothesis, converts the
hypotheses (holomorphy, non-constancy) of one into the other, applies it, and converts the
conclusions (`StrictMonoOn`/`ConvexOn` versus the elementary forms).
-/

namespace TuriMath.HardyConvexityTheorem

open Set

/-- Convexity on `Iio c` is the chord inequality for three points. -/
theorem convexOn_Iio_iff_chord (g : ℝ → ℝ) (c : ℝ) :
    ConvexOn ℝ (Iio c) g ↔
      ∀ x t y : ℝ, x < t → t < y → y < c →
        g t ≤ (y - t) / (y - x) * g x + (t - x) / (y - x) * g y := by
  constructor
  · intro h x t y hxt hty hyc
    have hxy : 0 < y - x := by linarith
    have hne : y - x ≠ 0 := hxy.ne'
    have := h.2 (show x ∈ Iio c from lt_trans (hxt.trans hty) hyc) (show y ∈ Iio c from hyc)
      (div_nonneg (by linarith) hxy.le) (div_nonneg (by linarith) hxy.le)
      (show (y - t) / (y - x) + (t - x) / (y - x) = 1 by field_simp; ring)
    have e : ((y - t) / (y - x)) • x + ((t - x) / (y - x)) • y = t := by
      simp only [smul_eq_mul]
      calc (y - t) / (y - x) * x + (t - x) / (y - x) * y
          = ((y - t) * x + (t - x) * y) / (y - x) := by ring
        _ = t := by rw [div_eq_iff hne]; ring
    rw [e] at this
    simpa only [smul_eq_mul] using this
  · intro h
    refine ⟨convex_Iio c, ?_⟩
    -- main case x < y
    have key : ∀ x y a b : ℝ, x < c → y < c → x < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a • x + b • y) ≤ a • g x + b • g y := by
      intro x y a b hx hy hxy ha hb hab
      simp only [smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simp
      rcases hb.eq_or_lt with rfl | hb'
      · have : a = 1 := by linarith
        subst this; simp
      have hb2 : b = 1 - a := by linarith
      subst hb2
      have ht1 : x < a * x + (1 - a) * y := by nlinarith
      have ht2 : a * x + (1 - a) * y < y := by nlinarith
      have := h x _ y ht1 ht2 hy
      have e1 : (y - (a * x + (1 - a) * y)) / (y - x) = a := by
        have : y - x ≠ 0 := by linarith
        field_simp; ring
      have e2 : (a * x + (1 - a) * y - x) / (y - x) = 1 - a := by
        have : y - x ≠ 0 := by linarith
        field_simp; ring
      rwa [e1, e2] at this
    intro x hx y hy a b ha hb hab
    simp only [mem_Iio] at hx hy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact key x y a b hx hy hxy ha hb hab
    · have : a • x + b • x = x := by
        rw [← add_smul, hab, one_smul]
      rw [this, ← add_smul, hab]; simp
    · have := key y x b a hy hx hxy hb ha (by linarith)
      rwa [add_comm (b • y), add_comm (b • g y)] at this

namespace Equiv

theorem diff_iff (R : ℝ) (f : ℂ → ℂ) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) ↔
      ∀ z : ℂ, ‖z‖ < R → DifferentiableAt ℂ f z := by
  constructor
  · intro h z hz
    exact (h z (by simpa using hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hz))
  · intro h z hz
    exact (h z (by simpa using hz)).differentiableWithinAt

theorem nonconst_iff (R : ℝ) (f : ℂ → ℂ) :
    (¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) R, f z = c) ↔
      ∃ z w : ℂ, ‖z‖ < R ∧ ‖w‖ < R ∧ f z ≠ f w := by
  constructor
  · intro h
    by_contra h'
    apply h
    by_cases hne : ∃ z : ℂ, ‖z‖ < R
    · obtain ⟨z0, hz0⟩ := hne
      refine ⟨f z0, fun z hz => ?_⟩
      by_contra hf
      exact h' ⟨z, z0, by simpa using hz, hz0, hf⟩
    · exact ⟨0, fun z hz => absurd ⟨z, by simpa using hz⟩ hne⟩
  · rintro ⟨z, w, hz, hw, hne⟩ ⟨c, hc⟩
    exact hne ((hc z (by simpa using hz)).trans (hc w (by simpa using hw)).symm)

theorem mean_eq (f : ℂ → ℂ) (r : ℝ) : A.integralMean f r = B.meanAbs f r := rfl

theorem strict_iff (R : ℝ) (f : ℂ → ℂ) :
    StrictMonoOn (A.integralMean f) (Ioo 0 R) ↔
      ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < R → B.meanAbs f r₁ < B.meanAbs f r₂ := by
  constructor
  · intro h r₁ r₂ h1 h12 h2
    exact h ⟨h1, h12.trans h2⟩ ⟨h1.trans h12, h2⟩ h12
  · intro h a ha b hb hab
    exact h a b ha.1 hab hb.2

theorem convex_iff (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) :
    ConvexOn ℝ (Iio (Real.log R)) (A.integralMean f ∘ Real.exp) ↔
      ∀ r₁ r r₂ : ℝ, 0 < r₁ → r₁ < r → r < r₂ → r₂ < R →
        B.meanAbs f r ≤
          (Real.log r₂ - Real.log r) / (Real.log r₂ - Real.log r₁) * B.meanAbs f r₁ +
          (Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁) * B.meanAbs f r₂ := by
  rw [convexOn_Iio_iff_chord]
  constructor
  · intro h r₁ r r₂ h1 h1r hr2 h2
    have := h (Real.log r₁) (Real.log r) (Real.log r₂) (Real.log_lt_log h1 h1r)
      (Real.log_lt_log (h1.trans h1r) hr2) (Real.log_lt_log (by linarith) (by linarith))
    simpa [Function.comp, Real.exp_log, h1, h1.trans h1r, (h1.trans h1r).trans hr2,
      mean_eq] using this
  · intro h x t y hxt hty hyc
    have hr : ∀ s : ℝ, s < Real.log R → Real.exp s < R := fun s hs => by
      calc Real.exp s < Real.exp (Real.log R) := Real.exp_lt_exp.mpr hs
        _ = R := Real.exp_log hR
    have := h (Real.exp x) (Real.exp t) (Real.exp y) (Real.exp_pos x)
      (Real.exp_lt_exp.mpr hxt) (Real.exp_lt_exp.mpr hty) (hr y hyc)
    simpa [Function.comp, mean_eq] using this

end Equiv

/-- **A ↔ B.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA R f hR hdiff hnc
    have := hA R f hR ((Equiv.diff_iff R f).2 hdiff) ((Equiv.nonconst_iff R f).2 hnc)
    exact ⟨(Equiv.strict_iff R f).1 this.1, (Equiv.convex_iff R hR f).1 this.2⟩
  · intro hB R f hR hdiff hnc
    have := hB R f hR ((Equiv.diff_iff R f).1 hdiff) ((Equiv.nonconst_iff R f).1 hnc)
    exact ⟨(Equiv.strict_iff R f).2 this.1, (Equiv.convex_iff R hR f).2 this.2⟩

end TuriMath.HardyConvexityTheorem
