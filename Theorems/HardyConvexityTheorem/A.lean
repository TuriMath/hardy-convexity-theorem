import Mathlib

/-!
# Hardy's convexity theorem: statement A (Noether)

Source (TuriMath/hardy-convexity-theorem#1, Wikipedia "Hardy's theorem", after Conway,
*Functions of One Complex Variable I*; Hardy 1915).
-/

namespace TuriMath.HardyConvexityTheorem.A

open Real MeasureTheory intervalIntegral

/-- The integral mean of the source, written out literally:
`I(r) = (1/2π) ∫₀^{2π} |f(r e^{iθ})| dθ`. -/
noncomputable def integralMean (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- **Hardy's convexity theorem.**

Mapping from the source quote to the Lean:
* "the open ball centered at zero and radius R in the complex plane" →
  `R : ℝ` with `0 < R` (a finite positive radius), the set `Metric.ball (0 : ℂ) R`.
* "f be a holomorphic function on [that ball]" → `f : ℂ → ℂ` with
  `DifferentiableOn ℂ f (Metric.ball 0 R)` (complex differentiable on an open set = holomorphic);
  values of `f` off the ball are irrelevant.
* "f is not a constant function" → `¬ ∃ c, ∀ z ∈ Metric.ball 0 R, f z = c`
  (not constant on the ball, its domain).
* "I(r) = (1/2π) ∫₀^{2π} |f(r e^{iθ})| dθ" → `integralMean f r`, the literal formula
  (`|·|` on `ℂ` is `‖·‖`, the integral is the interval integral over `[0, 2π]`).
* "for 0 < r < R" → `I` is only considered on `Set.Ioo 0 R`.
* "this function is strictly increasing" → `StrictMonoOn (integralMean f) (Set.Ioo 0 R)`.
* "and is a convex function of log r" → with `t = log r`, i.e. `r = exp t`, the map
  `t ↦ I(exp t)` is convex on the image of `(0, R)` under `log`, which is `Set.Iio (log R)`:
  `ConvexOn ℝ (Set.Iio (Real.log R)) (integralMean f ∘ Real.exp)`.
-/
def Statement : Prop :=
  ∀ (R : ℝ) (f : ℂ → ℂ), 0 < R →
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) →
    (¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) R, f z = c) →
    StrictMonoOn (integralMean f) (Set.Ioo 0 R) ∧
      ConvexOn ℝ (Set.Iio (Real.log R)) (integralMean f ∘ Real.exp)

/-! ## Sanity section

The hypotheses `0 < R`, holomorphy on the ball and non-constancy can all hold at once:
`R = 1`, `f = id`. -/

example : ∃ (R : ℝ) (f : ℂ → ℂ), 0 < R ∧
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) ∧
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) R, f z = c := by
  refine ⟨1, id, one_pos, differentiableOn_id, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0 (by simp)
  have h1 := hc (1 / 2) (by simp [Metric.mem_ball]; norm_num)
  simp only [id] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- The open interval `(0, R)` is carried onto `(-∞, log R)` by `log`, so the convexity
domain above is exactly "log r for 0 < r < R". -/
example (R : ℝ) (hR : 0 < R) : Real.log '' Set.Ioo 0 R = Set.Iio (Real.log R) := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Iio]
  constructor
  · rintro ⟨r, ⟨hr0, hrR⟩, rfl⟩
    exact Real.log_lt_log hr0 hrR
  · intro ht
    refine ⟨Real.exp t, ⟨Real.exp_pos t, ?_⟩, Real.log_exp t⟩
    calc Real.exp t < Real.exp (Real.log R) := Real.exp_lt_exp.mpr ht
      _ = R := Real.exp_log hR

/-- `integralMean` agrees with Mathlib's `Real.circleAverage` of `‖f‖` on the circle of
radius `r` about `0` (a consistency check on the literal formula). -/
example (f : ℂ → ℂ) (r : ℝ) :
    integralMean f r = Real.circleAverage (fun z => ‖f z‖) 0 r := by
  simp [integralMean, Real.circleAverage_def, circleMap, smul_eq_mul, one_div]

end TuriMath.HardyConvexityTheorem.A
