import Mathlib

/-!
# Hardy's convexity theorem: statement B (Gauss, blind)

Source (issue TuriMath/hardy-convexity-theorem#1, Conway via Wikipedia "Hardy's theorem"):
> Let f be a holomorphic function on the open ball centered at zero and radius R in the complex
> plane, and assume that f is not a constant function. If one defines
> I(r) = (1/2π) ∫₀^{2π} |f(r e^{iθ})| dθ  for 0 < r < R,
> then this function is strictly increasing and is a convex function of log r.

Mapping, one line per part of the quote:
* "radius R"                                   ↦ `R : ℝ` with `0 < R`.
* "holomorphic on the open ball ... radius R"   ↦ `∀ z : ℂ, ‖z‖ < R → DifferentiableAt ℂ f z`.
* "f is not a constant function"               ↦ `∃ z w, ‖z‖ < R ∧ ‖w‖ < R ∧ f z ≠ f w`
                                                   (two points of the disc with different values).
* "I(r) = (1/2π) ∫₀^{2π} |f(r e^{iθ})| dθ"      ↦ `meanAbs f r := (1/(2π)) * ∫ θ in 0..2π, ‖f (r * exp (θ * I))‖`.
* "for 0 < r < R"                              ↦ every conclusion only uses radii in `(0, R)`.
* "strictly increasing"                        ↦ `0 < r₁ → r₁ < r₂ → r₂ < R → meanAbs f r₁ < meanAbs f r₂`.
* "convex function of log r"                   ↦ the chord inequality in the variable `log r`:
    for `0 < r₁ < r < r₂ < R`,
    `meanAbs f r ≤ (log r₂ - log r)/(log r₂ - log r₁) * meanAbs f r₁
                   + (log r - log r₁)/(log r₂ - log r₁) * meanAbs f r₂`.
  (A function g on an interval is convex iff g(t) lies below the chord for all t₁ < t < t₂; here
  t = log r, and log is a strictly increasing bijection (0, R) → (-∞, log R).)

The phrasing is deliberately elementary: an explicit interval integral rather than
`Real.circleAverage`, pointwise differentiability rather than `DifferentiableOn`, and the
three-point chord inequality rather than `ConvexOn`.
-/

namespace TuriMath.HardyConvexityTheorem.B

open Complex Real

/-- The normalized integral mean `I(r) = (1/2π) ∫₀^{2π} |f(r e^{iθ})| dθ`. -/
noncomputable def meanAbs (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- Hardy's convexity theorem. -/
def Statement : Prop :=
  ∀ (R : ℝ) (f : ℂ → ℂ),
    0 < R →
    (∀ z : ℂ, ‖z‖ < R → DifferentiableAt ℂ f z) →
    (∃ z w : ℂ, ‖z‖ < R ∧ ‖w‖ < R ∧ f z ≠ f w) →
    -- strictly increasing on (0, R)
    (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < R → meanAbs f r₁ < meanAbs f r₂) ∧
    -- convex as a function of log r on (0, R): below every chord in the log r variable
    (∀ r₁ r r₂ : ℝ, 0 < r₁ → r₁ < r → r < r₂ → r₂ < R →
      meanAbs f r ≤
        (Real.log r₂ - Real.log r) / (Real.log r₂ - Real.log r₁) * meanAbs f r₁ +
        (Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁) * meanAbs f r₂)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- `f = id`, `R = 1`: positive radius, entire, and non-constant on the disc. -/
example : (0 : ℝ) < 1 ∧
    (∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ (fun z : ℂ => z) z) ∧
    (∃ z w : ℂ, ‖z‖ < 1 ∧ ‖w‖ < 1 ∧ (fun z : ℂ => z) z ≠ (fun z : ℂ => z) w) := by
  refine ⟨one_pos, fun z _ => differentiableAt_id, 0, 1 / 2, by simp, ?_, ?_⟩
  · simp; norm_num
  · norm_num

/-- The radii used in the chord inequality can be chosen: `0 < 1/4 < 1/2 < 3/4 < 1`. -/
example : ∃ r₁ r r₂ : ℝ, 0 < r₁ ∧ r₁ < r ∧ r < r₂ ∧ r₂ < 1 :=
  ⟨1 / 4, 1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The chord weights are well-defined: `log r₂ - log r₁ > 0` whenever `0 < r₁ < r₂`. -/
example (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h : r₁ < r₂) : 0 < Real.log r₂ - Real.log r₁ :=
  sub_pos.mpr (Real.log_lt_log h₁ h)

/-! ## Concrete checks of the definition -/

/-- Constant function `c`: `I(r) = |c|` for every r (so constants are rightly excluded:
they are not strictly increasing). For c = 3, I(r) = 3. -/
example (r : ℝ) : meanAbs (fun _ => (3 : ℂ)) r = 3 := by
  unfold meanAbs
  simp
  field_simp

/-- `f(z) = z`: `|r e^{iθ}| = r`, so `I(r) = r` for `r > 0` (e.g. I(1/2) = 1/2, strictly increasing,
and r = e^{log r} is convex in log r, as the theorem predicts). -/
example (r : ℝ) (hr : 0 < r) : meanAbs (fun z => z) r = r := by
  unfold meanAbs
  have : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    intro θ
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  simp only [this]
  simp
  field_simp

end TuriMath.HardyConvexityTheorem.B
