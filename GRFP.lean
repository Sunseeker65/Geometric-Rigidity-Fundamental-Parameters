import Mathlib

namespace GRFP

/-- Common geometric scale cancels from two triangular spectral levels. -/
theorem triangular_ratio (w z s : ℝ) (hw : w > 0) (hz : z > 0)
    (hs : s > 0) : (s * w) / (s * z) = w / z := by
  field_simp [ne_of_gt hs, ne_of_gt hz] <;> ring

/-- A common mass lattice imposes a cross-multiplication relation. -/
theorem mass_lattice_relation (m₁ m₂ q : ℝ) (n₁ n₂ : ℕ)
    (h₁ : m₁ = (n₁ : ℝ) * q) (h₂ : m₂ = (n₂ : ℝ) * q) :
    m₁ * (n₂ : ℝ) = m₂ * (n₁ : ℝ) := by
  rw [h₁, h₂]
  ring

/-- Conditional low-level selection: this is not a physical admissibility proof. -/
theorem low_level_selection (w z : ℕ) (hw : 0 < w) (h : w < z)
    (hz : z ≤ 2) : w = 1 ∧ z = 2 := by omega

/-- The selected levels yield the conditional tree-level angle. -/
theorem low_level_angle : (1 : ℚ) - (1 * 2) / (2 * 3) = 2 / 3 := by norm_num


/-- The positive triangular spectral level lies strictly between consecutive squares. -/
theorem triangular_between_squares (j : ℕ) (hj : 0 < j) :
    j*j < j*(j+1) ∧ j*(j+1) < (j+1)*(j+1) := by
  constructor <;> nlinarith

/-- No positive triangular spectral level is an integer square. -/
theorem triangular_not_square (j n : ℕ) (hj : 0 < j) :
    j*(j+1) ≠ n*n := by
  intro he
  obtain ⟨hl, hu⟩ := triangular_between_squares j hj
  by_cases h : n ≤ j
  · have hm := Nat.mul_le_mul h h
    omega
  · have h' : j+1 ≤ n := by omega
    have hm := Nat.mul_le_mul h' h'
    omega

/-- Conditional Lame lower bound gives a finite-level inequality. -/
theorem spectral_level_bound (j r : ℝ) (hj : 0 ≤ j)
    (hr : r < 1) (ha : j - 1/2 ≤ r*(j+1)) :
    j ≤ (r+1/2)/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr)).2
  linarith

/-- A shift at least one satisfies the upper spectral estimate. -/
theorem spectral_upper_sufficient (j r : ℝ) (hj : 0 ≤ j)
    (hr : 1 ≤ r) : j ≤ r*(j+1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) hj]

/-- A shift below five eighths excludes every level at least three. -/
theorem low_shift_exclusion (j r : ℝ) (hj : 3 ≤ j)
    (hr : r < 5/8) : ¬ (j-1/2 ≤ r*(j+1)) := by
  intro ha
  have hp : 0 < (5/8-r)*(j+1) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The electron benchmark excludes low W levels under a common scale. -/
theorem electron_level_bound (j n : ℕ) (hn : 1 ≤ n)
    (h : 157279^2 * n*n ≤ j*(j+1)) : 157279 ≤ j := by
  by_contra! hj
  have h1 : 1 ≤ n*n := by nlinarith
  have h2 : j*(j+1) ≤ 157278*157279 :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Conditional lower bound on the squared conformal shift. -/
theorem electron_shift_bound (j r : ℝ) (hj : 157279 ≤ j)
    (ha : j-1/2 ≤ r*(j+1)) : (314557 : ℝ)/314560 ≤ r := by
  by_contra! hr
  have hp : 0 < ((314557 : ℝ)/314560-r)*(j+1) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- Rescaling lattice indices and the common scale leaves masses unchanged. -/
theorem lattice_scale_degeneracy (n q c : ℝ) (hc : c ≠ 0) :
    (c*n)*(q/c) = n*q := by
  field_simp [hc] <;> ring

/-- Tree-level coupling ratio follows from the two spectral mass equations. -/
theorem coupling_relation (g gp w z : ℝ) (hg : g ≠ 0) (hw : w ≠ 0)
    (h : (g*g+gp*gp)*w = g*g*z) :
    gp*gp/(g*g) = z/w-1 := by
  field_simp [hg, hw] <;> nlinarith

/-- Exact arithmetic for the initial numerical candidate. -/
theorem candidate_angle : (1 : ℚ) - (59*60)/(67*68) = 254/1139 := by
  norm_num

end GRFP

#print axioms GRFP.triangular_ratio
#print axioms GRFP.mass_lattice_relation
#print axioms GRFP.low_level_selection
#print axioms GRFP.low_level_angle

#print axioms GRFP.triangular_between_squares
#print axioms GRFP.triangular_not_square
#print axioms GRFP.spectral_level_bound
#print axioms GRFP.spectral_upper_sufficient
#print axioms GRFP.low_shift_exclusion
#print axioms GRFP.electron_level_bound
#print axioms GRFP.electron_shift_bound
#print axioms GRFP.lattice_scale_degeneracy
#print axioms GRFP.coupling_relation
#print axioms GRFP.candidate_angle
