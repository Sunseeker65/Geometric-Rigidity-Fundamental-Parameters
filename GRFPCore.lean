import GRFPFoundaimport GRFPFoundation

noncomputable section

/- GRFP-specific parameter rigidity and dynamics. -/
namespace GRFP

/-- Common geometric scale cancels from two triangular spectral levels. -/
theorem triangular_ratio (w z s : ℝ) (hw : w > 0) (hz : z > 0)
    (hs : s > 0) : (s * w) / (s * z) = w / z := by
  field_simp [ne_of_gt hs, ne_of_gt hz]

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
theorem spectral_level_bound (j r : ℝ) (_hj : 0 ≤ j)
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
  field_simp [hc]

/-- Tree-level coupling ratio follows from the two spectral mass equations. -/
theorem coupling_relation (g gp w z : ℝ) (hg : g ≠ 0) (hw : w ≠ 0)
    (h : (g*g+gp*gp)*w = g*g*z) :
    gp*gp/(g*g) = z/w-1 := by
  field_simp [hg, hw]; nlinarith

/-- Exact arithmetic for the initial numerical candidate. -/
theorem candidate_angle : (1 : ℚ) - (59*60)/(67*68) = 254/1139 := by
  norm_num


/-- Necessary and sufficient algebraic form of the lower spectral estimate. -/
theorem lower_estimate_iff (j r : ℝ) :
    j - 1/2 ≤ r*(j+1) ↔ (1-r)*j ≤ r+1/2 := by
  constructor <;> intro h <;> linarith

/-- Lower spectral envelope increases strictly with the level. -/
theorem lower_envelope_strict (i j : ℝ) (hi : 0 ≤ i) (hij : i < j) :
    (i-1/2)/(i+1) < (j-1/2)/(j+1) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < i+1) (by linarith : 0 < j+1)).2
  nlinarith

/-- Upper spectral envelope increases strictly with the level. -/
theorem upper_envelope_strict (i j : ℝ) (hi : 0 ≤ i) (hij : i < j) :
    i/(i+1) < j/(j+1) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < i+1) (by linarith : 0 < j+1)).2
  nlinarith

/-- All positive levels require a positive shift under the lower estimate. -/
theorem positive_shift (j r : ℝ) (hj : 1 ≤ j)
    (ha : j-1/2 ≤ r*(j+1)) : 0 < r := by
  by_contra! h
  have hh := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ j+1 by linarith)
  linarith

/-- A uniform deficit from one imposes an explicit level cap. -/
theorem uniform_deficit_cap (j r e : ℝ) (hj : 0 ≤ j) (_he : 0 < e)
    (hr : r ≤ 1-e) (ha : j-1/2 ≤ r*(j+1)) : e*(j+1) ≤ 3/2 := by
  have hh := mul_nonneg (show 0 ≤ 1-e-r by linarith) (show 0 ≤ j+1 by linarith)
  nlinarith

/-- A fixed deficit can contradict a required large level. -/
theorem deficit_incompatible (j r e L : ℝ) (hj : 0 ≤ j) (he : 0 < e)
    (hL : L ≤ j) (hr : r ≤ 1-e) (ha : j-1/2 ≤ r*(j+1))
    (hc : 3/2 < e*(L+1)) : False := by
  have hh := uniform_deficit_cap j r e hj he hr ha
  have hm := mul_nonneg (le_of_lt he) (sub_nonneg.mpr hL)
  nlinarith

/-- The exact low-level interval selects the pair if both levels are admissible. -/
theorem joint_low_selection (w z : ℕ) (r : ℝ) (hw : 0 < w) (hwz : w < z)
    (hr : r < 5/8) (hz : (z : ℝ)-1/2 ≤ r*((z : ℝ)+1)) : w=1 ∧ z=2 := by
  have hcap : z ≤ 2 := by
    by_contra! h
    have h3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 3 ≤ z by omega)
    exact low_shift_exclusion (z : ℝ) r h3 hr hz
  exact low_level_selection w z hw hwz hcap

/-- A common upper spectral envelope cannot select a unique pair at shift >= 1. -/
theorem upper_envelope_two_pairs (r : ℝ) (hr : 1 ≤ r) :
    (1 : ℝ) ≤ r*2 ∧ (2 : ℝ) ≤ r*3 ∧ (3 : ℝ) ≤ r*4 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Two distinct conditional angles at the same sufficiently large shift. -/
theorem distinct_angles : (1 : ℚ)-2/6 ≠ 1-6/12 := by norm_num

/-- A common scale cannot distinguish an overall positive rescaling of indices. -/
theorem two_mass_scale_degeneracy (a b h c : ℝ) (hc : c ≠ 0) :
    (c*a)*(h/c)=a*h ∧ (c*b)*(h/c)=b*h := by
  exact ⟨lattice_scale_degeneracy a h c hc, lattice_scale_degeneracy b h c hc⟩

/-- A positive triangular mass ratio cannot equal an integer under common scale. -/
theorem integer_boson_ratio_excluded (j n : ℕ) (hj : 0 < j)
    (h : j*(j+1)=n*n) : False := triangular_not_square j n hj h

/-- A boson level bounded by 200 contradicts the electron benchmark. -/
theorem small_search_excluded (j n : ℕ) (hn : 1 ≤ n) (hj : j ≤ 200)
    (h : 157279^2*n*n ≤ j*(j+1)) : False := by
  have hh := electron_level_bound j n hn h
  omega

/-- Local logarithmic mass variation is at least one third for shift >= 1/2. -/
theorem mass_variation_floor (r : ℝ) (hr : 1/2 ≤ r) :
    (1 : ℝ)/3 ≤ r/(1+r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+r)).2
  linarith

/-- The electron constraint strengthens the logarithmic variation floor. -/
theorem electron_variation_floor (r : ℝ) (hr : (314557 : ℝ)/314560 ≤ r) :
    (314557 : ℝ)/629117 ≤ r/(1+r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+r)).2
  linarith

/-- Positive mass variation is stronger away from the maximum scale factor. -/
theorem variation_away_from_max (x r : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : 0 < r) : r/(1+r) ≤ r/(x+r) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1+r) (by linarith : 0 < x+r)).2
  nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hx1)]

/-- Constant conformal scalar profile: two distinct squared scale values force both coefficients to vanish. -/
theorem constant_profile_coefficients (a b c d : ℝ) (hab : a ≠ b)
    (ha : c*a+d=0) (hb : c*b+d=0) : c=0 ∧ d=0 := by
  have hh : c*(a-b)=0 := by nlinarith
  have hc : c=0 := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hab)
  exact ⟨hc, by simpa [hc] using ha⟩

/-- A nonzero constant conformal amplitude forces a vanishing quartic coefficient. -/
theorem constant_profile_quartic (l f : ℝ) (hf : f ≠ 0) (h : l*f^3=0) : l=0 := by
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hf)

/-- Robustness across distinct curvature scales forces conformal coupling and zero mass coefficient. -/
theorem robust_scalar_coupling (x y mu xi : ℝ) (hxy : x ≠ y)
    (hx : mu=12*x*(xi-1/6)) (hy : mu=12*y*(xi-1/6)) : xi=1/6 ∧ mu=0 := by
  have hh : (xi-1/6)*(x-y)=0 := by nlinarith
  have hz := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hxy)
  have hxi : xi=1/6 := by linarith
  exact ⟨hxi, by rw [hxi] at hx; linarith⟩

/-- A nonzero portal coefficient cannot disappear from a constant profile without compensation. -/
theorem portal_obstruction (k f : ℝ) (hf : f ≠ 0) (h : k*f^2=0) : k=0 := by
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hf)

/-- Radial Higgs spectral equation implies a conditional quartic/gauge ratio. -/
theorem higgs_coupling_ratio (l g w J : ℝ) (hg : g ≠ 0) (hw : w ≠ 0)
    (h : 8*w*l=g^2*(J-2)) : l/g^2=(J-2)/(8*w) := by
  field_simp [hg, hw]; nlinarith

/-- A positive radial mass excludes the lowest triangular levels. -/
theorem radial_level_minimum (j : ℕ) (h : 2 < j*(j+1)) : 2 ≤ j := by
  by_contra! hj
  have hh : j=0 ∨ j=1 := by omega
  rcases hh with hh | hh <;> subst j <;> norm_num at h

/-- Conditional electroweak/Planck hierarchy identity. -/
theorem hierarchy_relation (v P J : ℝ) (hP : P ≠ 0) (hJ : J ≠ 2)
    (h : v^2*(J-2)=24*P^2) : v^2/P^2=24/(J-2) := by
  field_simp [hP, sub_ne_zero.mpr hJ]; nlinarith

/-- Vacuum offset can absorb any change of the gravitational energy term. -/
theorem vacuum_offset_freedom (E G : ℝ) : ∃ V : ℝ, E-V=G := by
  exact ⟨E-G, by ring⟩

/-- One-loop running numerator is positive for a nonzero gauge coupling. -/
theorem running_positive (g gp : ℝ) (hg : g ≠ 0) :
    0 < 41*gp^2+19*g^2 := by
  have hh : 0 < g^2 := sq_pos_of_ne_zero hg
  nlinarith [sq_nonneg gp]

/-- Positive running is incompatible with a zero derivative. -/
theorem running_constant_obstruction (g gp : ℝ) (hg : g ≠ 0)
    (h : 41*gp^2+19*g^2=0) : False := by
  have hh := running_positive g gp hg
  linarith

/-- A positive visible recurrence term cannot vanish. -/
theorem visible_recurrence_obstruction (A s : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) :
    0 < 2*A^2*s^2 := by
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA)) (sq_pos_of_ne_zero hs)

/-- Zero sum of two nonnegative recurrence contributions forces both to vanish. -/
theorem recurrence_two_terms (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b=0) : a=0 ∧ b=0 := by constructor <;> linarith

/-- Opposite visible amplitudes cancel without selecting a mass. -/
theorem invisible_mass_amplitude (A : ℝ) : A+(-A)=0 := by ring

/-- A mixed massive mode with positive weight forces a positive pole contribution. -/
theorem mixed_mode_pole (w m s x : ℝ) (hw : 0 < w) (hm : 0 < m)
    (hs : s < 1) (hx : -s ≤ x) : 0 < w*m*(1+x) := by
  exact mul_pos (mul_pos hw hm) (by linarith)

/-- Positive pole contribution cannot be cancelled by a nonnegative remainder. -/
theorem pole_no_cancellation (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a+b := by linarith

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

#print axioms GRFP.lower_estimate_iff
#print axioms GRFP.lower_envelope_strict
#print axioms GRFP.upper_envelope_strict
#print axioms GRFP.positive_shift
#print axioms GRFP.uniform_deficit_cap
#print axioms GRFP.deficit_incompatible
#print axioms GRFP.joint_low_selection
#print axioms GRFP.upper_envelope_two_pairs
#print axioms GRFP.distinct_angles
#print axioms GRFP.two_mass_scale_degeneracy
#print axioms GRFP.integer_boson_ratio_excluded
#print axioms GRFP.small_search_excluded
#print axioms GRFP.mass_variation_floor
#print axioms GRFP.electron_variation_floor
#print axioms GRFP.variation_away_from_max
#print axioms GRFP.constant_profile_coefficients
#print axioms GRFP.constant_profile_quartic
#print axioms GRFP.robust_scalar_coupling
#print axioms GRFP.portal_obstruction
#print axioms GRFP.higgs_coupling_ratio
#print axioms GRFP.radial_level_minimum
#print axioms GRFP.hierarchy_relation
#print axioms GRFP.vacuum_offset_freedom
#print axioms GRFP.running_positive
#print axioms GRFP.running_constant_obstruction
#print axioms GRFP.visible_recurrence_obstruction
#print axioms GRFP.recurrence_two_terms
#print axioms GRFP.invisible_mass_amplitude
#print axioms GRFP.mixed_mode_pole
#print axioms GRFP.pole_no_cancellation

namespace GRFP.Dynamics

-- Exact Bloch work identity, rebuilt locally.
theorem bloch_work (k : ℝ) (M M1 x y z : ℝ → ℝ) (t : ℝ)
    (hM : HasDerivAt M (M1 t) t)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hz : HasDerivAt z (2*M t*y t) t) :
    HasDerivAt (fun u => k*z u + M u*x u) (M1 t*x t) t := by
  have h := (hz.const_mul k).add (hM.fun_mul hx)
  refine h.congr_deriv ?_
  ring

theorem bloch_purity (k M x y z : ℝ) :
    2*x*(-2*k*y)+2*y*(2*k*x-2*M*z)+2*z*(2*M*y)=0 := by ring

theorem bloch_mirror_x (k y : ℝ) : -(-2*k*y)=2*k*y := by ring

theorem bloch_mirror_y (k M x z : ℝ) :
    2*k*(-x)-2*(-M)*z= -(2*k*x-2*M*z) := by ring

theorem bloch_mirror_z (M y : ℝ) : 2*(-M)*y= -(2*M*y) := by ring

theorem mode_energy_square (k M x z : ℝ) :
    (k^2+M^2)*(x^2+z^2)-(k*z+M*x)^2=(k*x-M*z)^2 := by ring

theorem mode_energy_nonnegative (k M x z E : ℝ) (hE : 0 ≤ E)
    (he : E^2=k^2+M^2) (hp : x^2+z^2≤1) : 0≤E+k*z+M*x := by
  have h := mode_energy_square k M x z
  have h1 := mul_nonneg (show 0≤k^2+M^2 by positivity) (show 0≤1-(x^2+z^2) by linarith)
  have h2 : (k*z+M*x)^2≤E^2 := by nlinarith [sq_nonneg (k*x-M*z)]
  by_contra! hn
  have hh : 0 < (- (k*z+M*x)-E)*(- (k*z+M*x)+E) := mul_pos (by linarith) (by linarith)
  nlinarith

-- A positive invariant quadratic form rules out a real expanding eigenmode.
theorem invariant_covariance (q l : ℝ) (hq : 0<q) (h : l^2*q=q) : l^2=1 := by
  have he : (l^2-1)*q=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt hq))

theorem hyperbolic_exclusion (q l : ℝ) (hq : 0<q) (hl : 1<l) : l^2*q≠q := by
  intro h
  have he := invariant_covariance q l hq h
  nlinarith [sq_nonneg (l-1)]

theorem hyperbolic_negative_exclusion (q l : ℝ) (hq : 0<q) (hl : l < -1) : l^2*q≠q := by
  intro h
  have he := invariant_covariance q l hq h
  nlinarith [sq_nonneg (l+1)]

theorem wronskian (u v du dv q : ℝ) : du*dv+u*(-q*v)-(-q*u)*v-du*dv=0 := by ring

theorem monodromy_characteristic (a b c d l : ℝ) (h : a*d-b*c=1) :
    (a-l)*(d-l)-b*c=l^2-(a+d)*l+1 := by nlinarith

theorem trace_discriminant (tr : ℝ) (h : 2<tr) : 0<tr^2-4 := by nlinarith [sq_nonneg (tr-2)]

theorem trace_discriminant_negative (tr : ℝ) (h : tr < -2) : 0<tr^2-4 := by nlinarith [sq_nonneg (tr+2)]

theorem vector_lame_reduction (h A m j : ℝ) (hh : h≠0) (hA : A≠0)
    (hm : m^2=h^2*j*(j+1)) : m^2*A^2/(2*(h*A)^2)=j*(j+1)/2 := by
  apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hh hA)))).2
  rw [hm]
  ring

theorem radial_lame_reduction (h m j : ℝ) (hh : h≠0)
    (hm : m^2+2*h^2=h^2*j*(j+1)) : m^2/h^2=j*(j+1)-2 := by
  apply (div_eq_iff (pow_ne_zero 2 hh)).2
  nlinarith

end GRFP.Dynamics

#print axioms GRFP.Dynamics.bloch_work
#print axioms GRFP.Dynamics.bloch_purity
#print axioms GRFP.Dynamics.bloch_mirror_x
#print axioms GRFP.Dynamics.bloch_mirror_y
#print axioms GRFP.Dynamics.bloch_mirror_z
#print axioms GRFP.Dynamics.mode_energy_square
#print axioms GRFP.Dynamics.mode_energy_nonnegative
#print axioms GRFP.Dynamics.invariant_covariance
#print axioms GRFP.Dynamics.hyperbolic_exclusion
#print axioms GRFP.Dynamics.hyperbolic_negative_exclusion
#print axioms GRFP.Dynamics.wronskian
#print axioms GRFP.Dynamics.monodromy_characteristic
#print axioms GRFP.Dynamics.trace_discriminant
#print axioms GRFP.Dynamics.trace_discriminant_negative
#print axioms GRFP.Dynamics.vector_lame_reduction
#print axioms GRFP.Dynamics.radial_lame_reduction

tion

noncomputable section

/- GRFP-specific parameter rigidity and dynamics. -/
namespace GRFP

/-- Common geometric scale cancels from two triangular spectral levels. -/
theorem triangular_ratio (w z s : ℝ) (hw : w > 0) (hz : z > 0)
    (hs : s > 0) : (s * w) / (s * z) = w / z := by
  field_simp [ne_of_gt hs, ne_of_gt hz]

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
theorem spectral_level_bound (j r : ℝ) (_hj : 0 ≤ j)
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
  field_simp [hc]

/-- Tree-level coupling ratio follows from the two spectral mass equations. -/
theorem coupling_relation (g gp w z : ℝ) (hg : g ≠ 0) (hw : w ≠ 0)
    (h : (g*g+gp*gp)*w = g*g*z) :
    gp*gp/(g*g) = z/w-1 := by
  field_simp [hg, hw]; nlinarith

/-- Exact arithmetic for the initial numerical candidate. -/
theorem candidate_angle : (1 : ℚ) - (59*60)/(67*68) = 254/1139 := by
  norm_num


/-- Necessary and sufficient algebraic form of the lower spectral estimate. -/
theorem lower_estimate_iff (j r : ℝ) :
    j - 1/2 ≤ r*(j+1) ↔ (1-r)*j ≤ r+1/2 := by
  constructor <;> intro h <;> linarith

/-- Lower spectral envelope increases strictly with the level. -/
theorem lower_envelope_strict (i j : ℝ) (hi : 0 ≤ i) (hij : i < j) :
    (i-1/2)/(i+1) < (j-1/2)/(j+1) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < i+1) (by linarith : 0 < j+1)).2
  nlinarith

/-- Upper spectral envelope increases strictly with the level. -/
theorem upper_envelope_strict (i j : ℝ) (hi : 0 ≤ i) (hij : i < j) :
    i/(i+1) < j/(j+1) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < i+1) (by linarith : 0 < j+1)).2
  nlinarith

/-- All positive levels require a positive shift under the lower estimate. -/
theorem positive_shift (j r : ℝ) (hj : 1 ≤ j)
    (ha : j-1/2 ≤ r*(j+1)) : 0 < r := by
  by_contra! h
  have hh := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ j+1 by linarith)
  linarith

/-- A uniform deficit from one imposes an explicit level cap. -/
theorem uniform_deficit_cap (j r e : ℝ) (hj : 0 ≤ j) (he : 0 < e)
    (hr : r ≤ 1-e) (ha : j-1/2 ≤ r*(j+1)) : e*(j+1) ≤ 3/2 := by
  have hh := mul_nonneg (show 0 ≤ 1-e-r by linarith) (show 0 ≤ j+1 by linarith)
  nlinarith

/-- A fixed deficit can contradict a required large level. -/
theorem deficit_incompatible (j r e L : ℝ) (hj : 0 ≤ j) (he : 0 < e)
    (hL : L ≤ j) (hr : r ≤ 1-e) (ha : j-1/2 ≤ r*(j+1))
    (hc : 3/2 < e*(L+1)) : False := by
  have hh := uniform_deficit_cap j r e hj he hr ha
  have hm := mul_nonneg (le_of_lt he) (sub_nonneg.mpr hL)
  nlinarith

/-- The exact low-level interval selects the pair if both levels are admissible. -/
theorem joint_low_selection (w z : ℕ) (r : ℝ) (hw : 0 < w) (hwz : w < z)
    (hr : r < 5/8) (hz : (z : ℝ)-1/2 ≤ r*((z : ℝ)+1)) : w=1 ∧ z=2 := by
  have hcap : z ≤ 2 := by
    by_contra! h
    have h3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 3 ≤ z by omega)
    exact low_shift_exclusion (z : ℝ) r h3 hr hz
  exact low_level_selection w z hw hwz hcap

/-- A common upper spectral envelope cannot select a unique pair at shift >= 1. -/
theorem upper_envelope_two_pairs (r : ℝ) (hr : 1 ≤ r) :
    (1 : ℝ) ≤ r*2 ∧ (2 : ℝ) ≤ r*3 ∧ (3 : ℝ) ≤ r*4 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Two distinct conditional angles at the same sufficiently large shift. -/
theorem distinct_angles : (1 : ℚ)-2/6 ≠ 1-6/12 := by norm_num

/-- A common scale cannot distinguish an overall positive rescaling of indices. -/
theorem two_mass_scale_degeneracy (a b h c : ℝ) (hc : c ≠ 0) :
    (c*a)*(h/c)=a*h ∧ (c*b)*(h/c)=b*h := by
  exact ⟨lattice_scale_degeneracy a h c hc, lattice_scale_degeneracy b h c hc⟩

/-- A positive triangular mass ratio cannot equal an integer under common scale. -/
theorem integer_boson_ratio_excluded (j n : ℕ) (hj : 0 < j)
    (h : j*(j+1)=n*n) : False := triangular_not_square j n hj h

/-- A boson level bounded by 200 contradicts the electron benchmark. -/
theorem small_search_excluded (j n : ℕ) (hn : 1 ≤ n) (hj : j ≤ 200)
    (h : 157279^2*n*n ≤ j*(j+1)) : False := by
  have hh := electron_level_bound j n hn h
  omega

/-- Local logarithmic mass variation is at least one third for shift >= 1/2. -/
theorem mass_variation_floor (r : ℝ) (hr : 1/2 ≤ r) :
    (1 : ℝ)/3 ≤ r/(1+r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+r)).2
  linarith

/-- The electron constraint strengthens the logarithmic variation floor. -/
theorem electron_variation_floor (r : ℝ) (hr : (314557 : ℝ)/314560 ≤ r) :
    (314557 : ℝ)/629117 ≤ r/(1+r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+r)).2
  linarith

/-- Positive mass variation is stronger away from the maximum scale factor. -/
theorem variation_away_from_max (x r : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : 0 < r) : r/(1+r) ≤ r/(x+r) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1+r) (by linarith : 0 < x+r)).2
  nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hx1)]

/-- Constant conformal scalar profile: two distinct squared scale values force both coefficients to vanish. -/
theorem constant_profile_coefficients (a b c d : ℝ) (hab : a ≠ b)
    (ha : c*a+d=0) (hb : c*b+d=0) : c=0 ∧ d=0 := by
  have hh : c*(a-b)=0 := by nlinarith
  have hc : c=0 := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hab)
  exact ⟨hc, by simpa [hc] using ha⟩

/-- A nonzero constant conformal amplitude forces a vanishing quartic coefficient. -/
theorem constant_profile_quartic (l f : ℝ) (hf : f ≠ 0) (h : l*f^3=0) : l=0 := by
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hf)

/-- Robustness across distinct curvature scales forces conformal coupling and zero mass coefficient. -/
theorem robust_scalar_coupling (x y mu xi : ℝ) (hxy : x ≠ y)
    (hx : mu=12*x*(xi-1/6)) (hy : mu=12*y*(xi-1/6)) : xi=1/6 ∧ mu=0 := by
  have hh : (xi-1/6)*(x-y)=0 := by nlinarith
  have hz := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hxy)
  have hxi : xi=1/6 := by linarith
  exact ⟨hxi, by rw [hxi] at hx; linarith⟩

/-- A nonzero portal coefficient cannot disappear from a constant profile without compensation. -/
theorem portal_obstruction (k f : ℝ) (hf : f ≠ 0) (h : k*f^2=0) : k=0 := by
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hf)

/-- Radial Higgs spectral equation implies a conditional quartic/gauge ratio. -/
theorem higgs_coupling_ratio (l g w J : ℝ) (hg : g ≠ 0) (hw : w ≠ 0)
    (h : 8*w*l=g^2*(J-2)) : l/g^2=(J-2)/(8*w) := by
  field_simp [hg, hw]; nlinarith

/-- A positive radial mass excludes the lowest triangular levels. -/
theorem radial_level_minimum (j : ℕ) (h : 2 < j*(j+1)) : 2 ≤ j := by
  by_contra! hj
  have hh : j=0 ∨ j=1 := by omega
  rcases hh with hh | hh <;> subst j <;> norm_num at h

/-- Conditional electroweak/Planck hierarchy identity. -/
theorem hierarchy_relation (v P J : ℝ) (hP : P ≠ 0) (hJ : J ≠ 2)
    (h : v^2*(J-2)=24*P^2) : v^2/P^2=24/(J-2) := by
  field_simp [hP, sub_ne_zero.mpr hJ]; nlinarith

/-- Vacuum offset can absorb any change of the gravitational energy term. -/
theorem vacuum_offset_freedom (E G : ℝ) : ∃ V : ℝ, E-V=G := by
  exact ⟨E-G, by ring⟩

/-- One-loop running numerator is positive for a nonzero gauge coupling. -/
theorem running_positive (g gp : ℝ) (hg : g ≠ 0) :
    0 < 41*gp^2+19*g^2 := by
  have hh : 0 < g^2 := sq_pos_of_ne_zero hg
  nlinarith [sq_nonneg gp]

/-- Positive running is incompatible with a zero derivative. -/
theorem running_constant_obstruction (g gp : ℝ) (hg : g ≠ 0)
    (h : 41*gp^2+19*g^2=0) : False := by
  have hh := running_positive g gp hg
  linarith

/-- A positive visible recurrence term cannot vanish. -/
theorem visible_recurrence_obstruction (A s : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) :
    0 < 2*A^2*s^2 := by
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA)) (sq_pos_of_ne_zero hs)

/-- Zero sum of two nonnegative recurrence contributions forces both to vanish. -/
theorem recurrence_two_terms (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b=0) : a=0 ∧ b=0 := by constructor <;> linarith

/-- Opposite visible amplitudes cancel without selecting a mass. -/
theorem invisible_mass_amplitude (A : ℝ) : A+(-A)=0 := by ring

/-- A mixed massive mode with positive weight forces a positive pole contribution. -/
theorem mixed_mode_pole (w m s x : ℝ) (hw : 0 < w) (hm : 0 < m)
    (hs : s < 1) (hx : -s ≤ x) : 0 < w*m*(1+x) := by
  exact mul_pos (mul_pos hw hm) (by linarith)

/-- Positive pole contribution cannot be cancelled by a nonnegative remainder. -/
theorem pole_no_cancellation (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a+b := by linarith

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

#print axioms GRFP.lower_estimate_iff
#print axioms GRFP.lower_envelope_strict
#print axioms GRFP.upper_envelope_strict
#print axioms GRFP.positive_shift
#print axioms GRFP.uniform_deficit_cap
#print axioms GRFP.deficit_incompatible
#print axioms GRFP.joint_low_selection
#print axioms GRFP.upper_envelope_two_pairs
#print axioms GRFP.distinct_angles
#print axioms GRFP.two_mass_scale_degeneracy
#print axioms GRFP.integer_boson_ratio_excluded
#print axioms GRFP.small_search_excluded
#print axioms GRFP.mass_variation_floor
#print axioms GRFP.electron_variation_floor
#print axioms GRFP.variation_away_from_max
#print axioms GRFP.constant_profile_coefficients
#print axioms GRFP.constant_profile_quartic
#print axioms GRFP.robust_scalar_coupling
#print axioms GRFP.portal_obstruction
#print axioms GRFP.higgs_coupling_ratio
#print axioms GRFP.radial_level_minimum
#print axioms GRFP.hierarchy_relation
#print axioms GRFP.vacuum_offset_freedom
#print axioms GRFP.running_positive
#print axioms GRFP.running_constant_obstruction
#print axioms GRFP.visible_recurrence_obstruction
#print axioms GRFP.recurrence_two_terms
#print axioms GRFP.invisible_mass_amplitude
#print axioms GRFP.mixed_mode_pole
#print axioms GRFP.pole_no_cancellation

namespace GRFP.Dynamics

-- Exact Bloch work identity, rebuilt locally.
theorem bloch_work (k : ℝ) (M M1 x y z : ℝ → ℝ) (t : ℝ)
    (hM : HasDerivAt M (M1 t) t)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hz : HasDerivAt z (2*M t*y t) t) :
    HasDerivAt (fun u => k*z u + M u*x u) (M1 t*x t) t := by
  have h := (hz.const_mul k).add (hM.fun_mul hx)
  refine h.congr_deriv ?_
  ring

theorem bloch_purity (k M x y z : ℝ) :
    2*x*(-2*k*y)+2*y*(2*k*x-2*M*z)+2*z*(2*M*y)=0 := by ring

theorem bloch_mirror_x (k y : ℝ) : -(-2*k*y)=2*k*y := by ring

theorem bloch_mirror_y (k M x z : ℝ) :
    2*k*(-x)-2*(-M)*z= -(2*k*x-2*M*z) := by ring

theorem bloch_mirror_z (M y : ℝ) : 2*(-M)*y= -(2*M*y) := by ring

theorem mode_energy_square (k M x z : ℝ) :
    (k^2+M^2)*(x^2+z^2)-(k*z+M*x)^2=(k*x-M*z)^2 := by ring

theorem mode_energy_nonnegative (k M x z E : ℝ) (hE : 0 ≤ E)
    (he : E^2=k^2+M^2) (hp : x^2+z^2≤1) : 0≤E+k*z+M*x := by
  have h := mode_energy_square k M x z
  have h1 := mul_nonneg (show 0≤k^2+M^2 by positivity) (show 0≤1-(x^2+z^2) by linarith)
  have h2 : (k*z+M*x)^2≤E^2 := by nlinarith [sq_nonneg (k*x-M*z)]
  by_contra! hn
  have hh : 0 < (- (k*z+M*x)-E)*(- (k*z+M*x)+E) := mul_pos (by linarith) (by linarith)
  nlinarith

-- A positive invariant quadratic form rules out a real expanding eigenmode.
theorem invariant_covariance (q l : ℝ) (hq : 0<q) (h : l^2*q=q) : l^2=1 := by
  have he : (l^2-1)*q=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt hq))

theorem hyperbolic_exclusion (q l : ℝ) (hq : 0<q) (hl : 1<l) : l^2*q≠q := by
  intro h
  have he := invariant_covariance q l hq h
  nlinarith [sq_nonneg (l-1)]

theorem hyperbolic_negative_exclusion (q l : ℝ) (hq : 0<q) (hl : l < -1) : l^2*q≠q := by
  intro h
  have he := invariant_covariance q l hq h
  nlinarith [sq_nonneg (l+1)]

theorem wronskian (u v du dv q : ℝ) : du*dv+u*(-q*v)-(-q*u)*v-du*dv=0 := by ring

theorem monodromy_characteristic (a b c d l : ℝ) (h : a*d-b*c=1) :
    (a-l)*(d-l)-b*c=l^2-(a+d)*l+1 := by nlinarith

theorem trace_discriminant (tr : ℝ) (h : 2<tr) : 0<tr^2-4 := by nlinarith [sq_nonneg (tr-2)]

theorem trace_discriminant_negative (tr : ℝ) (h : tr < -2) : 0<tr^2-4 := by nlinarith [sq_nonneg (tr+2)]

theorem vector_lame_reduction (h A m j : ℝ) (hh : h≠0) (hA : A≠0)
    (hm : m^2=h^2*j*(j+1)) : m^2*A^2/(2*(h*A)^2)=j*(j+1)/2 := by
  apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hh hA)))).2
  rw [hm]
  ring

theorem radial_lame_reduction (h m j : ℝ) (hh : h≠0)
    (hm : m^2+2*h^2=h^2*j*(j+1)) : m^2/h^2=j*(j+1)-2 := by
  apply (div_eq_iff (pow_ne_zero 2 hh)).2
  nlinarith

end GRFP.Dynamics

#print axioms GRFP.Dynamics.bloch_work
#print axioms GRFP.Dynamics.bloch_purity
#print axioms GRFP.Dynamics.bloch_mirror_x
#print axioms GRFP.Dynamics.bloch_mirror_y
#print axioms GRFP.Dynamics.bloch_mirror_z
#print axioms GRFP.Dynamics.mode_energy_square
#print axioms GRFP.Dynamics.mode_energy_nonnegative
#print axioms GRFP.Dynamics.invariant_covariance
#print axioms GRFP.Dynamics.hyperbolic_exclusion
#print axioms GRFP.Dynamics.hyperbolic_negative_exclusion
#print axioms GRFP.Dynamics.wronskian
#print axioms GRFP.Dynamics.monodromy_characteristic
#print axioms GRFP.Dynamics.trace_discriminant
#print axioms GRFP.Dynamics.trace_discriminant_negative
#print axioms GRFP.Dynamics.vector_lame_reduction
#print axioms GRFP.Dynamics.radial_lame_reduction

