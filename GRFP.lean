import GRFPCore

noncomputable section

/- N243: conditional mass-curvature reconstruction. The analytic Friedmann
   estimate and the vanishing normalized remainder are explicit hypotheses,
   not consequences of the algebraic certificates below. -/
namespace GRFP.N243

open Filter
open scoped Topology BigOperators

def massSquareSum {ι : Type*} [Fintype ι] (m : ι → ℝ) : ℝ :=
  ∑ j, (m j)^2

def curvatureCoefficient (G α S : ℝ) : ℝ := G * S / (48 * Real.pi^2 * α)

theorem coefficient_reconstruction (G α S : ℝ) (hG : G ≠ 0) (hα : α ≠ 0) :
    (48 * Real.pi^2 * α / G) * curvatureCoefficient G α S = S := by
  unfold curvatureCoefficient
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp

theorem normalized_curvature_limit (l : Filter ℝ) (R e : ℝ → ℝ) (K : ℝ)
    (h : ∀ᶠ a in l, R a / Real.log a = K + e a)
    (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun a => R a / Real.log a) l (𝓝 K) := by
  have ht : Tendsto (fun a => K + e a) l (𝓝 K) := by
    simpa only [add_zero] using (tendsto_const_nhds.add he :
      Tendsto (fun a => K + e a) l (𝓝 (K + 0)))
  refine ht.congr' ?_
  filter_upwards [h] with a ha
  exact ha.symm

theorem mass_sum_from_limit {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (G α L : ℝ) (hG : G ≠ 0) (hα : α ≠ 0)
    (hL : L = curvatureCoefficient G α (massSquareSum m)) :
    massSquareSum m = (48 * Real.pi^2 * α / G) * L := by
  rw [hL, coefficient_reconstruction G α _ hG hα]

theorem mass_lattice_sum {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (n : ι → ℕ) (lam : ℝ) (hm : ∀ j, (m j)^2 = lam * (n j : ℝ)^2) :
    massSquareSum m = lam * (∑ j, (n j : ℝ)^2) := by
  unfold massSquareSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hm j)

theorem lattice_reconstruction {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (n : ι → ℕ) (G α lam L : ℝ) (hG : G ≠ 0) (hα : α ≠ 0)
    (hlam : lam ≠ 0) (hm : ∀ j, (m j)^2 = lam * (n j : ℝ)^2)
    (hL : L = curvatureCoefficient G α (massSquareSum m)) :
    (∑ j, (n j : ℝ)^2) = (48 * Real.pi^2 * α / G) * L / lam := by
  have hs := mass_sum_from_limit m G α L hG hα hL
  rw [mass_lattice_sum m n lam hm] at hs
  apply (eq_div_iff hlam).2
  calc
    (∑ j, (n j : ℝ)^2) * lam = lam * (∑ j, (n j : ℝ)^2) := mul_comm _ _
    _ = (48 * Real.pi^2 * α / G) * L := hs

theorem scale_log_coefficient (K c : ℝ) :
    6 * 20 * (K * c^3 / 120) = K * c^3 := by ring

end GRFP.N243

#print axioms GRFP.N243.coefficient_reconstruction
#print axioms GRFP.N243.normalized_curvature_limit
#print axioms GRFP.N243.mass_sum_from_limit
#print axioms GRFP.N243.mass_lattice_sum
#print axioms GRFP.N243.lattice_reconstruction
#print axioms GRFP.N243.scale_log_coefficient

/-! GRFP-14: identifiability of the two mass moments in the logarithmic
Friedmann coefficient. Extraction from the full state-dependent equation
is not assumed to follow from boundedness of its remainder. -/
namespace GRFP.MomentRigidity
open scoped BigOperators

def moment {ι : Type*} [Fintype ι] (m : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, m i ^ p

theorem log_coefficient_split {ι : Type*} [Fintype ι] (m : ι → ℝ) (a v : ℝ) :
    (∑ i, m i ^ 2 * (v ^ 2 + m i ^ 2 * a ^ 4)) =
      moment m 2 * v ^ 2 + moment m 4 * a ^ 4 := by
  unfold moment
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem two_coefficient_identifiability (u v s t P Q P' Q' : ℝ)
    (hd : u * t - v * s ≠ 0)
    (h1 : u * P + v * Q = u * P' + v * Q')
    (h2 : s * P + t * Q = s * P' + t * Q') : P = P' ∧ Q = Q' := by
  have hp : (u * t - v * s) * (P - P') = 0 := by
    linear_combination t * h1 - v * h2
  have hq : (u * t - v * s) * (Q - Q') = 0 := by
    linear_combination u * h2 - s * h1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hd)⟩

theorem two_species_rigidity (x y u v : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hxy : x ≤ y) (huv : u ≤ v)
    (h2 : x^2 + y^2 = u^2 + v^2)
    (h4 : x^4 + y^4 = u^4 + v^4) : x = u ∧ y = v := by
  have hy : 0 ≤ y := hx.trans hxy
  have hv : 0 ≤ v := hu.trans huv
  have hp : x^2 * y^2 = u^2 * v^2 := by
    nlinarith [congrArg (fun z : ℝ => z^2) h2]
  have hf : (x^2 - u^2) * (x^2 - v^2) = 0 := by
    linear_combination x^2 * h2 - hp
  have hs : x^2 = u^2 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact sub_eq_zero.mp h
    · have h' := sub_eq_zero.mp h
      have h'' : y^2 = u^2 := by linarith
      have hle : x^2 ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy hx)]
      have hle' : u^2 ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg hv hu)]
      linarith
  have ht : y^2 = v^2 := by linarith
  constructor
  · have h : (x-u)*(x+u) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  · have h : (y-v)*(y+v) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith

theorem three_species_collision :
    (1:ℕ)^2 + 11^2 + 12^2 = 4^2 + 9^2 + 13^2 ∧
    (1:ℕ)^4 + 11^4 + 12^4 = 4^4 + 9^4 + 13^4 ∧
    (1:ℕ)^6 + 11^6 + 12^6 ≠ 4^6 + 9^6 + 13^6 := by decide

theorem three_squared_species_product (x y z u v w : ℝ)
    (h1 : x+y+z = u+v+w) (h2 : x^2+y^2+z^2 = u^2+v^2+w^2)
    (h3 : x^3+y^3+z^3 = u^3+v^3+w^3) : x*y*z = u*v*w := by
  have hp : x*y+x*z+y*z = u*v+u*w+v*w := by
    nlinarith [congrArg (fun q : ℝ => q^2) h1]
  linear_combination (h3 - (x+y+z) * h2 - (u^2+v^2+w^2) * h1 +
    (x+y+z) * hp + (u*v+u*w+v*w) * h1) / 3

end GRFP.MomentRigidity

#print axioms GRFP.MomentRigidity.log_coefficient_split
#print axioms GRFP.MomentRigidity.two_coefficient_identifiability
#print axioms GRFP.MomentRigidity.two_species_rigidity
#print axioms GRFP.MomentRigidity.three_species_collision
#print axioms GRFP.MomentRigidity.three_squared_species_product
