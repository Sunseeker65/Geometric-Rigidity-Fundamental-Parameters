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
  exact ht.congr' h.symm

theorem mass_sum_from_limit {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (G α L : ℝ) (hG : G ≠ 0) (hα : α ≠ 0)
    (hL : L = curvatureCoefficient G α (massSquareSum m)) :
    massSquareSum m = (48 * Real.pi^2 * α / G) * L := by
  rw [hL, coefficient_reconstruction G α _ hG hα]

theorem mass_lattice_sum {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (n : ι → ℕ) (λ₀ : ℝ) (hm : ∀ j, (m j)^2 = λ₀ * (n j : ℝ)^2) :
    massSquareSum m = λ₀ * ∑ j, (n j : ℝ)^2 := by
  unfold massSquareSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hm j)

theorem lattice_reconstruction {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (n : ι → ℕ) (G α λ₀ L : ℝ) (hG : G ≠ 0) (hα : α ≠ 0)
    (hλ : λ₀ ≠ 0) (hm : ∀ j, (m j)^2 = λ₀ * (n j : ℝ)^2)
    (hL : L = curvatureCoefficient G α (massSquareSum m)) :
    (∑ j, (n j : ℝ)^2) = (48 * Real.pi^2 * α / G) * L / λ₀ := by
  have hs := mass_sum_from_limit m G α L hG hα hL
  rw [mass_lattice_sum m n λ₀ hm] at hs
  apply (eq_div_iff hλ).2
  rw [mul_comm]
  exact hs

theorem scale_log_coefficient (K c : ℝ) :
    6 * 20 * (K * c^3 / 120) = K * c^3 := by ring

end GRFP.N243

#print axioms GRFP.N243.coefficient_reconstruction
#print axioms GRFP.N243.normalized_curvature_limit
#print axioms GRFP.N243.mass_sum_from_limit
#print axioms GRFP.N243.mass_lattice_sum
#print axioms GRFP.N243.lattice_reconstruction
#print axioms GRFP.N243.scale_log_coefficient
