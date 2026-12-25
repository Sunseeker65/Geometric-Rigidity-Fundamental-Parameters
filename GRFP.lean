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

/-! Joint rigidity: exact coefficient separation, remainder obstruction,
three-species reconstruction and scale-independent lattice ratios. -/
namespace GRFP.JointRigidity

theorem cubic_certificate (x y z u v w t : ℝ)
    (h1 : x+y+z = u+v+w) (h2 : x^2+y^2+z^2 = u^2+v^2+w^2)
    (h3 : x^3+y^3+z^3 = u^3+v^3+w^3) :
    (t-x)*(t-y)*(t-z) = (t-u)*(t-v)*(t-w) := by
  have hp : x*y+x*z+y*z = u*v+u*w+v*w := by
    nlinarith [congrArg (fun q : ℝ => q^2) h1]
  have hq := GRFP.MomentRigidity.three_squared_species_product x y z u v w h1 h2 h3
  linear_combination -t^2*h1 + t*hp - hq

theorem three_ordered_rigidity (x y z u v w : ℝ)
    (hxy : x ≤ y) (hyz : y ≤ z) (huv : u ≤ v) (hvw : v ≤ w)
    (h1 : x+y+z = u+v+w) (h2 : x^2+y^2+z^2 = u^2+v^2+w^2)
    (h3 : x^3+y^3+z^3 = u^3+v^3+w^3) : x=u ∧ y=v ∧ z=w := by
  have rootX : (x-u)*(x-v)*(x-w)=0 := by
    have h := cubic_certificate x y z u v w x h1 h2 h3
    linear_combination -h
  have rootU : (u-x)*(u-y)*(u-z)=0 := by
    have h := cubic_certificate x y z u v w u h1 h2 h3
    linear_combination h
  have hxu : u ≤ x := by
    rcases mul_eq_zero.mp rootX with h | h
    · rcases mul_eq_zero.mp h with h | h <;> linarith
    · linarith
  have hux : x ≤ u := by
    rcases mul_eq_zero.mp rootU with h | h
    · rcases mul_eq_zero.mp h with h | h <;> linarith
    · linarith
  have e : x=u := le_antisymm hux hxu
  have hs : y+z=v+w := by linarith
  have hsq : y^2+z^2=v^2+w^2 := by rw [e] at h2; linarith
  have hp : y*z=v*w := by nlinarith [congrArg (fun q : ℝ => q^2) hs]
  have hr : (y-v)*(y-w)=0 := by linear_combination y*hs-hp
  have ey : y=v := by
    rcases mul_eq_zero.mp hr with h | h
    · linarith
    · linarith
  exact ⟨e,ey,by linarith⟩

theorem remainder_absorption (P Q P' Q' u v r : ℝ) :
    P*u+Q*v+r = P'*u+Q'*v+(r+(P-P')*u+(Q-Q')*v) := by ring

theorem bounded_absorption (Q Q' v r B C : ℝ) (hr : |r| ≤ B) (hv : |v| ≤ C) :
    |r+(Q-Q')*v| ≤ B+ |Q-Q'| * C := by
  calc
    _ ≤ |r|+ |(Q-Q')*v| := abs_add_le _ _
    _ = |r|+ |Q-Q'| * |v| := by rw [abs_mul]
    _ ≤ B+ |Q-Q'| * C := add_le_add hr (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem scale_ratio_rigidity (s t p q r k : ℝ) (ht : t ≠ 0)
    (h1 : s*p=t*r) (h2 : s*q=t*k) : p*k=q*r := by
  have h : t*(p*k-q*r)=0 := by linear_combination q*h1-p*h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht)

theorem lattice_scale_fixed (s t p : ℝ) (hp : p ≠ 0) (h : s*p=t*p) : s=t := by
  have hz : (s-t)*p=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp)

theorem angle_identifiability (p q r s : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) :
    1-p/q = 1-r/s ↔ p*s=r*q := by
  constructor
  · intro h
    have e : p/q=r/s := by linarith
    exact (div_eq_div_iff hq hs).mp e
  · intro h
    rw [(div_eq_div_iff hq hs).mpr h]

theorem three_channel_identifiability (a b c d e f g h i x y z u v w : ℝ)
    (hd : a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g) ≠ 0)
    (h1 : a*x+b*y+c*z=a*u+b*v+c*w)
    (h2 : d*x+e*y+f*z=d*u+e*v+f*w)
    (h3 : g*x+h*y+i*z=g*u+h*v+i*w) : x=u ∧ y=v ∧ z=w := by
  have hx : (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*(x-u)=0 := by
    linear_combination (e*i-f*h)*h1+(c*h-b*i)*h2+(b*f-c*e)*h3
  have hy : (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*(y-v)=0 := by
    linear_combination (f*g-d*i)*h1+(a*i-c*g)*h2+(c*d-a*f)*h3
  have hz : (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*(z-w)=0 := by
    linear_combination (d*h-e*g)*h1+(b*g-a*h)*h2+(a*e-b*d)*h3
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)⟩

end GRFP.JointRigidity

#print axioms GRFP.JointRigidity.cubic_certificate
#print axioms GRFP.JointRigidity.three_ordered_rigidity
#print axioms GRFP.JointRigidity.remainder_absorption
#print axioms GRFP.JointRigidity.bounded_absorption
#print axioms GRFP.JointRigidity.scale_ratio_rigidity
#print axioms GRFP.JointRigidity.lattice_scale_fixed
#print axioms GRFP.JointRigidity.angle_identifiability
#print axioms GRFP.JointRigidity.three_channel_identifiability
