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

/-! GRFP-20: conditional asymptotic separation and scale rigidity. -/
namespace GRFP.SpectralClosure
open Filter
open scoped Topology

theorem limit_channel_unique (l : Filter ℝ) [NeBot l] (f e d : ℝ → ℝ)
    (P Q : ℝ) (hf : ∀ᶠ a in l, f a = P + e a)
    (hg : ∀ᶠ a in l, f a = Q + d a)
    (he : Tendsto e l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) : P = Q := by
  have hp : Tendsto (fun a => P + e a) l (𝓝 P) := by
    simpa only [add_zero] using (tendsto_const_nhds.add he :
      Tendsto (fun a => P + e a) l (𝓝 (P + 0)))
  have hq : Tendsto (fun a => Q + d a) l (𝓝 Q) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hd :
      Tendsto (fun a => Q + d a) l (𝓝 (Q + 0)))
  have hp' : Tendsto f l (𝓝 P) := hp.congr' (by
    filter_upwards [hf] with a ha
    exact ha.symm)
  have hq' : Tendsto f l (𝓝 Q) := hq.congr' (by
    filter_upwards [hg] with a ha
    exact ha.symm)
  exact tendsto_nhds_unique hp' hq'

theorem residual_channel (P Q u v r : ℝ) (hv : v ≠ 0) :
    (P*u+Q*v+r-P*u)/v = Q+r/v := by
  field_simp; ring

theorem residual_difference (P Q Q' u v r r' : ℝ) (hv : v ≠ 0)
    (h : P*u+Q*v+r=P*u+Q'*v+r') : Q-Q'=(r'-r)/v := by
  apply (eq_div_iff hv).2
  linear_combination h

theorem residual_bound (Q Q' v r r' B : ℝ) (hv : 0 < v)
    (hr : |r| ≤ B) (hr' : |r'| ≤ B)
    (h : Q*v+r=Q'*v+r') : |Q-Q'| * v ≤ 2*B := by
  have he : (Q-Q')*v=r'-r := by linear_combination h
  calc
    _ = |(Q-Q')*v| := by rw [abs_mul, abs_of_pos hv]
    _ = |r'-r| := by rw [he]
    _ ≤ |r'| + |r| := by
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le r' (-r))
    _ ≤ 2*B := by linarith

theorem two_moment_scale (s t A B : ℝ) (hA : A ≠ 0)
    (h : s*A=t*A) : s^2*B=t^2*B := by
  rw [GRFP.JointRigidity.lattice_scale_fixed s t A hA h]

theorem scale_free_moment (s A B : ℝ) (hs : s ≠ 0) (hA : A ≠ 0) :
    (s^2*B)/(s*A)^2=B/A^2 := by
  field_simp

theorem scale_free_collision (s t A B C D : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hA : A ≠ 0) (hC : C ≠ 0)
    (h1 : s*A=t*C) (h2 : s^2*B=t^2*D) : B/A^2=D/C^2 := by
  calc
    B/A^2 = (s^2*B)/(s*A)^2 := (scale_free_moment s A B hs hA).symm
    _ = (t^2*D)/(t*C)^2 := by rw [h1,h2]
    _ = D/C^2 := scale_free_moment t C D ht hC

theorem common_scale_angle (s p q : ℝ) (hs : s ≠ 0) (hq : q ≠ 0) :
    1-(s*p)/(s*q)=1-p/q := by
  field_simp

theorem boson_level_injective (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x*(x+1)=y*(y+1)) : x=y := by
  have hz : (x-y)*(x+y+1)=0 := by linear_combination h
  have hp : x+y+1 ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp)

theorem joint_boson_reconstruction (s t x y u v : ℝ) (hs : s ≠ 0)
    (hst : s=t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : s*(x*(x+1))=t*(u*(u+1)))
    (h2 : s*(y*(y+1))=t*(v*(v+1))) : x=u ∧ y=v := by
  subst t
  have hxu : s*(x*(x+1)-u*(u+1))=0 := by linear_combination h1
  have hyv : s*(y*(y+1)-v*(v+1))=0 := by linear_combination h2
  exact ⟨boson_level_injective x u hx hu (sub_eq_zero.mp ((mul_eq_zero.mp hxu).resolve_left hs)),
    boson_level_injective y v hy hv (sub_eq_zero.mp ((mul_eq_zero.mp hyv).resolve_left hs))⟩

theorem sector_channel_separation (a b c d F B F' B' : ℝ)
    (hdet : a*d-b*c ≠ 0) (h1 : a*F+b*B=a*F'+b*B')
    (h2 : c*F+d*B=c*F'+d*B') : F=F' ∧ B=B' := by
  have hf : (a*d-b*c)*(F-F')=0 := by linear_combination d*h1-b*h2
  have hb : (a*d-b*c)*(B-B')=0 := by linear_combination a*h2-c*h1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hdet)⟩

theorem sector_rank_obstruction (a b c d F B k : ℝ) (h : a*d=b*c) :
    a*(F+b*k)+b*(B-a*k)=a*F+b*B ∧
    c*(F+b*k)+d*(B-a*k)=c*F+d*B := by
  constructor
  · ring
  · linear_combination -k*h

end GRFP.SpectralClosure

#print axioms GRFP.SpectralClosure.limit_channel_unique
#print axioms GRFP.SpectralClosure.residual_channel
#print axioms GRFP.SpectralClosure.residual_difference
#print axioms GRFP.SpectralClosure.residual_bound
#print axioms GRFP.SpectralClosure.two_moment_scale
#print axioms GRFP.SpectralClosure.scale_free_moment
#print axioms GRFP.SpectralClosure.scale_free_collision
#print axioms GRFP.SpectralClosure.common_scale_angle
#print axioms GRFP.SpectralClosure.boson_level_injective
#print axioms GRFP.SpectralClosure.joint_boson_reconstruction
#print axioms GRFP.SpectralClosure.sector_channel_separation
#print axioms GRFP.SpectralClosure.sector_rank_obstruction

/- Conditional inverse backreaction: exact two-point rank, nuisance channels,
   finite moment obstructions, and joint scale/angle certificates. -/
namespace GRFP.InverseBackreaction
open Filter
open scoped Topology

theorem friedmann_two_point (v w a b P Q U V : ℝ)
    (hd : v^2*b^4-a^4*w^2 ≠ 0)
    (h1 : P*v^2+Q*a^4=U*v^2+V*a^4)
    (h2 : P*w^2+Q*b^4=U*w^2+V*b^4) : P=U ∧ Q=V := by
  have e1 : v^2*P+a^4*Q=v^2*U+a^4*V := by linear_combination h1
  have e2 : w^2*P+b^4*Q=w^2*U+b^4*V := by linear_combination h2
  exact GRFP.SpectralClosure.sector_channel_separation (v^2) (a^4) (w^2) (b^4) P Q U V hd e1 e2

theorem friedmann_rank_near_bang (v a b : ℝ) (hv : v ≠ 0) (ha : a = 0) (hb : b ≠ 0) :
    v^2*b^4-a^4*v^2 ≠ 0 := by
  subst a
  simpa using mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 4 hb)

theorem log_channel_exact (a v P Q : ℝ) (ha : a ≠ 0) (hl : Real.log a ≠ 0) :
    ((P*v^2+Q*a^4)*Real.log a-P*v^2*Real.log a)/(a^4*Real.log a)=Q := by
  field_simp; ring

theorem log_channel_remainder (a v P Q r : ℝ) (ha : a ≠ 0) (hl : Real.log a ≠ 0) :
    ((P*v^2+Q*a^4)*Real.log a+r-P*v^2*Real.log a)/(a^4*Real.log a)=Q+r/(a^4*Real.log a) := by
  field_simp; ring

theorem log_channel_limit (l : Filter ℝ) (F e : ℝ → ℝ) (Q : ℝ)
    (h : ∀ᶠ a in l, F a = Q+e a) (he : Tendsto e l (𝓝 0)) :
    Tendsto F l (𝓝 Q) := by
  have ht : Tendsto (fun a => Q+e a) l (𝓝 Q) := by
    simpa only [add_zero] using (tendsto_const_nhds.add he :
      Tendsto (fun a => Q+e a) l (𝓝 (Q+0)))
  refine ht.congr' ?_
  filter_upwards [h] with a ha
  exact ha.symm

theorem nuisance_cancel (P Q C u v w z : ℝ) :
    (P*u+Q*v+C)*z-(P*w+Q*z+C)*v = P*(u*z-w*v)+C*(z-v) := by ring

theorem constant_nuisance_rank (u v w x y z P Q C U V D : ℝ)
    (hd : u*(x-z)-v*(w-y)+(w*z-x*y) ≠ 0)
    (h1 : u*P+v*Q+C=u*U+v*V+D)
    (h2 : w*P+x*Q+C=w*U+x*V+D)
    (h3 : y*P+z*Q+C=y*U+z*V+D) : P=U ∧ Q=V ∧ C=D := by
  apply GRFP.JointRigidity.three_channel_identifiability u v 1 w x 1 y z 1 P Q C U V D
  · intro h
    apply hd
    linear_combination h
  · simpa using h1
  · simpa using h2
  · simpa using h3

theorem fourth_collision :
    (7:ℤ)^2+24^2+25^2+34^2=14^2+15^2+31^2+32^2 ∧
    (7:ℤ)^4+24^4+25^4+34^4=14^4+15^4+31^4+32^4 ∧
    (7:ℤ)^6+24^6+25^6+34^6=14^6+15^6+31^6+32^6 ∧
    (7:ℤ)^8+24^8+25^8+34^8≠14^8+15^8+31^8+32^8 := by norm_num

theorem fourth_newton (a b c d : ℝ) :
    24*(a*b*c*d) = (a+b+c+d)^4-6*(a+b+c+d)^2*(a^2+b^2+c^2+d^2)+
    3*(a^2+b^2+c^2+d^2)^2+8*(a+b+c+d)*(a^3+b^3+c^3+d^3)-6*(a^4+b^4+c^4+d^4) := by ring

theorem fourth_product_rigidity (a b c d e f g h : ℝ)
    (h1 : a+b+c+d=e+f+g+h) (h2 : a^2+b^2+c^2+d^2=e^2+f^2+g^2+h^2)
    (h3 : a^3+b^3+c^3+d^3=e^3+f^3+g^3+h^3)
    (h4 : a^4+b^4+c^4+d^4=e^4+f^4+g^4+h^4) : a*b*c*d=e*f*g*h := by
  have hp := fourth_newton a b c d
  rw [h1,h2,h3,h4] at hp
  linarith [fourth_newton e f g h]

theorem scale_free_sixth (s A C : ℝ) (hs : s ≠ 0) (hA : A ≠ 0) :
    (s^3*C)/(s*A)^3=C/A^3 := by field_simp

theorem angle_gap (p q r s : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) :
    (1-p/q)-(1-r/s)=(r*q-p*s)/(q*s) := by
  field_simp; ring

theorem integer_angle_separation (p q r s : ℤ) (h : r*q-p*s ≠ 0) :
    1 ≤ |r*q-p*s| := by
  by_cases hp : 0 ≤ r*q-p*s
  · rw [abs_of_nonneg hp]
    omega
  · rw [abs_of_neg (lt_of_not_ge hp)]
    omega

theorem scale_from_anchor (s t n : ℝ) (hn : n ≠ 0) (h : s*n^2=t*n^2) : s=t := by
  exact GRFP.JointRigidity.lattice_scale_fixed s t (n^2) (pow_ne_zero 2 hn) h

theorem joint_anchor_angle (s t n p q r k : ℝ) (hn : n ≠ 0) (hs : s ≠ 0)
    (h0 : s*n^2=t*n^2) (h1 : s*p=t*r) (h2 : s*q=t*k) :
    s=t ∧ p=r ∧ q=k ∧ 1-p/q=1-r/k := by
  have e := scale_from_anchor s t n hn h0
  subst t
  have ep : p=r := mul_left_cancel₀ hs h1
  have eq : q=k := mul_left_cancel₀ hs h2
  exact ⟨rfl,ep,eq,by rw [ep,eq]⟩

theorem anomaly_scale_degeneracy (G A S k : ℝ) (hk : k ≠ 0) :
    G*(k*S)/(k*A)=G*S/A := by
  by_cases hA : A=0
  · simp [hA]
  · field_simp

theorem anomaly_anchor (G A S T : ℝ) (hG : G ≠ 0) (hA : A ≠ 0)
    (h : G*S/A=G*T/A) : S=T := by
  have hh := (div_eq_div_iff hA hA).mp h
  have e : G*S=G*T := mul_right_cancel₀ hA hh
  exact mul_left_cancel₀ hG e

end GRFP.InverseBackreaction

#print axioms GRFP.InverseBackreaction.friedmann_two_point
#print axioms GRFP.InverseBackreaction.friedmann_rank_near_bang
#print axioms GRFP.InverseBackreaction.log_channel_exact
#print axioms GRFP.InverseBackreaction.log_channel_remainder
#print axioms GRFP.InverseBackreaction.log_channel_limit
#print axioms GRFP.InverseBackreaction.nuisance_cancel
#print axioms GRFP.InverseBackreaction.constant_nuisance_rank
#print axioms GRFP.InverseBackreaction.fourth_collision
#print axioms GRFP.InverseBackreaction.fourth_newton
#print axioms GRFP.InverseBackreaction.fourth_product_rigidity
#print axioms GRFP.InverseBackreaction.scale_free_sixth
#print axioms GRFP.InverseBackreaction.angle_gap
#print axioms GRFP.InverseBackreaction.integer_angle_separation
#print axioms GRFP.InverseBackreaction.scale_from_anchor
#print axioms GRFP.InverseBackreaction.joint_anchor_angle
#print axioms GRFP.InverseBackreaction.anomaly_scale_degeneracy
#print axioms GRFP.InverseBackreaction.anomaly_anchor


namespace GRFP.DeepClosure
open Filter
open scoped Topology

theorem inverse_error_first (a b c d x y r s : ℝ) (h1 : a*x+b*y=r) (h2 : c*x+d*y=s) :
    (a*d-b*c)*x=d*r-b*s := by linear_combination d*h1-b*h2

theorem inverse_error_second (a b c d x y r s : ℝ) (h1 : a*x+b*y=r) (h2 : c*x+d*y=s) :
    (a*d-b*c)*y=a*s-c*r := by linear_combination a*h2-c*h1

theorem inverse_exact_first (a b c d x y r s : ℝ) (hd : a*d-b*c ≠ 0)
    (h1 : a*x+b*y=r) (h2 : c*x+d*y=s) : x=(d*r-b*s)/(a*d-b*c) := by
  apply (eq_div_iff hd).2
  rw [mul_comm]
  exact inverse_error_first a b c d x y r s h1 h2

theorem inverse_exact_second (a b c d x y r s : ℝ) (hd : a*d-b*c ≠ 0)
    (h1 : a*x+b*y=r) (h2 : c*x+d*y=s) : y=(a*s-c*r)/(a*d-b*c) := by
  apply (eq_div_iff hd).2
  rw [mul_comm]
  exact inverse_error_second a b c d x y r s h1 h2

theorem inverse_bound_first (a b c d x y r s E : ℝ) (hr : |r| ≤ E) (hs : |s| ≤ E)
    (h1 : a*x+b*y=r) (h2 : c*x+d*y=s) :
    |a*d-b*c| * |x| ≤ (|d|+|b|)*E := by
  calc
    _ = |(a*d-b*c)*x| := by rw [abs_mul]
    _ = |d*r-b*s| := by rw [inverse_error_first a b c d x y r s h1 h2]
    _ ≤ |d*r|+|b*s| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (d*r) (-(b*s))
    _ ≤ _ := by
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg d)) (mul_le_mul_of_nonneg_left hs (abs_nonneg b))

theorem inverse_bound_second (a b c d x y r s E : ℝ) (hr : |r| ≤ E) (hs : |s| ≤ E)
    (h1 : a*x+b*y=r) (h2 : c*x+d*y=s) :
    |a*d-b*c| * |y| ≤ (|a|+|c|)*E := by
  calc
    _ = |(a*d-b*c)*y| := by rw [abs_mul]
    _ = |a*s-c*r| := by rw [inverse_error_second a b c d x y r s h1 h2]
    _ ≤ |a*s|+|c*r| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a*s) (-(c*r))
    _ ≤ _ := by
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg a)) (mul_le_mul_of_nonneg_left hr (abs_nonneg c))

theorem rank_one_nonunique (a b c d : ℝ) (h : a*d=b*c) (hb : b ≠ 0) :
    ∃ x y : ℝ, x ≠ 0 ∧ a*x+b*y=0 ∧ c*x+d*y=0 := by
  refine ⟨b,-a,hb,?_,?_⟩
  · ring
  · linear_combination -h

theorem unknown_remainder_obstruction (P Q : ℝ) (u v r : ℝ → ℝ) :
    ∃ s : ℝ → ℝ, ∀ a, P*u a+Q*v a+r a=P*u a+(Q+1)*v a+s a := by
  refine ⟨fun a => r a-v a,?_⟩
  intro a
  ring

theorem normalized_remainder_obstruction (Q r v : ℝ) (hv : v ≠ 0) :
    (r-Q*v)/v=r/v-Q := by field_simp

theorem two_remainders_unique (l : Filter ℝ) [NeBot l] (f e d : ℝ → ℝ) (P Q : ℝ)
    (h : ∀ᶠ a in l, P+e a=Q+d a) (hf : ∀ᶠ a in l, f a=P+e a)
    (he : Tendsto e l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) : P=Q := by
  apply GRFP.SpectralClosure.limit_channel_unique l f e d P Q hf _ he hd
  filter_upwards [h,hf] with a ha hb
  exact hb.trans ha

theorem vanishing_channel_limit (l : Filter ℝ) (v : ℝ → ℝ) (P Q : ℝ)
    (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun a => P*v a) l (𝓝 0) ∧ Tendsto (fun a => Q*v a) l (𝓝 0) := by
  constructor
  · simpa only [mul_zero] using (tendsto_const_nhds.mul hv : Tendsto (fun a => P*v a) l (𝓝 (P*0)))
  · simpa only [mul_zero] using (tendsto_const_nhds.mul hv : Tendsto (fun a => Q*v a) l (𝓝 (Q*0)))

theorem scale_anchor_positive (s t n m : ℝ) (hs : 0 < s) (hn : 0 < n) (hm : 0 < m)
    (h : s*n^2=t*m^2) (hscale : s=t) : n=m := by
  subst t
  have hh : n^2=m^2 := mul_left_cancel₀ (ne_of_gt hs) h
  have hz : (n-m)*(n+m)=0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))

theorem positive_mass_anchor (s t n : ℝ) (hn : 0 < n) (h : s*n^2=t*n^2) : s=t := by
  exact GRFP.InverseBackreaction.scale_from_anchor s t n (ne_of_gt hn) h

theorem integer_level_gap (n m : ℤ) (h : n < m) (hn : 0 ≤ n) : n*(n+1)+2 ≤ m*(m+1) := by
  have h2 : 0 ≤ (m-n-1)*(m+n+2) := mul_nonneg (by omega) (by omega)
  nlinarith

theorem angle_order (p q : ℝ) (hp : 0 < p) (hq : p < q) : 0 < 1-p/q ∧ 1-p/q < 1 := by
  have hq0 : 0 < q := lt_trans hp hq
  constructor
  · have h := (div_lt_iff₀ hq0).2 (show p < 1*q by simpa only [one_mul] using hq)
    linarith
  · have h := div_pos hp hq0
    linarith

theorem anomaly_ratio_obstruction (A S k : ℝ) (hA : A ≠ 0) (hk : k ≠ 0) : (k*S)/(k*A)=S/A := by field_simp

theorem anomaly_two_channels (A B S T : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hS : S ≠ 0)
    (h1 : S/A=T/B) (h2 : S=T) : A=B := by
  subst T
  have h := (div_eq_div_iff hA hB).mp h1
  exact (mul_left_cancel₀ hS h).symm

theorem newton_2_2 (a b : ℝ) : 2*(a*b)=(a+b)*(a^1+b^1)-1*(a^2+b^2) := by ring

theorem characteristic_2 (a b x : ℝ) : (x-a)*(x-b)=x^2-(a+b)*x^1+(a*b) := by ring

theorem newton_3_2 (a b c : ℝ) : 2*(a*b+a*c+b*c)=(a+b+c)*(a^1+b^1+c^1)-1*(a^2+b^2+c^2) := by ring

theorem newton_3_3 (a b c : ℝ) : 3*(a*b*c)=(a*b+a*c+b*c)*(a^1+b^1+c^1)-(a+b+c)*(a^2+b^2+c^2)+1*(a^3+b^3+c^3) := by ring

theorem characteristic_3 (a b c x : ℝ) : (x-a)*(x-b)*(x-c)=x^3-(a+b+c)*x^2+(a*b+a*c+b*c)*x^1-(a*b*c) := by ring

theorem newton_4_2 (a b c d : ℝ) : 2*(a*b+a*c+a*d+b*c+b*d+c*d)=(a+b+c+d)*(a^1+b^1+c^1+d^1)-1*(a^2+b^2+c^2+d^2) := by ring

theorem newton_4_3 (a b c d : ℝ) : 3*(a*b*c+a*b*d+a*c*d+b*c*d)=(a*b+a*c+a*d+b*c+b*d+c*d)*(a^1+b^1+c^1+d^1)-(a+b+c+d)*(a^2+b^2+c^2+d^2)+1*(a^3+b^3+c^3+d^3) := by ring

theorem newton_4_4 (a b c d : ℝ) : 4*(a*b*c*d)=(a*b*c+a*b*d+a*c*d+b*c*d)*(a^1+b^1+c^1+d^1)-(a*b+a*c+a*d+b*c+b*d+c*d)*(a^2+b^2+c^2+d^2)+(a+b+c+d)*(a^3+b^3+c^3+d^3)-1*(a^4+b^4+c^4+d^4) := by ring

theorem characteristic_4 (a b c d x : ℝ) : (x-a)*(x-b)*(x-c)*(x-d)=x^4-(a+b+c+d)*x^3+(a*b+a*c+a*d+b*c+b*d+c*d)*x^2-(a*b*c+a*b*d+a*c*d+b*c*d)*x^1+(a*b*c*d) := by ring

theorem newton_5_2 (a b c d e : ℝ) : 2*(a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e)=(a+b+c+d+e)*(a^1+b^1+c^1+d^1+e^1)-1*(a^2+b^2+c^2+d^2+e^2) := by ring

theorem newton_5_3 (a b c d e : ℝ) : 3*(a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e)=(a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e)*(a^1+b^1+c^1+d^1+e^1)-(a+b+c+d+e)*(a^2+b^2+c^2+d^2+e^2)+1*(a^3+b^3+c^3+d^3+e^3) := by ring

theorem newton_5_4 (a b c d e : ℝ) : 4*(a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e)=(a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e)*(a^1+b^1+c^1+d^1+e^1)-(a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e)*(a^2+b^2+c^2+d^2+e^2)+(a+b+c+d+e)*(a^3+b^3+c^3+d^3+e^3)-1*(a^4+b^4+c^4+d^4+e^4) := by ring

theorem newton_5_5 (a b c d e : ℝ) : 5*(a*b*c*d*e)=(a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e)*(a^1+b^1+c^1+d^1+e^1)-(a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e)*(a^2+b^2+c^2+d^2+e^2)+(a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e)*(a^3+b^3+c^3+d^3+e^3)-(a+b+c+d+e)*(a^4+b^4+c^4+d^4+e^4)+1*(a^5+b^5+c^5+d^5+e^5) := by ring

theorem characteristic_5 (a b c d e x : ℝ) : (x-a)*(x-b)*(x-c)*(x-d)*(x-e)=x^5-(a+b+c+d+e)*x^4+(a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e)*x^3-(a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e)*x^2+(a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e)*x^1-(a*b*c*d*e) := by ring

theorem fourth_moment_positive (a b : ℝ) : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith [sq_nonneg (a^2-b^2)]

theorem fourth_moment_upper (a b : ℝ) : a^4+b^4 ≤ (a^2+b^2)^2 := by nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]

theorem moment_variance_three (a b c : ℝ) : 3*(a^2+b^2+c^2)-(a+b+c)^2=(a-b)^2+(a-c)^2+(b-c)^2 := by ring

theorem moment_variance_four (a b c d : ℝ) : 4*(a^2+b^2+c^2+d^2)-(a+b+c+d)^2=(a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2 := by ring

theorem moment_variance_five (a b c d e : ℝ) : 5*(a^2+b^2+c^2+d^2+e^2)-(a+b+c+d+e)^2=(a-b)^2+(a-c)^2+(a-d)^2+(a-e)^2+(b-c)^2+(b-d)^2+(b-e)^2+(c-d)^2+(c-e)^2+(d-e)^2 := by ring

theorem fourth_collision_gap  : (7:ℤ)^8+24^8+25^8+34^8-(14^8+15^8+31^8+32^8)=92021529600 := by norm_num

theorem joint_two_sector_anchor (a b c d F B U V s t n : ℝ) (hd : a*d-b*c ≠ 0) (hn : n ≠ 0)
    (h1 : a*F+b*B=a*U+b*V) (h2 : c*F+d*B=c*U+d*V)
    (h3 : s*n^2=t*n^2) : F=U ∧ B=V ∧ s=t := by
  obtain ⟨hf,hb⟩ := GRFP.SpectralClosure.sector_channel_separation a b c d F B U V hd h1 h2
  exact ⟨hf,hb,GRFP.InverseBackreaction.scale_from_anchor s t n hn h3⟩

end GRFP.DeepClosure

#print axioms GRFP.DeepClosure.inverse_error_first
#print axioms GRFP.DeepClosure.inverse_error_second
#print axioms GRFP.DeepClosure.inverse_exact_first
#print axioms GRFP.DeepClosure.inverse_exact_second
#print axioms GRFP.DeepClosure.inverse_bound_first
#print axioms GRFP.DeepClosure.inverse_bound_second
#print axioms GRFP.DeepClosure.rank_one_nonunique
#print axioms GRFP.DeepClosure.unknown_remainder_obstruction
#print axioms GRFP.DeepClosure.normalized_remainder_obstruction
#print axioms GRFP.DeepClosure.two_remainders_unique
#print axioms GRFP.DeepClosure.vanishing_channel_limit
#print axioms GRFP.DeepClosure.scale_anchor_positive
#print axioms GRFP.DeepClosure.positive_mass_anchor
#print axioms GRFP.DeepClosure.integer_level_gap
#print axioms GRFP.DeepClosure.angle_order
#print axioms GRFP.DeepClosure.anomaly_ratio_obstruction
#print axioms GRFP.DeepClosure.anomaly_two_channels
#print axioms GRFP.DeepClosure.newton_2_2
#print axioms GRFP.DeepClosure.characteristic_2
#print axioms GRFP.DeepClosure.newton_3_2
#print axioms GRFP.DeepClosure.newton_3_3
#print axioms GRFP.DeepClosure.characteristic_3
#print axioms GRFP.DeepClosure.newton_4_2
#print axioms GRFP.DeepClosure.newton_4_3
#print axioms GRFP.DeepClosure.newton_4_4
#print axioms GRFP.DeepClosure.characteristic_4
#print axioms GRFP.DeepClosure.newton_5_2
#print axioms GRFP.DeepClosure.newton_5_3
#print axioms GRFP.DeepClosure.newton_5_4
#print axioms GRFP.DeepClosure.newton_5_5
#print axioms GRFP.DeepClosure.characteristic_5
#print axioms GRFP.DeepClosure.fourth_moment_positive
#print axioms GRFP.DeepClosure.fourth_moment_upper
#print axioms GRFP.DeepClosure.moment_variance_three
#print axioms GRFP.DeepClosure.moment_variance_four
#print axioms GRFP.DeepClosure.moment_variance_five
#print axioms GRFP.DeepClosure.fourth_collision_gap
#print axioms GRFP.DeepClosure.joint_two_sector_anchor


/- Conditional information rigidity and exact obstructions. -/
namespace GRFP.InformationRigidity

theorem nuisance_difference_1 (P u0 u1 c0 : ℝ) : (-1)*(P*u0+c0*(0:ℝ)^0)+(1)*(P*u1+c0*(1:ℝ)^0)=P*((-1)*(u0)+(1)*(u1)) := by
  ring

theorem nuisance_difference_2 (P u0 u1 u2 c0 c1 : ℝ) : (1)*(P*u0+c0*(0:ℝ)^0+c1*(0:ℝ)^1)+(-2)*(P*u1+c0*(1:ℝ)^0+c1*(1:ℝ)^1)+(1)*(P*u2+c0*(2:ℝ)^0+c1*(2:ℝ)^1)=P*((1)*(u0)+(-2)*(u1)+(1)*(u2)) := by
  ring

theorem nuisance_difference_3 (P u0 u1 u2 u3 c0 c1 c2 : ℝ) : (-1)*(P*u0+c0*(0:ℝ)^0+c1*(0:ℝ)^1+c2*(0:ℝ)^2)+(3)*(P*u1+c0*(1:ℝ)^0+c1*(1:ℝ)^1+c2*(1:ℝ)^2)+(-3)*(P*u2+c0*(2:ℝ)^0+c1*(2:ℝ)^1+c2*(2:ℝ)^2)+(1)*(P*u3+c0*(3:ℝ)^0+c1*(3:ℝ)^1+c2*(3:ℝ)^2)=P*((-1)*(u0)+(3)*(u1)+(-3)*(u2)+(1)*(u3)) := by
  ring

theorem nuisance_difference_4 (P u0 u1 u2 u3 u4 c0 c1 c2 c3 : ℝ) : (1)*(P*u0+c0*(0:ℝ)^0+c1*(0:ℝ)^1+c2*(0:ℝ)^2+c3*(0:ℝ)^3)+(-4)*(P*u1+c0*(1:ℝ)^0+c1*(1:ℝ)^1+c2*(1:ℝ)^2+c3*(1:ℝ)^3)+(6)*(P*u2+c0*(2:ℝ)^0+c1*(2:ℝ)^1+c2*(2:ℝ)^2+c3*(2:ℝ)^3)+(-4)*(P*u3+c0*(3:ℝ)^0+c1*(3:ℝ)^1+c2*(3:ℝ)^2+c3*(3:ℝ)^3)+(1)*(P*u4+c0*(4:ℝ)^0+c1*(4:ℝ)^1+c2*(4:ℝ)^2+c3*(4:ℝ)^3)=P*((1)*(u0)+(-4)*(u1)+(6)*(u2)+(-4)*(u3)+(1)*(u4)) := by
  ring

theorem relative_remainder_nonunique (P Q u v r : ℝ) : P*u+Q*v+r=P*u+(Q+1)*v+(r-v) := by
  ring

theorem leading_subtraction_error (P Q e u v r : ℝ) : P*u+Q*v+r-(P+e)*u=Q*v+r-e*u := by
  ring

theorem two_channel_rank_factor (a b v w : ℝ) : v^2*b^4-w^2*a^4=(v*b^2-w*a^2)*(v*b^2+w*a^2) := by
  ring

theorem rank_positive_branch (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y) : x^2-y^2 ≠ 0 := by
  intro hz
  have hp : (x-y)*(x+y)=0 := by calc
    (x-y)*(x+y)=x^2-y^2 := by ring
    _ = 0 := hz
  rcases mul_eq_zero.mp hp with h1 | h2
  · exact h (by linarith)
  · exact h (by linarith)

theorem power_scale_2 (s x y : ℝ) : (s*x)^2+(s*y)^2=s^2*(x^2+y^2) := by
  ring

theorem power_difference_2 (x y : ℝ) : x^2-y^2=(x-y)*(x^1*y^0+x^0*y^1) := by
  ring

theorem power_scale_3 (s x y : ℝ) : (s*x)^3+(s*y)^3=s^3*(x^3+y^3) := by
  ring

theorem power_difference_3 (x y : ℝ) : x^3-y^3=(x-y)*(x^2*y^0+x^1*y^1+x^0*y^2) := by
  ring

theorem power_scale_4 (s x y : ℝ) : (s*x)^4+(s*y)^4=s^4*(x^4+y^4) := by
  ring

theorem power_difference_4 (x y : ℝ) : x^4-y^4=(x-y)*(x^3*y^0+x^2*y^1+x^1*y^2+x^0*y^3) := by
  ring

theorem power_scale_5 (s x y : ℝ) : (s*x)^5+(s*y)^5=s^5*(x^5+y^5) := by
  ring

theorem power_difference_5 (x y : ℝ) : x^5-y^5=(x-y)*(x^4*y^0+x^3*y^1+x^2*y^2+x^1*y^3+x^0*y^4) := by
  ring

theorem power_scale_6 (s x y : ℝ) : (s*x)^6+(s*y)^6=s^6*(x^6+y^6) := by
  ring

theorem power_difference_6 (x y : ℝ) : x^6-y^6=(x-y)*(x^5*y^0+x^4*y^1+x^3*y^2+x^2*y^3+x^1*y^4+x^0*y^5) := by
  ring

theorem integer_square_gap (n m : ℤ) (hn : 0 ≤ n) (h : n < m) : n^2+1 ≤ m^2 := by
  have h1 : n+1 ≤ m := by omega
  nlinarith [mul_nonneg (show 0 ≤ m-n-1 by omega) (show 0 ≤ m+n+1 by omega)]

theorem scale_moment_cross (s t A B C D : ℝ) (h1 : s*A=t*C) (h2 : s^2*B=t^2*D) : s^2*(B*C^2-D*A^2)=0 := by
  calc
    s^2*(B*C^2-D*A^2) = (s^2*B)*C^2-D*(s*A)^2 := by ring
    _ = 0 := by rw [h1,h2]; ring

theorem prouhet_squared_level_moment_1 : ( (1:ℤ)^1+(4:ℤ)^1+(6:ℤ)^1+(7:ℤ)^1+(10:ℤ)^1+(11:ℤ)^1+(13:ℤ)^1+(16:ℤ)^1+(18:ℤ)^1+(19:ℤ)^1+(21:ℤ)^1+(24:ℤ)^1+(25:ℤ)^1+(28:ℤ)^1+(30:ℤ)^1+(31:ℤ)^1 ) = ( (2:ℤ)^1+(3:ℤ)^1+(5:ℤ)^1+(8:ℤ)^1+(9:ℤ)^1+(12:ℤ)^1+(14:ℤ)^1+(15:ℤ)^1+(17:ℤ)^1+(20:ℤ)^1+(22:ℤ)^1+(23:ℤ)^1+(26:ℤ)^1+(27:ℤ)^1+(29:ℤ)^1+(32:ℤ)^1 ) := by
  norm_num

theorem prouhet_squared_level_moment_2 : ( (1:ℤ)^2+(4:ℤ)^2+(6:ℤ)^2+(7:ℤ)^2+(10:ℤ)^2+(11:ℤ)^2+(13:ℤ)^2+(16:ℤ)^2+(18:ℤ)^2+(19:ℤ)^2+(21:ℤ)^2+(24:ℤ)^2+(25:ℤ)^2+(28:ℤ)^2+(30:ℤ)^2+(31:ℤ)^2 ) = ( (2:ℤ)^2+(3:ℤ)^2+(5:ℤ)^2+(8:ℤ)^2+(9:ℤ)^2+(12:ℤ)^2+(14:ℤ)^2+(15:ℤ)^2+(17:ℤ)^2+(20:ℤ)^2+(22:ℤ)^2+(23:ℤ)^2+(26:ℤ)^2+(27:ℤ)^2+(29:ℤ)^2+(32:ℤ)^2 ) := by
  norm_num

theorem prouhet_squared_level_moment_3 : ( (1:ℤ)^3+(4:ℤ)^3+(6:ℤ)^3+(7:ℤ)^3+(10:ℤ)^3+(11:ℤ)^3+(13:ℤ)^3+(16:ℤ)^3+(18:ℤ)^3+(19:ℤ)^3+(21:ℤ)^3+(24:ℤ)^3+(25:ℤ)^3+(28:ℤ)^3+(30:ℤ)^3+(31:ℤ)^3 ) = ( (2:ℤ)^3+(3:ℤ)^3+(5:ℤ)^3+(8:ℤ)^3+(9:ℤ)^3+(12:ℤ)^3+(14:ℤ)^3+(15:ℤ)^3+(17:ℤ)^3+(20:ℤ)^3+(22:ℤ)^3+(23:ℤ)^3+(26:ℤ)^3+(27:ℤ)^3+(29:ℤ)^3+(32:ℤ)^3 ) := by
  norm_num

theorem prouhet_squared_level_moment_4 : ( (1:ℤ)^4+(4:ℤ)^4+(6:ℤ)^4+(7:ℤ)^4+(10:ℤ)^4+(11:ℤ)^4+(13:ℤ)^4+(16:ℤ)^4+(18:ℤ)^4+(19:ℤ)^4+(21:ℤ)^4+(24:ℤ)^4+(25:ℤ)^4+(28:ℤ)^4+(30:ℤ)^4+(31:ℤ)^4 ) = ( (2:ℤ)^4+(3:ℤ)^4+(5:ℤ)^4+(8:ℤ)^4+(9:ℤ)^4+(12:ℤ)^4+(14:ℤ)^4+(15:ℤ)^4+(17:ℤ)^4+(20:ℤ)^4+(22:ℤ)^4+(23:ℤ)^4+(26:ℤ)^4+(27:ℤ)^4+(29:ℤ)^4+(32:ℤ)^4 ) := by
  norm_num

theorem prouhet_squared_level_fifth_separates : ( (1:ℤ)^5+(4:ℤ)^5+(6:ℤ)^5+(7:ℤ)^5+(10:ℤ)^5+(11:ℤ)^5+(13:ℤ)^5+(16:ℤ)^5+(18:ℤ)^5+(19:ℤ)^5+(21:ℤ)^5+(24:ℤ)^5+(25:ℤ)^5+(28:ℤ)^5+(30:ℤ)^5+(31:ℤ)^5 ) ≠ ( (2:ℤ)^5+(3:ℤ)^5+(5:ℤ)^5+(8:ℤ)^5+(9:ℤ)^5+(12:ℤ)^5+(14:ℤ)^5+(15:ℤ)^5+(17:ℤ)^5+(20:ℤ)^5+(22:ℤ)^5+(23:ℤ)^5+(26:ℤ)^5+(27:ℤ)^5+(29:ℤ)^5+(32:ℤ)^5 ) := by
  norm_num

theorem root_support_2 (a0 a1 b0 b1 : ℝ) (h : ∀ x : ℝ, (x-a0)*(x-a1)=(x-b0)*(x-b1)) : a0=b0 ∨ a0=b1 := by
  have hz : (a0-b0)*(a0-b1)=0 := by
    rw [← h a0]
    ring
  simp only [mul_eq_zero, sub_eq_zero] at hz
  tauto

theorem root_support_3 (a0 a1 a2 b0 b1 b2 : ℝ) (h : ∀ x : ℝ, (x-a0)*(x-a1)*(x-a2)=(x-b0)*(x-b1)*(x-b2)) : a0=b0 ∨ a0=b1 ∨ a0=b2 := by
  have hz : (a0-b0)*(a0-b1)*(a0-b2)=0 := by
    rw [← h a0]
    ring
  simp only [mul_eq_zero, sub_eq_zero] at hz
  tauto

theorem root_support_4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) (h : ∀ x : ℝ, (x-a0)*(x-a1)*(x-a2)*(x-a3)=(x-b0)*(x-b1)*(x-b2)*(x-b3)) : a0=b0 ∨ a0=b1 ∨ a0=b2 ∨ a0=b3 := by
  have hz : (a0-b0)*(a0-b1)*(a0-b2)*(a0-b3)=0 := by
    rw [← h a0]
    ring
  simp only [mul_eq_zero, sub_eq_zero] at hz
  tauto

theorem root_support_5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) (h : ∀ x : ℝ, (x-a0)*(x-a1)*(x-a2)*(x-a3)*(x-a4)=(x-b0)*(x-b1)*(x-b2)*(x-b3)*(x-b4)) : a0=b0 ∨ a0=b1 ∨ a0=b2 ∨ a0=b3 ∨ a0=b4 := by
  have hz : (a0-b0)*(a0-b1)*(a0-b2)*(a0-b3)*(a0-b4)=0 := by
    rw [← h a0]
    ring
  simp only [mul_eq_zero, sub_eq_zero] at hz
  tauto

theorem root_support_6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) (h : ∀ x : ℝ, (x-a0)*(x-a1)*(x-a2)*(x-a3)*(x-a4)*(x-a5)=(x-b0)*(x-b1)*(x-b2)*(x-b3)*(x-b4)*(x-b5)) : a0=b0 ∨ a0=b1 ∨ a0=b2 ∨ a0=b3 ∨ a0=b4 ∨ a0=b5 := by
  have hz : (a0-b0)*(a0-b1)*(a0-b2)*(a0-b3)*(a0-b4)*(a0-b5)=0 := by
    rw [← h a0]
    ring
  simp only [mul_eq_zero, sub_eq_zero] at hz
  tauto

theorem three_channel_first (a b c d e f g h i x y z r s t : ℝ) (h1 : a*x+b*y+c*z=r) (h2 : d*x+e*y+f*z=s) (h3 : g*x+h*y+i*z=t) : (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*x=(e*i-f*h)*r+(c*h-b*i)*s+(b*f-c*e)*t := by
  linear_combination (e*i-f*h)*h1+(c*h-b*i)*h2+(b*f-c*e)*h3

theorem three_channel_second (a b c d e f g h i x y z r s t : ℝ) (h1 : a*x+b*y+c*z=r) (h2 : d*x+e*y+f*z=s) (h3 : g*x+h*y+i*z=t) : (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*y=(f*g-d*i)*r+(a*i-c*g)*s+(c*d-a*f)*t := by
  linear_combination (f*g-d*i)*h1+(a*i-c*g)*h2+(c*d-a*f)*h3

theorem three_channel_third (a b c d e f g h i x y z r s t : ℝ) (h1 : a*x+b*y+c*z=r) (h2 : d*x+e*y+f*z=s) (h3 : g*x+h*y+i*z=t) : (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*z=(d*h-e*g)*r+(b*g-a*h)*s+(a*e-b*d)*t := by
  linear_combination (d*h-e*g)*h1+(b*g-a*h)*h2+(a*e-b*d)*h3

theorem state_residual_gauge (P Q U V u v r : ℝ) : P*u+Q*v+r=U*u+V*v+(r+(P-U)*u+(Q-V)*v) := by
  ring

theorem anomaly_cross_constraint (G A B S T : ℝ) (h : G*S*B=G*T*A) (hg : G ≠ 0) : S*B=T*A := by
  have hz : G*(S*B-T*A)=0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact (hg h0).elim
  · linarith

end GRFP.InformationRigidity

#print axioms GRFP.InformationRigidity.nuisance_difference_1
#print axioms GRFP.InformationRigidity.nuisance_difference_2
#print axioms GRFP.InformationRigidity.nuisance_difference_3
#print axioms GRFP.InformationRigidity.nuisance_difference_4
#print axioms GRFP.InformationRigidity.relative_remainder_nonunique
#print axioms GRFP.InformationRigidity.leading_subtraction_error
#print axioms GRFP.InformationRigidity.two_channel_rank_factor
#print axioms GRFP.InformationRigidity.rank_positive_branch
#print axioms GRFP.InformationRigidity.power_scale_2
#print axioms GRFP.InformationRigidity.power_difference_2
#print axioms GRFP.InformationRigidity.power_scale_3
#print axioms GRFP.InformationRigidity.power_difference_3
#print axioms GRFP.InformationRigidity.power_scale_4
#print axioms GRFP.InformationRigidity.power_difference_4
#print axioms GRFP.InformationRigidity.power_scale_5
#print axioms GRFP.InformationRigidity.power_difference_5
#print axioms GRFP.InformationRigidity.power_scale_6
#print axioms GRFP.InformationRigidity.power_difference_6
#print axioms GRFP.InformationRigidity.integer_square_gap
#print axioms GRFP.InformationRigidity.scale_moment_cross
#print axioms GRFP.InformationRigidity.prouhet_squared_level_moment_1
#print axioms GRFP.InformationRigidity.prouhet_squared_level_moment_2
#print axioms GRFP.InformationRigidity.prouhet_squared_level_moment_3
#print axioms GRFP.InformationRigidity.prouhet_squared_level_moment_4
#print axioms GRFP.InformationRigidity.prouhet_squared_level_fifth_separates
#print axioms GRFP.InformationRigidity.root_support_2
#print axioms GRFP.InformationRigidity.root_support_3
#print axioms GRFP.InformationRigidity.root_support_4
#print axioms GRFP.InformationRigidity.root_support_5
#print axioms GRFP.InformationRigidity.root_support_6
#print axioms GRFP.InformationRigidity.three_channel_first
#print axioms GRFP.InformationRigidity.three_channel_second
#print axioms GRFP.InformationRigidity.three_channel_third
#print axioms GRFP.InformationRigidity.state_residual_gauge
#print axioms GRFP.InformationRigidity.anomaly_cross_constraint

/- Targeted state compensation tests. The pole observable is the finite-mode
   positive-Lambda observable, not a theorem about the negative-Lambda branch. -/
namespace GRFP.StateClosure

 theorem pole_mixed_exclusion (w m x s : ℝ) (hw : 0 < w) (hm : 0 < m)
    (hs : s < 1) (hx : -s ≤ x) : 0 < w * (m * (1+x)) := by
  exact mul_pos hw (mul_pos hm (by linarith))

 theorem pole_compensation_bound (m n x y : ℝ) (hn : 0 < n)
    (hy : y ≤ 1) (h : m*(1+x)=n*(1+y)) : m*(1+x) ≤ 2*n := by
  have h1 := mul_le_mul_of_nonneg_left (show 1+y ≤ 2 by linarith) hn.le
  rw [h]
  linarith

 theorem pole_interval_separation (m n s t x y : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hx : -s ≤ x) (hy : y ≤ t) (hgap : n*(1+t) < m*(1-s)) :
    n*(1+y) < m*(1+x) := by
  have h1 := mul_le_mul_of_nonneg_left (show 1+y ≤ 1+t by linarith) hn
  have h2 := mul_le_mul_of_nonneg_left (show 1-s ≤ 1+x by linarith) hm
  exact h1.trans_lt (hgap.trans_le h2)

 theorem pole_empty_saturates (x y z : ℝ) (h : x^2+y^2+z^2 ≤ 1) (hx : x = -1) :
    y=0 ∧ z=0 := by
  subst x
  constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]

 theorem pole_purity_obstruction (x y z s : ℝ) (h : x^2+y^2+z^2=s^2)
    (hs : 0 ≤ s) (hs1 : s < 1) : x ≠ -1 := by
  intro hx
  subst x
  have h2 := mul_pos (show 0 < 1-s by linarith) (show 0 < 1+s by linarith)
  nlinarith [sq_nonneg y, sq_nonneg z]

 theorem pole_jump_separation (l m n x y : ℝ) (hl : 0 < l)
    (h : n*(1+y) < m*(1+x)) : 6*l*(n*(1+y)) < 6*l*(m*(1+x)) := by
  exact mul_lt_mul_of_pos_left h (by positivity)

 theorem pole_observable_not_injective :
    (2:ℝ)*(1+0)=1*(1+1) ∧ (2:ℝ) ≠ 1 := by norm_num

 theorem pole_zero_observable_not_injective :
    (2:ℝ)*(1+(-1))=3*(1+(-1)) ∧ (2:ℝ) ≠ 3 := by norm_num

 theorem pole_and_square_single_species (m n x y : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hs : m^2=n^2) (hp : m*(1+x)=n*(1+y)) : m=n ∧ x=y := by
  have hz : (m-n)*(m+n)=0 := by nlinarith
  have he : m=n := by
    rcases mul_eq_zero.mp hz with h | h
    · linarith
    · linarith
  subst n
  have hxy : m*(x-y)=0 := by linear_combination hp
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hm.ne')⟩

 theorem bloch_tangent_purity (k M x y z dx dy dz : ℝ)
    (hx : dx = -2*k*y) (hy : dy=2*k*x-2*M*z) (hz : dz=2*M*y) :
    2*x*dx+2*y*dy+2*z*dz=0 := by
  rw [hx,hy,hz]
  ring

 theorem bloch_work_compensation (k M dM x _z dx dz : ℝ)
    (h : k*dz+M*dx=0) : k*dz+dM*x+M*dx=dM*x := by linarith

 theorem work_channel_separates (m n x y v : ℝ) (hv : v ≠ 0)
    (h : v*(m*x)=v*(n*y)) : m*x=n*y := by
  exact mul_left_cancel₀ hv h

 theorem energy_and_work_separate (k m n a x y z q u v : ℝ)
    (he : u+k*z+m*a*x=v+k*q+n*a*y) (hw : m*x=n*y) :
    k*(z-q)=v-u := by
  have h := congrArg (fun t : ℝ => a*t) hw
  linear_combination he - h

 theorem energy_work_fixed_vacuum (k m n a x y z q u : ℝ) (hk : k ≠ 0)
    (he : u+k*z+m*a*x=u+k*q+n*a*y) (hw : m*x=n*y) : z=q := by
  have h := congrArg (fun t : ℝ => a*t) hw
  have hz : k*(z-q)=0 := by linear_combination he - h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)

end GRFP.StateClosure

#print axioms GRFP.StateClosure.pole_mixed_exclusion
#print axioms GRFP.StateClosure.pole_compensation_bound
#print axioms GRFP.StateClosure.pole_interval_separation
#print axioms GRFP.StateClosure.pole_empty_saturates
#print axioms GRFP.StateClosure.pole_purity_obstruction
#print axioms GRFP.StateClosure.pole_jump_separation
#print axioms GRFP.StateClosure.pole_observable_not_injective
#print axioms GRFP.StateClosure.pole_zero_observable_not_injective
#print axioms GRFP.StateClosure.pole_and_square_single_species
#print axioms GRFP.StateClosure.bloch_tangent_purity
#print axioms GRFP.StateClosure.bloch_work_compensation
#print axioms GRFP.StateClosure.work_channel_separates
#print axioms GRFP.StateClosure.energy_and_work_separate
#print axioms GRFP.StateClosure.energy_work_fixed_vacuum

/- Dynamic closure of a single resolved Dirac mode. Equality of the
   vacuum-subtracted channels and their jets is a hypothesis, not a
   consequence of equality of the total renormalized stress tensor. -/
namespace GRFP.DynamicClosure

theorem positive_mass_square_injective (m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : m^2=n^2) : m=n := by
  have h0 : (m-n)*(m+n)=0 := by nlinarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · linarith

theorem weighted_y_from_x_jet (k m n dx du y v : ℝ) (hk : k ≠ 0)
    (hx : dx = -2*k*y) (hu : du = -2*k*v) (h : m*dx=n*du) : m*y=n*v := by
  rw [hx,hu] at h
  have h0 : k*(m*y-n*v)=0 := by linear_combination -h/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hk)

theorem weighted_y_jet_mass_constraint (k a m n x u z dy dv : ℝ)
    (hy : dy=2*k*x-2*m*a*z) (hv : dv=2*k*u-2*n*a*z)
    (hx : m*x=n*u) (hd : m*dy=n*dv) : (m^2-n^2)*a*z=0 := by
  rw [hy,hv] at hd
  linear_combination k*hx-hd/2

theorem mass_from_nonzero_longitudinal (m n a z : ℝ) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≠ 0) (hz : z ≠ 0) (h : (m^2-n^2)*a*z=0) : m=n := by
  have h1 := (mul_eq_zero.mp h).resolve_right hz
  have h2 := (mul_eq_zero.mp h1).resolve_right ha
  exact positive_mass_square_injective m n hm hn (sub_eq_zero.mp h2)

theorem dynamic_mass_rigidity (k a m n x u z dy dv : ℝ)
    (hm : 0 < m) (hn : 0 < n) (ha : a ≠ 0) (hz : z ≠ 0)
    (hy : dy=2*k*x-2*m*a*z) (hv : dv=2*k*u-2*n*a*z)
    (hx : m*x=n*u) (hd : m*dy=n*dv) : m=n := by
  exact mass_from_nonzero_longitudinal m n a z hm hn ha hz
    (weighted_y_jet_mass_constraint k a m n x u z dy dv hy hv hx hd)

theorem zero_longitudinal_jet_forces_y (m a y dz : ℝ) (hm : m ≠ 0) (ha : a ≠ 0)
    (h : dz=2*m*a*y) (hd : dz=0) : y=0 := by
  have h0 : (2*m*a)*y=0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hm) ha)

theorem zero_transverse_jet_forces_x (k x dy : ℝ) (hk : k ≠ 0)
    (h : dy=2*k*x) (hd : dy=0) : x=0 := by
  have h0 : (2*k)*x=0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hk)

theorem nonzero_purity_excludes_flat_longitudinal (k m a x y z dy dz : ℝ)
    (hk : k ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0)
    (hy : dy=2*k*x-2*m*a*z) (hz : dz=2*m*a*y)
    (hp : 0 < x^2+y^2+z^2) : z ≠ 0 ∨ dy ≠ 0 ∨ dz ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1,h2,h3⟩
  have hy0 := zero_longitudinal_jet_forces_y m a y dz hm ha hz h3
  have hx0 := zero_transverse_jet_forces_x k x dy hk (by simpa [h1] using hy) h2
  simp [hx0,hy0,h1] at hp

theorem state_from_weighted_channels (m x u y v z q : ℝ) (hm : m ≠ 0)
    (hx : m*x=m*u) (hy : m*y=m*v) (hz : z=q) : x=u ∧ y=v ∧ z=q := by
  exact ⟨mul_left_cancel₀ hm hx, mul_left_cancel₀ hm hy, hz⟩

theorem vacuum_square_mass_constraint (k a m n U V : ℝ)
    (hU : U^2=k^2+m^2*a^2) (hV : V^2=k^2+n^2*a^2) (h : U=V) :
    (m^2-n^2)*a^2=0 := by
  subst V
  linear_combination hV-hU

theorem vacuum_energy_mass_rigidity (k a m n U V : ℝ) (ha : a ≠ 0)
    (hm : 0 < m) (hn : 0 < n)
    (hU : U^2=k^2+m^2*a^2) (hV : V^2=k^2+n^2*a^2) (h : U=V) : m=n := by
  have h0 := vacuum_square_mass_constraint k a m n U V hU hV h
  exact positive_mass_square_injective m n hm hn
    (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 ha)))

theorem bang_energy_state_rigidity (k x y : ℝ) (hk : k ≠ 0)
    (h : k+k*x=k+k*y) : x=y := by
  have h0 : k*(x-y)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hk)

theorem bang_work_jet_constraint (k m n c y v : ℝ)
    (h : m^2*c-2*k^2*m*y=n^2*c-2*k^2*n*v) :
    (m^2-n^2)*c=2*k^2*(m*y-n*v) := by
  linear_combination h

theorem bang_work_jet_mass_rigidity (k m n c y v : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0)
    (h : m^2*c-2*k^2*m*y=n^2*c-2*k^2*n*v) (hy : m*y=n*v) : m=n := by
  have h0 : (m^2-n^2)*c=0 := by linear_combination h+2*k^2*hy
  exact positive_mass_square_injective m n hm hn
    (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hc))

end GRFP.DynamicClosure

#print axioms GRFP.DynamicClosure.positive_mass_square_injective
#print axioms GRFP.DynamicClosure.weighted_y_from_x_jet
#print axioms GRFP.DynamicClosure.weighted_y_jet_mass_constraint
#print axioms GRFP.DynamicClosure.mass_from_nonzero_longitudinal
#print axioms GRFP.DynamicClosure.dynamic_mass_rigidity
#print axioms GRFP.DynamicClosure.zero_longitudinal_jet_forces_y
#print axioms GRFP.DynamicClosure.zero_transverse_jet_forces_x
#print axioms GRFP.DynamicClosure.nonzero_purity_excludes_flat_longitudinal
#print axioms GRFP.DynamicClosure.state_from_weighted_channels
#print axioms GRFP.DynamicClosure.vacuum_square_mass_constraint
#print axioms GRFP.DynamicClosure.vacuum_energy_mass_rigidity
#print axioms GRFP.DynamicClosure.bang_energy_state_rigidity
#print axioms GRFP.DynamicClosure.bang_work_jet_constraint
#print axioms GRFP.DynamicClosure.bang_work_jet_mass_rigidity

/- Resolved jet closure and total-energy obstructions. These are local
   algebraic consequences of the indicated dynamical jet equations. -/
namespace GRFP.ChannelClosure

theorem longitudinal_second_jet (m a da y dy ddz : ℝ)
    (h : ddz=2*m*(da*y+a*dy)) (hy : y=0) : ddz=2*m*a*dy := by
  rw [hy] at h
  linear_combination h

theorem longitudinal_two_jet_observable (k m a da x y z dy dz ddz : ℝ)
    (hk : k ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0)
    (hy : dy=2*k*x-2*m*a*z) (hz : dz=2*m*a*y)
    (hzz : ddz=2*m*(da*y+a*dy)) (hp : 0 < x^2+y^2+z^2) :
    z ≠ 0 ∨ dz ≠ 0 ∨ ddz ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hz0,hdz0,hddz0⟩
  have hy0 := GRFP.DynamicClosure.zero_longitudinal_jet_forces_y m a y dz hm ha hz hdz0
  have hdy0 := GRFP.DynamicClosure.zero_longitudinal_jet_forces_y m a dy ddz hm ha
    (longitudinal_second_jet m a da y dy ddz hzz hy0) hddz0
  have hx0 := GRFP.DynamicClosure.zero_transverse_jet_forces_x k x dy hk (by simpa [hz0] using hy) hdy0
  simp [hx0,hy0,hz0] at hp

theorem mass_from_longitudinal_two_jet (m n a z dz ddz : ℝ)
    (hm : 0 < m) (hn : 0 < n) (ha : a ≠ 0)
    (hobs : z ≠ 0 ∨ dz ≠ 0 ∨ ddz ≠ 0)
    (h0 : (m^2-n^2)*a*z=0) (h1 : (m^2-n^2)*a*dz=0)
    (h2 : (m^2-n^2)*a*ddz=0) : m=n := by
  rcases hobs with hz | hz | hz
  · exact GRFP.DynamicClosure.mass_from_nonzero_longitudinal m n a z hm hn ha hz h0
  · exact GRFP.DynamicClosure.mass_from_nonzero_longitudinal m n a dz hm hn ha hz h1
  · exact GRFP.DynamicClosure.mass_from_nonzero_longitudinal m n a ddz hm hn ha hz h2

theorem differentiated_constraint (d a da z dz : ℝ)
    (ha : a ≠ 0) (h0 : d*a*z=0) (h1 : d*(da*z+a*dz)=0) : d*a*dz=0 := by
  have hz : d*z=0 := (mul_eq_zero.mp (show (d*z)*a=0 by linear_combination h0)).resolve_right ha
  linear_combination h1-da*hz

theorem twice_differentiated_constraint (d a da dda z dz ddz : ℝ)
    (ha : a ≠ 0) (h0 : d*a*z=0) (h1 : d*a*dz=0)
    (h2 : d*(dda*z+2*da*dz+a*ddz)=0) : d*a*ddz=0 := by
  have hz : d*z=0 := (mul_eq_zero.mp (show (d*z)*a=0 by linear_combination h0)).resolve_right ha
  have hd : d*dz=0 := (mul_eq_zero.mp (show (d*dz)*a=0 by linear_combination h1)).resolve_right ha
  linear_combination h2-dda*hz-2*da*hd

theorem resolved_jet_mass_rigidity (k m n a da dda x y z dy dz ddz : ℝ)
    (hk : k ≠ 0) (hm : 0 < m) (hn : 0 < n) (ha : a ≠ 0)
    (hy : dy=2*k*x-2*m*a*z) (hz : dz=2*m*a*y)
    (hzz : ddz=2*m*(da*y+a*dy)) (hp : 0 < x^2+y^2+z^2)
    (h0 : (m^2-n^2)*a*z=0)
    (h1 : (m^2-n^2)*(da*z+a*dz)=0)
    (h2 : (m^2-n^2)*(dda*z+2*da*dz+a*ddz)=0) : m=n := by
  have hd := differentiated_constraint (m^2-n^2) a da z dz ha h0 h1
  have hdd := twice_differentiated_constraint (m^2-n^2) a da dda z dz ddz ha h0 hd h2
  exact mass_from_longitudinal_two_jet m n a z dz ddz hm hn ha
    (longitudinal_two_jet_observable k m a da x y z dy dz ddz hk hm.ne' ha hy hz hzz hp) h0 hd hdd

theorem total_energy_work_difference (a k U V dU dV P Q z q E dE : ℝ)
    (hE : E=U+k*z+a*P) (hF : E=V+k*q+a*Q)
    (hD : dE=dU+P) (hG : dE=dV+Q) :
    k*(z-q)=V-U+a*(dU-dV) := by
  linear_combination hF-hE-a*(hG-hD)

theorem vacuum_work_identity (U dU m a : ℝ) (h : U*dU=m^2*a) :
    U*(U-a*dU)=U^2-m^2*a^2 := by
  linear_combination -a*h

theorem vacuum_residual (U dU m a k : ℝ) (h : U*dU=m^2*a)
    (hs : U^2=k^2+m^2*a^2) : U*(U-a*dU)=k^2 := by
  linear_combination hs-a*h

theorem total_energy_residual (E dE U dU k z a P : ℝ)
    (hE : E=U+k*z+a*P) (hD : dE=dU+P) :
    E-a*dE=U-a*dU+k*z := by
  linear_combination hE-a*hD

theorem residual_mass_rigidity (U V dU dV m n a k z : ℝ)
    (hk : k ≠ 0) (ha : a ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hU : U^2=k^2+m^2*a^2) (hV : V^2=k^2+n^2*a^2)
    (hdU : U*dU=m^2*a) (hdV : V*dV=n^2*a)
    (h : U-a*dU+k*z=V-a*dV+k*z) : m=n := by
  have hR : U-a*dU=V-a*dV := by linarith
  have hu := vacuum_residual U dU m a k hdU hU
  have hv := vacuum_residual V dV n a k hdV hV
  rw [← hR] at hv
  have hr : U-a*dU ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hu
    exact (pow_ne_zero 2 hk) hu.symm
  have huv : U=V := mul_right_cancel₀ hr (hu.trans hv.symm)
  exact GRFP.DynamicClosure.vacuum_energy_mass_rigidity k a m n U V ha hm hn hU hV huv

end GRFP.ChannelClosure

#print axioms GRFP.ChannelClosure.longitudinal_second_jet
#print axioms GRFP.ChannelClosure.longitudinal_two_jet_observable
#print axioms GRFP.ChannelClosure.mass_from_longitudinal_two_jet
#print axioms GRFP.ChannelClosure.differentiated_constraint
#print axioms GRFP.ChannelClosure.twice_differentiated_constraint
#print axioms GRFP.ChannelClosure.resolved_jet_mass_rigidity
#print axioms GRFP.ChannelClosure.total_energy_work_difference
#print axioms GRFP.ChannelClosure.vacuum_work_identity
#print axioms GRFP.ChannelClosure.vacuum_residual
#print axioms GRFP.ChannelClosure.total_energy_residual
#print axioms GRFP.ChannelClosure.residual_mass_rigidity

namespace GRFP.JointDynamic

-- The following certificates concern finite resolved modes, not renormalized sums.
theorem energy_square_identity (u k b x y z : ℝ)
    (hu : u^2 = k^2+b^2) :
    (u*x+b)^2+(u*z+k)^2+(u*y)^2+u^2*(1-x^2-y^2-z^2) =
      2*u*(u+k*z+b*x) := by
  linear_combination -hu

theorem energy_nonnegative (u k b x y z : ℝ) (hu : 0 < u)
    (hs : u^2=k^2+b^2) (hp : x^2+y^2+z^2 ≤ 1) :
    0 ≤ u+k*z+b*x := by
  have h := energy_square_identity u k b x y z hs
  have hq : 0 ≤ u^2*(1-x^2-y^2-z^2) := mul_nonneg (sq_nonneg u) (by linarith)
  by_contra hn
  push Not at hn
  have hh := mul_neg_of_pos_of_neg hu hn
  nlinarith [sq_nonneg (u*x+b), sq_nonneg (u*z+k), sq_nonneg (u*y)]

theorem zero_energy_alignment (u k b x y z : ℝ) (hu : 0 < u)
    (hs : u^2=k^2+b^2) (hp : x^2+y^2+z^2 ≤ 1)
    (he : u+k*z+b*x=0) : u*x+b=0 ∧ u*z+k=0 ∧ y=0 := by
  have h := energy_square_identity u k b x y z hs
  rw [he, mul_zero] at h
  have hq : 0 ≤ u^2*(1-x^2-y^2-z^2) := mul_nonneg (sq_nonneg u) (by linarith)
  have hx : (u*x+b)^2=0 := by nlinarith [sq_nonneg (u*x+b), sq_nonneg (u*z+k), sq_nonneg (u*y)]
  have hz : (u*z+k)^2=0 := by nlinarith [sq_nonneg (u*x+b), sq_nonneg (u*z+k), sq_nonneg (u*y)]
  have hy : (u*y)^2=0 := by nlinarith [sq_nonneg (u*x+b), sq_nonneg (u*z+k), sq_nonneg (u*y)]
  have hx0 : u*x+b=0 := by nlinarith
  have hz0 : u*z+k=0 := by nlinarith
  have hy0 : u*y=0 := by nlinarith
  exact ⟨hx0, hz0, (mul_eq_zero.mp hy0).resolve_left hu.ne'⟩

theorem zero_energy_motion_obstruction (u k m a du da x dx : ℝ)
    (_hu : 0 < u) (hk : k ≠ 0) (hm : m ≠ 0)
    (hs : u^2=k^2+m^2*a^2) (hd : u*du=m^2*a*da)
    (hx : u*x+m*a=0) (hxd : du*x+u*dx+m*da=0)
    (hdx : dx=0) : da=0 := by
  rw [hdx, mul_zero, add_zero] at hxd
  have h : m*da*k^2=0 := by
    linear_combination u^2*hxd-u*du*hx+m*a*hd-m*da*hs
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hk))).resolve_left hm

theorem vacuum_residual_order (u v k : ℝ) (hu : 0 < u) (hv : u < v)
    (hk : k ≠ 0) : k^2/v < k^2/u := by
  have hp : 0 < k^2 := sq_pos_of_ne_zero hk
  exact div_lt_div_of_pos_left hp hu hv

theorem compensation_sign (u v k z q : ℝ) (hu : 0 < u) (hv : u < v)
    (hk : 0 < k) (h : k^2/u+k*z=k^2/v+k*q) : z < q := by
  have hr := vacuum_residual_order u v k hu hv hk.ne'
  by_contra hn
  push Not at hn
  have hh := mul_nonneg hk.le (sub_nonneg.mpr hn)
  linarith

theorem pair_no_compensation (p q r s : ℝ) (hp : p ≤ r) (hq : q ≤ s)
    (h : p+q=r+s) : p=r ∧ q=s := by
  constructor <;> linarith

theorem finite_no_compensation {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  have hz : ∑ j ∈ s, (g j-f j)=0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  have hn : ∀ j ∈ s, 0 ≤ g j-f j := fun j hj => sub_nonneg.mpr (h j hj)
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i hi
  linarith

theorem constant_scale_zero_energy_counterexample :
    ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧ 5+3*z+4*x=0 := by
  exact ⟨-4/5, 0, -3/5, by norm_num, by norm_num⟩

theorem distinct_mass_zero_energy_counterexample :
    ∃ x z p q : ℝ, x^2+z^2=1 ∧ p^2+q^2=1 ∧
      5+3*z+4*x=0 ∧ 15/4+3*q+(9/4)*p=0 := by
  exact ⟨-4/5,-3/5,-3/5,-4/5,by norm_num,by norm_num,by norm_num,by norm_num⟩

end GRFP.JointDynamic
#print axioms GRFP.JointDynamic.energy_square_identity
#print axioms GRFP.JointDynamic.energy_nonnegative
#print axioms GRFP.JointDynamic.zero_energy_alignment
#print axioms GRFP.JointDynamic.zero_energy_motion_obstruction
#print axioms GRFP.JointDynamic.vacuum_residual_order
#print axioms GRFP.JointDynamic.compensation_sign
#print axioms GRFP.JointDynamic.pair_no_compensation
#print axioms GRFP.JointDynamic.finite_no_compensation
#print axioms GRFP.JointDynamic.constant_scale_zero_energy_counterexample
#print axioms GRFP.JointDynamic.distinct_mass_zero_energy_counterexample

namespace GRFP.DynamicSpectral

-- Bang jets in conformal time: a=0, a'=c, k>0.
-- p=m^2, t=m*Y, z=Z, d=a'''. W=m^2*a/U+m*X.
-- Jet identities are explicit hypotheses, not a formal differentiation theorem.
theorem eliminate_transverse_jet (k c d z p t w1 w3 : ℝ)
    (_hk : k ≠ 0)
    (h1 : k*w1=p*c-2*k^2*t)
    (h3 : k^3*w3=p*d*k^2-3*p^2*c^3+8*k^6*t+4*k^4*p*c*z) :
    k^3*w3+4*k^5*w1=p*(d*k^2+4*k^4*c*(1+z))-3*p^2*c^3 := by
  linear_combination h3+4*k^4*h1

theorem jet_collision_factor (A B p q : ℝ)
    (h : A*p-B*p^2=A*q-B*q^2) :
    (p-q)*(A-B*(p+q))=0 := by
  linear_combination h

theorem jet_mass_rigidity (A B p q : ℝ)
    (h : A*p-B*p^2=A*q-B*q^2)
    (hn : A ≠ B*(p+q)) : p=q := by
  have hf := jet_collision_factor A B p q h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hn))

theorem jet_mass_rigidity_above (A B p q L : ℝ)
    (hB : 0 < B) (hp : L ≤ p) (hq : L ≤ q) (hA : A < 2*B*L)
    (h : A*p-B*p^2=A*q-B*q^2) : p=q := by
  apply jet_mass_rigidity A B p q h
  intro he
  have hb := mul_nonneg hB.le (show 0 ≤ p+q-2*L by linarith)
  nlinarith

theorem positive_mass_from_square (m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : m^2=n^2) : m=n := by
  have hf : (m-n)*(m+n)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt (add_pos hm hn)))

theorem bang_jet_joint_rigidity (k c d z m n t s w1 w3 : ℝ)
    (hk : k ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (h1 : k*w1=m^2*c-2*k^2*t)
    (h2 : k*w1=n^2*c-2*k^2*s)
    (h3 : k^3*w3=m^2*d*k^2-3*(m^2)^2*c^3+8*k^6*t+4*k^4*m^2*c*z)
    (h4 : k^3*w3=n^2*d*k^2-3*(n^2)^2*c^3+8*k^6*s+4*k^4*n^2*c*z)
    (hsep : d*k^2+4*k^4*c*(1+z) ≠ 3*c^3*(m^2+n^2)) : m=n := by
  have ha := eliminate_transverse_jet k c d z (m^2) t w1 w3 hk h1 h3
  have hb := eliminate_transverse_jet k c d z (n^2) s w1 w3 hk h2 h4
  apply positive_mass_from_square m n hm hn
  apply jet_mass_rigidity (d*k^2+4*k^4*c*(1+z)) (3*c^3) _ _ _ hsep
  linear_combination hb-ha

theorem transverse_reconstruction (k c p t s w : ℝ) (hk : k ≠ 0)
    (h1 : k*w=p*c-2*k^2*t) (h2 : k*w=p*c-2*k^2*s) : t=s := by
  have hf : k^2*(t-s)=0 := by linear_combination (h1-h2)/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (pow_ne_zero 2 hk))

-- At zero momentum the aligned state is stationary for arbitrary positive scale.
theorem zero_momentum_dark_mode (m a : ℝ) :
    (m*a)+(0:ℝ)*0+(m*a)*(-1)=0 ∧
    -2*(0:ℝ)*0=0 ∧ 2*((0:ℝ)*(-1)-m*a*0)=0 ∧ 2*m*a*0=0 := by
  constructor
  · ring
  · norm_num

theorem zero_momentum_distinct_masses (a : ℝ) :
    ∃ m n : ℝ, 0 < m ∧ m < n ∧ m*a+m*a*(-1)=0 ∧ n*a+n*a*(-1)=0 := by
  refine ⟨1,2,by norm_num,by norm_num,?_,?_⟩
  · ring
  · ring

-- Exact cancellation of two opposite Bloch vectors, independent of time.
theorem opposite_state_energy (u k b x z : ℝ) :
    (u+k*z+b*x)+(u+k*(-z)+b*(-x))=2*u := by ring

theorem opposite_state_work (v m x : ℝ) : (v+m*x)+(v+m*(-x))=2*v := by ring

theorem opposite_state_dynamics (k b x y z : ℝ) :
    -2*k*(-y) = -(-2*k*y) ∧
    2*(k*(-x)-b*(-z)) = -(2*(k*x-b*z)) ∧
    2*b*(-y) = -(2*b*y) := by
  constructor
  · ring
  · constructor <;> ring

-- Equal positive momentum and equal weights: two state-cancelled modes.
-- The first two even vacuum jets determine the squared masses as a multiset.
theorem two_vacuum_jet_rigidity (p q r s : ℝ)
    (h1 : p+q=r+s) (h2 : p^2+q^2=r^2+s^2) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  have hp : p*q=r*s := by
    nlinarith [congrArg (fun x : ℝ => x^2) h1]
  have hf : (p-r)*(p-s)=0 := by linear_combination p*h1-hp
  rcases mul_eq_zero.mp hf with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

end GRFP.DynamicSpectral
#print axioms GRFP.DynamicSpectral.eliminate_transverse_jet
#print axioms GRFP.DynamicSpectral.jet_collision_factor
#print axioms GRFP.DynamicSpectral.jet_mass_rigidity
#print axioms GRFP.DynamicSpectral.jet_mass_rigidity_above
#print axioms GRFP.DynamicSpectral.positive_mass_from_square
#print axioms GRFP.DynamicSpectral.bang_jet_joint_rigidity
#print axioms GRFP.DynamicSpectral.transverse_reconstruction
#print axioms GRFP.DynamicSpectral.zero_momentum_dark_mode
#print axioms GRFP.DynamicSpectral.zero_momentum_distinct_masses
#print axioms GRFP.DynamicSpectral.opposite_state_energy
#print axioms GRFP.DynamicSpectral.opposite_state_work
#print axioms GRFP.DynamicSpectral.opposite_state_dynamics
#print axioms GRFP.DynamicSpectral.two_vacuum_jet_rigidity

/- Fifth-order work-jet closure. All jet equations are explicit hypotheses.
   W denotes dE/da, not E-a*dE/da. -/
namespace GRFP.FifthJet

theorem energy_bang_channel (k z v : ℝ) (hk : k ≠ 0)
    (h : k*(1+z)=k*(1+v)) : z=v := by
  have hf : k*(z-v)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hk)

theorem fifth_elimination (k c d e z p t w1 w3 w5 : ℝ)
    (h1 : k*w1=p*c-2*k^2*t)
    (h5 : k^5*w5+4*k^7*w3=p*e*k^4-30*p^2*c^2*d*k^2+
      45*p^3*c^5+4*k^6*p*d*(1+z)-12*p^2*c^3*k^4+24*k^6*p*c^2*t) :
    k^5*w5+4*k^7*w3=p*(e*k^4+4*k^6*d*(1+z)-12*k^5*c^2*w1)-
      30*p^2*c^2*d*k^2+45*p^3*c^5 := by
  linear_combination h5+12*k^4*p*c^2*h1

theorem cubic_collision (A B C p q : ℝ)
    (h : A*p-B*p^2+C*p^3=A*q-B*q^2+C*q^3) :
    (p-q)*(A-B*(p+q)+C*(p^2+p*q+q^2))=0 := by
  linear_combination h

theorem joint_collision (A B D F H p q : ℝ)
    (h2 : A*p-B*p^2=A*q-B*q^2)
    (h3 : D*p-F*p^2+H*p^3=D*q-F*q^2+H*q^3)
    (hne : p ≠ q) :
    A=B*(p+q) ∧ D-F*(p+q)+H*(p^2+p*q+q^2)=0 := by
  have h := GRFP.DynamicSpectral.jet_collision_factor A B p q h2
  have g := cubic_collision D F H p q h3
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)),
    (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr hne)⟩

theorem joint_rigidity (A B D F H p q : ℝ)
    (h2 : A*p-B*p^2=A*q-B*q^2)
    (h3 : D*p-F*p^2+H*p^3=D*q-F*q^2+H*q^3)
    (hsep : D-F*(p+q)+H*(p^2+p*q+q^2) ≠ 0) : p=q := by
  by_contra hn
  exact hsep (joint_collision A B D F H p q h2 h3 hn).2

theorem positive_cubic_rigidity (D H p q : ℝ)
    (hd : 0 ≤ D) (hh : 0 < H) (hp : 0 < p) (hq : 0 < q)
    (h : D*p+H*p^3=D*q+H*q^3) : p=q := by
  have hf := cubic_collision D 0 H p q (by simpa using h)
  have hs : 0 < p^2+p*q+q^2 := by
    nlinarith [mul_pos hp hq, sq_nonneg p, sq_nonneg q]
  have ht : 0 < D-0*(p+q)+H*(p^2+p*q+q^2) := by
    simpa using add_pos_of_nonneg_of_pos hd (mul_pos hh hs)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt ht))

theorem collision_product (A B D F H p q : ℝ)
    (h2 : A*p-B*p^2=A*q-B*q^2)
    (h3 : D*p-F*p^2+H*p^3=D*q-F*q^2+H*q^3)
    (hne : p ≠ q) :
    H*(p*q)=D-F*(p+q)+H*(p+q)^2 := by
  have h := (joint_collision A B D F H p q h2 h3 hne).2
  linear_combination -h

theorem collision_sum_unique (A B p q r s : ℝ) (hb : B ≠ 0)
    (h1 : A=B*(p+q)) (h2 : A=B*(r+s)) : p+q=r+s := by
  have hf : B*((p+q)-(r+s))=0 := by linear_combination h2-h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hb)

end GRFP.FifthJet
#print axioms GRFP.FifthJet.energy_bang_channel
#print axioms GRFP.FifthJet.fifth_elimination
#print axioms GRFP.FifthJet.cubic_collision
#print axioms GRFP.FifthJet.joint_collision
#print axioms GRFP.FifthJet.joint_rigidity
#print axioms GRFP.FifthJet.positive_cubic_rigidity
#print axioms GRFP.FifthJet.collision_product
#print axioms GRFP.FifthJet.collision_sum_unique

/- Physical jet closure: differentiation of the Bloch RHS and exact
   coefficient recurrence for odd scale jets. No global state selection assumed. -/
namespace GRFP.PhysicalJet

open GRFP.DynamicSpectral

theorem bloch_second_derivative (x z a : ℝ → ℝ) (k m t dx dz da : ℝ)
    (hx : HasDerivAt x dx t) (hz : HasDerivAt z dz t)
    (ha : HasDerivAt a da t) :
    HasDerivAt (fun s => -4*k^2*x s+4*k*m*(a s*z s))
      (-4*k^2*dx+4*k*m*(da*z t+a t*dz)) t := by
  exact (hx.const_mul (-4*k^2)).add ((ha.mul hz).const_mul (4*k*m))

theorem bang_third_bloch (x z a : ℝ → ℝ) (k m c dx dz : ℝ)
    (hx : HasDerivAt x dx 0) (hz : HasDerivAt z dz 0)
    (ha : HasDerivAt a c 0) (h0 : a 0=0) :
    HasDerivAt (fun s => -4*k^2*x s+4*k*m*(a s*z s))
      (-4*k^2*dx+4*k*m*c*z 0) 0 := by
  have h := bloch_second_derivative x z a k m 0 dx dz c hx hz ha
  simpa only [h0, zero_mul, add_zero, mul_assoc] using h

-- Derivative recurrence at a=0 for x'=-2ky, z'=2ma y.
theorem third_state_jet (k m c z y x1 x3 : ℝ)
    (h1 : x1 = -2*k*y) (h3 : x3 = -4*k^2*x1+4*k*m*c*z) :
    m*x3=8*k^3*(m*y)+4*k*m^2*c*z := by
  rw [h3,h1]
  ring

theorem fifth_state_jet (k m c d z y z2 x3 x5 : ℝ)
    (hz : z2=2*m*c*y)
    (hx : x5 = -4*k^2*x3+4*k*m*(d*z+3*c*z2)) :
    m*x5+4*k^2*(m*x3)=4*k*m^2*d*z+24*k*m^3*c^2*y := by
  rw [hx,hz]
  ring

-- The vacuum work is p*a/U. Its odd Taylor coefficients are fixed
-- by the squared identity U^2=k^2+p*a^2, with U(0)=k>0.
theorem vacuum_first_jet (k p c v1 : ℝ) (hk : 0 < k)
    (h : k*v1=p*c) : v1=p*c/k := by
  apply (eq_div_iff (ne_of_gt hk)).2
  linarith [mul_comm k v1]

theorem vacuum_third_jet (k p c d v1 v3 u2 : ℝ)
    (h1 : k*v1=p*c) (hu : k*u2=p*c^2)
    (h3 : k*v3+3*u2*v1=p*d) :
    k^3*v3=p*d*k^2-3*p^2*c^3 := by
  linear_combination k^2*h3-3*k*u2*h1-3*p*c*hu

theorem vacuum_fifth_jet (k p c d e v1 v3 v5 u2 u4 : ℝ)
    (h1 : k*v1=p*c) (hu : k*u2=p*c^2)
    (h3 : k^3*v3=p*d*k^2-3*p^2*c^3)
    (hu4 : k^3*u4=4*p*c*d*k^2-3*p^2*c^4)
    (h5 : k*v5+10*u2*v3+5*u4*v1=p*e) :
    k^5*v5=p*e*k^4-30*p^2*c^2*d*k^2+45*p^3*c^5 := by
  linear_combination k^4*h5-10*k*u2*h3-10*(p*d*k^2-3*p^2*c^3)*hu-5*k*v1*hu4-5*(4*p*c*d*k^2-3*p^2*c^4)*h1

-- A pure aligned bang state has no transverse compensation.
theorem aligned_bang_transverse (x y z : ℝ)
    (h : x^2+y^2+z^2 ≤ 1) (hz : z = -1) : x=0 ∧ y=0 := by
  rw [hz] at h
  have hx : x*x=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
  have hy : y*y=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
  exact ⟨(mul_eq_zero.mp hx).elim id id,(mul_eq_zero.mp hy).elim id id⟩

theorem aligned_bang_mass_rigidity (k c m n y v w : ℝ)
    (hc : c ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hy : y=0) (hv : v=0)
    (h1 : k*w=m^2*c-2*k^2*(m*y))
    (h2 : k*w=n^2*c-2*k^2*(n*v)) : m=n := by
  rw [hy] at h1
  rw [hv] at h2
  have hf : c*(m^2-n^2)=0 := by linear_combination h2-h1
  exact positive_mass_from_square m n hm hn (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hc))

-- In the aligned sector, nonpositive geometric cubic jet excludes
-- the quadratic collision without assuming a separation inequality.
theorem aligned_collision_excluded (k c d p q : ℝ)
    (hc : 0 < c) (hd : d ≤ 0) (hp : 0 < p) (hq : 0 < q)
    (h : (d*k^2)*p-3*c^3*p^2=(d*k^2)*q-3*c^3*q^2) : p=q := by
  apply jet_mass_rigidity (d*k^2) (3*c^3) p q h
  intro he
  have hl := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg k)
  have hr := mul_pos (mul_pos (by norm_num : (0:ℝ)<3) (pow_pos hc 3)) (add_pos hp hq)
  linarith

-- For an odd radiation/quartic scale jet, a''=-2*l*a^3 gives d=0.
-- The first nonzero geometric correction is e=-12*l*c^3.
theorem quartic_scale_fifth_jet (l c e : ℝ)
    (h : e = -2*l*(6*c^3)) : e = -12*l*c^3 := by
  rw [h]
  ring

end GRFP.PhysicalJet
#print axioms GRFP.PhysicalJet.bloch_second_derivative
#print axioms GRFP.PhysicalJet.bang_third_bloch
#print axioms GRFP.PhysicalJet.third_state_jet
#print axioms GRFP.PhysicalJet.fifth_state_jet
#print axioms GRFP.PhysicalJet.vacuum_first_jet
#print axioms GRFP.PhysicalJet.vacuum_third_jet
#print axioms GRFP.PhysicalJet.vacuum_fifth_jet
#print axioms GRFP.PhysicalJet.aligned_bang_transverse
#print axioms GRFP.PhysicalJet.aligned_bang_mass_rigidity
#print axioms GRFP.PhysicalJet.aligned_collision_excluded
#print axioms GRFP.PhysicalJet.quartic_scale_fifth_jet

namespace GRFP.StateClosure

-- Positivity alone does not select the bang vacuum, even for pure states.
theorem pure_non_aligned : ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧ z ≠ -1 := by
  exact ⟨0,1,0,by norm_num,by norm_num⟩

-- The maximally mixed state solves the actual Bloch ODE on every geometry.
theorem mixed_global_solution (a : ℝ → ℝ) (k m t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0:ℝ)) (-2*k*0) t ∧
    HasDerivAt (fun _ : ℝ => (0:ℝ)) (2*(k*0-m*a t*0)) t ∧
    HasDerivAt (fun _ : ℝ => (0:ℝ)) (2*m*a t*0) t := by
  simpa using And.intro (hasDerivAt_const t (0:ℝ))
    (And.intro (hasDerivAt_const t (0:ℝ)) (hasDerivAt_const t (0:ℝ)))

-- A positive bang energy budget is necessary for any nonaligned mode.
theorem bang_energy_nonnegative (k x y z : ℝ) (hk : 0 < k)
    (h : x^2+y^2+z^2 ≤ 1) : 0 ≤ k*(1+z) := by
  have hz : -1 ≤ z := by
    by_contra hn
    have hh : 0 < (-1-z)*(1-z) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg x,sq_nonneg y]
  exact mul_nonneg hk.le (by linarith)

theorem bang_zero_energy_alignment (k x y z : ℝ) (hk : 0 < k)
    (h : x^2+y^2+z^2 ≤ 1) (he : k*(1+z)=0) :
    x=0 ∧ y=0 ∧ z = -1 := by
  have hz : z = -1 := by
    have hh := (mul_eq_zero.mp he).resolve_left (ne_of_gt hk)
    linarith
  obtain ⟨hx,hy⟩ := GRFP.PhysicalJet.aligned_bang_transverse x y z h hz
  exact ⟨hx,hy,hz⟩

-- Two positive weighted modes cannot cancel their bang excitation energy.
theorem pair_zero_budget (w v e f : ℝ) (hw : 0<w) (hv : 0<v)
    (he : 0≤e) (hf : 0≤f) (h : w*e+v*f=0) : e=0 ∧ f=0 := by
  have hwe := mul_nonneg hw.le he
  have hvf := mul_nonneg hv.le hf
  have h1 : w*e=0 := by linarith
  have h2 : v*f=0 := by linarith
  exact ⟨(mul_eq_zero.mp h1).resolve_left (ne_of_gt hw),
    (mul_eq_zero.mp h2).resolve_left (ne_of_gt hv)⟩

-- Explicit first-jet collision at equal k=c=1 and equal bang energy z=0.
-- m=1, n=2, Y=0 and Y=3/4. Both states lie in the Bloch ball.
theorem positive_budget_jet_collision :
    ∃ m n y v : ℝ, (0 < m) ∧ (m < n) ∧ (y^2 ≤ 1) ∧ (v^2 ≤ 1) ∧
      m^2-2*m*y=n^2-2*n*v := by
  exact ⟨1,2,0,3/4,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

-- Actual differentiation of the longitudinal equation at the bang.
theorem longitudinal_second_jet (a y : ℝ → ℝ) (m c dy : ℝ)
    (ha : HasDerivAt a c 0) (hy : HasDerivAt y dy 0) (h0 : a 0=0) :
    HasDerivAt (fun t => 2*m*(a t*y t)) (2*m*(c*y 0)) 0 := by
  have h := (ha.mul hy).const_mul (2*m)
  rw [h0] at h
  convert h using 1; ring

-- Conservation of Bloch norm from the actual differential equations.
theorem norm_derivative_zero (x y z : ℝ → ℝ) (k b t : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hy : HasDerivAt y (2*(k*x t-b*z t)) t)
    (hz : HasDerivAt z (2*b*y t) t) :
    HasDerivAt (fun s => x s*x s+y s*y s+z s*z s) 0 t := by
  have h := ((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)
  convert h using 1; ring

end GRFP.StateClosure
#print axioms GRFP.StateClosure.pure_non_aligned
#print axioms GRFP.StateClosure.mixed_global_solution
#print axioms GRFP.StateClosure.bang_energy_nonnegative
#print axioms GRFP.StateClosure.bang_zero_energy_alignment
#print axioms GRFP.StateClosure.pair_zero_budget
#print axioms GRFP.StateClosure.positive_budget_jet_collision
#print axioms GRFP.StateClosure.longitudinal_second_jet
#print axioms GRFP.StateClosure.norm_derivative_zero

namespace GRFP.BudgetRigidity

-- Quantitative state compensation bound directly from the Bloch ball.
theorem transverse_budget_bound (x y z : ℝ)
    (h : x^2+y^2+z^2 ≤ 1) : y^2 ≤ 2*(1+z) := by
  nlinarith [sq_nonneg x, sq_nonneg (z+1)]

-- Equal first work jets require a minimum transverse budget.
theorem collision_budget_bound (m n k c y v z q : ℝ)
    (hy : y^2 ≤ 2*(1+z)) (hv : v^2 ≤ 2*(1+q))
    (h : m^2*c-2*k^2*m*y=n^2*c-2*k^2*n*v) :
    ((m^2-n^2)*c)^2 ≤ 16*k^4*(m^2*(1+z)+n^2*(1+q)) := by
  have he : (m^2-n^2)*c=2*k^2*(m*y-n*v) := by linear_combination h
  have h1 := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hy)
  have h2 := mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hv)
  have h3 : (m*y-n*v)^2 ≤ 4*(m^2*(1+z)+n^2*(1+q)) := by
    nlinarith [sq_nonneg (m*y+n*v)]
  have h4 := mul_nonneg (sq_nonneg (2*k^2)) (sub_nonneg.mpr h3)
  rw [he]
  nlinarith only [h4]

-- General transverse state, not just the aligned state.
theorem full_energy_work_derivative (a u x z : ℝ → ℝ) (m k t c du y : ℝ)
    (ha : HasDerivAt a c t) (hu : HasDerivAt u du t)
    (hx : HasDerivAt x (-2*k*y) t)
    (hz : HasDerivAt z (2*m*a t*y) t) :
    HasDerivAt (fun s => u s+k*z s+m*(a s*x s)) (du+m*c*x t) t := by
  have h := (hu.add (hz.const_mul k)).add ((ha.mul hx).const_mul m)
  convert h using 1; ring

end GRFP.BudgetRigidity
#print axioms GRFP.BudgetRigidity.transverse_budget_bound
#print axioms GRFP.BudgetRigidity.collision_budget_bound
#print axioms GRFP.BudgetRigidity.full_energy_work_derivative

namespace GRFP.MainClosure

-- Energy at the bang determines the longitudinal component, not the transverse one.
theorem energy_recovers_z (k z q : ℝ) (hk : k ≠ 0)
    (h : k*(1+z)=k*(1+q)) : z=q := by
  have hh : k*(z-q)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk)

-- Radiation is a nuisance parameter: equal geometry need not fix excitation.
theorem radiation_budget_fibre (C e f : ℝ) (_hC : 0≤C) (_he : 0≤e)
    (_hf : 0≤f) (h : f≤C+e) :
    ∃ D : ℝ, 0≤D ∧ C+e=D+f := by
  exact ⟨C+e-f, sub_nonneg.mpr h, by ring⟩

-- If radiation is independently fixed at the entire geometric budget,
-- positivity forces both excitations to vanish.
theorem fixed_radiation_alignment (C G w v k l x y z X Y Z : ℝ)
    (hw : 0<w) (hv : 0<v) (hk : 0<k) (hl : 0<l)
    (hb : x^2+y^2+z^2≤1) (hB : X^2+Y^2+Z^2≤1)
    (hG : G=C) (h : G=C+w*(k*(1+z))+v*(l*(1+Z))) :
    (x=0 ∧ y=0 ∧ z = -1) ∧ (X=0 ∧ Y=0 ∧ Z = -1) := by
  have he : 0≤k*(1+z) := by
    apply mul_nonneg hk.le
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z+1)]
  have hf : 0≤l*(1+Z) := by
    apply mul_nonneg hl.le
    nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg (Z+1)]
  have hh : w*(k*(1+z))+v*(l*(1+Z))=0 := by linarith
  obtain ⟨h1,h2⟩ := GRFP.StateClosure.pair_zero_budget w v _ _ hw hv he hf hh
  exact ⟨GRFP.StateClosure.bang_zero_energy_alignment k x y z hk hb h1,
    GRFP.StateClosure.bang_zero_energy_alignment l X Y Z hl hB h2⟩

-- Exact local inverse: energy and work determine the two visible components
-- for a proposed mass. The Bloch ball then imposes a necessary ellipse.
theorem energy_work_inverse (m k a u x z E W : ℝ)
    (hu : u ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0)
    (hs : u^2=k^2+m^2*a^2)
    (he : E=u+k*z+m*a*x) (hw : u*W=m^2*a+u*m*x) :
    x=(u*W-m^2*a)/(u*m) ∧ z=(u*(E-a*W)-k^2)/(u*k) := by
  constructor
  · apply (eq_div_iff (mul_ne_zero hu hm)).2
    linear_combination -hw
  · apply (eq_div_iff (mul_ne_zero hu hk)).2
    linear_combination -u*he+a*hw-hs

-- At a nonstationary point the work is fixed by the energy derivative.
theorem work_from_geometry (c W V d : ℝ) (hc : c ≠ 0)
    (h : d=c*W) (h' : d=c*V) : W=V := by
  have hh : c*(W-V)=0 := by linear_combination h'-h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)

-- A sharp first-jet feasibility test, including the unobserved component X.
theorem exact_bang_feasibility (m k c z J : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) :
    (∃ x y : ℝ, x^2+y^2+z^2≤1 ∧ J=m^2*c-2*k^2*m*y) ↔
    (m^2*c-J)^2+(2*k^2*m)^2*z^2≤(2*k^2*m)^2 := by
  have hd : 2*k^2*m ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) hm
  constructor
  · rintro ⟨x,y,hb,hj⟩
    have h : m^2*c-J=2*k^2*m*y := by linear_combination -hj
    rw [h]
    have hh := mul_nonneg (sq_nonneg (2*k^2*m)) (show 0≤1-y^2-z^2 by nlinarith [sq_nonneg x])
    nlinarith only [hh]
  · intro h
    let y := (m^2*c-J)/(2*k^2*m)
    have hy : y*(2*k^2*m)=m^2*c-J := div_mul_cancel₀ _ hd
    have hsq : (m^2*c-J)^2=y^2*(2*k^2*m)^2 := by rw [← hy]; ring
    rw [hsq] at h
    have hh : (2*k^2*m)^2*(y^2+z^2-1)≤0 := by nlinarith only [h]
    have hp : 0<(2*k^2*m)^2 := sq_pos_of_ne_zero hd
    have hb : y^2+z^2-1≤0 := nonpos_of_mul_nonpos_right hh hp
    refine ⟨0,y,?_,?_⟩
    · nlinarith
    · linear_combination hy

end GRFP.MainClosure
#print axioms GRFP.MainClosure.energy_recovers_z
#print axioms GRFP.MainClosure.radiation_budget_fibre
#print axioms GRFP.MainClosure.fixed_radiation_alignment
#print axioms GRFP.MainClosure.energy_work_inverse
#print axioms GRFP.MainClosure.work_from_geometry
#print axioms GRFP.MainClosure.exact_bang_feasibility

namespace GRFP.MainClosure

-- A genuine collision of the first and third jet equations on a prescribed
-- geometry (k=c=1, a'''=11). Not a self-consistent cosmological solution.
theorem third_jet_collision :
    ∃ m n y v d : ℝ, (0 < m) ∧ (m < n) ∧ (y^2≤1) ∧ (v^2≤1) ∧
      (m^2-2*m*y=n^2-2*n*v) ∧
      (m^2*d-3*m^4+8*m*y=n^2*d-3*n^4+8*n*v) := by
  exact ⟨1,2,0,3/4,11,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

-- In the flat negative-Lambda radiation geometry the cubic jet is zero.
-- More generally d≤0 and sufficiently large masses rule out third-jet
-- collisions, even for nonaligned states.
theorem geometric_third_jet_exclusion (k c d z p q : ℝ)
    (hc : 0<c) (hd : d≤0) (hz : z≤1)
    (hp : 8*k^4 < 3*c^2*(p+q))
    (h : p*(d*k^2+4*k^4*c*(1+z))-3*c^3*p^2 =
         q*(d*k^2+4*k^4*c*(1+z))-3*c^3*q^2) : p=q := by
  apply GRFP.DynamicSpectral.jet_mass_rigidity (d*k^2+4*k^4*c*(1+z)) (3*c^3) p q
  · nlinarith only [h]
  · intro he
    have h1 := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg k)
    have h2 := mul_nonneg (show 0≤4*k^4*c by positivity) (show 0≤1-z by linarith)
    have h3 := mul_pos hc (sub_pos.mpr hp)
    nlinarith only [he,h1,h2,h3]

-- A finite positive weighted energy budget bounds every individual mode.
theorem individual_budget (w e R B : ℝ) (hw : 0<w) (hR : 0≤R)
    (h : w*e+R=B) : e≤B/w := by
  apply (le_div_iff₀ hw).2
  nlinarith only [h,hR]

end GRFP.MainClosure
#print axioms GRFP.MainClosure.third_jet_collision
#print axioms GRFP.MainClosure.geometric_third_jet_exclusion
#print axioms GRFP.MainClosure.individual_budget

namespace GRFP.GlobalAttack
open scoped BigOperators

-- A finite positive energy budget cannot hide a negative contribution.
theorem finite_zero_budget {ι : Type*} (S : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ S, 0 ≤ e i) (h : ∑ i ∈ S, e i = 0) :
    ∀ i ∈ S, e i = 0 := by
  classical
  intro i hi
  have hh := Finset.single_le_sum (f := e) (fun j hj => he j hj) hi
  rw [h] at hh
  exact le_antisymm hh (he i hi)

theorem finite_budget_bound {ι : Type*} (S : Finset ι) (e : ι → ℝ) (B : ℝ)
    (he : ∀ i ∈ S, 0 ≤ e i) (h : ∑ i ∈ S, e i ≤ B) :
    ∀ i ∈ S, e i ≤ B := by
  classical
  intro i hi
  exact le_trans (Finset.single_le_sum (f := e) (fun j hj => he j hj) hi) h

theorem finite_alignment {ι : Type*} (S : Finset ι) (w k x y z : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hk : ∀ i ∈ S, 0 < k i)
    (hb : ∀ i ∈ S, x i^2+y i^2+z i^2 ≤ 1)
    (h : ∑ i ∈ S, w i*(k i*(1+z i)) = 0) :
    ∀ i ∈ S, x i=0 ∧ y i=0 ∧ z i = -1 := by
  have he : ∀ i ∈ S, 0 ≤ w i*(k i*(1+z i)) := by
    intro i hi
    apply mul_nonneg (hw i hi).le
    apply mul_nonneg (hk i hi).le
    nlinarith [hb i hi, sq_nonneg (x i), sq_nonneg (y i), sq_nonneg (z i+1)]
  intro i hi
  have hh := finite_zero_budget S _ he h i hi
  exact GRFP.StateClosure.bang_zero_energy_alignment (k i) (x i) (y i) (z i)
    (hk i hi) (hb i hi) ((mul_eq_zero.mp hh).resolve_left (ne_of_gt (hw i hi)))

-- Same total geometry and independently fixed background imply same total energy.
theorem fixed_background_energy (G C E F : ℝ) (h : G=C+E) (h' : G=C+F) : E=F := by linarith

theorem budget_nonnegative (G C E : ℝ) (he : 0≤E) (h : G=C+E) : C≤G := by linarith

theorem budget_saturation (G C E : ℝ) (h : G=C+E) (hc : G=C) : E=0 := by linarith

theorem background_compensation (C D E F : ℝ) (h : C+E=D+F) : D-C=E-F := by linarith

-- Exact dark-mode obstruction persists for an arbitrary differentiable geometry.
theorem dark_energy_global (a : ℝ → ℝ) (m : ℝ) :
    ∀ t, m*a t+m*a t*(-1)=0 := by intro t; ring

theorem dark_work_global (m : ℝ) : m+m*(-1)=0 := by ring

theorem dark_state_x (t : ℝ) : HasDerivAt (fun _ : ℝ => (-1:ℝ)) 0 t := by
  exact hasDerivAt_const t _

theorem dark_state_y (t : ℝ) : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 t := by
  exact hasDerivAt_const t _

theorem dark_distinct_global (a : ℝ → ℝ) :
    ∃ m n : ℝ, 0 < m ∧ m < n ∧ ∀ t, m*a t+m*a t*(-1)=n*a t+n*a t*(-1) := by
  refine ⟨1,2,by norm_num,by norm_num,?_⟩
  intro t
  ring

-- Resolved work jets in the aligned sector identify each mass.
theorem aligned_mass (m n c J : ℝ) (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0)
    (h : J=m^2*c) (h' : J=n^2*c) : m=n := by
  apply GRFP.DynamicSpectral.positive_mass_from_square m n hm hn
  have hh : (m^2-n^2)*c=0 := by linear_combination h'-h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hc)

theorem resolved_spectrum {ι : Type*} (S : Finset ι) (m n J : ι → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hm : ∀ i ∈ S, 0 < m i) (hn : ∀ i ∈ S, 0 < n i)
    (h : ∀ i ∈ S, J i=m i^2*c) (h' : ∀ i ∈ S, J i=n i^2*c) :
    ∀ i ∈ S, m i=n i := by
  intro i hi
  exact aligned_mass _ _ _ _ (hm i hi) (hn i hi) hc (h i hi) (h' i hi)

-- Aggregate first jets alone cannot identify even two aligned masses.
theorem aggregate_collision : (1:ℝ)^2+8^2=4^2+7^2 := by norm_num

theorem aggregate_collision_distinct : (1:ℝ) ≠ 4 := by norm_num

theorem aggregate_fourth_separation : (1:ℝ)^4+8^4 ≠ 4^4+7^4 := by norm_num

-- With fixed common momentum, aligned third jets separate the fourth moment.
theorem aggregate_third_moment (A B p q r s : ℝ) (hB : B ≠ 0)
    (h : p+q=r+s)
    (hj : A*(p+q)-B*(p^2+q^2)=A*(r+s)-B*(r^2+s^2)) :
    p^2+q^2=r^2+s^2 := by
  have hh : B*(p^2+q^2-(r^2+s^2))=0 := by linear_combination A*h-hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hB)

theorem aggregate_two_mass_rigidity (A B p q r s : ℝ) (hB : B ≠ 0)
    (h : p+q=r+s)
    (hj : A*(p+q)-B*(p^2+q^2)=A*(r+s)-B*(r^2+s^2)) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  exact GRFP.DynamicSpectral.two_vacuum_jet_rigidity p q r s h
    (aggregate_third_moment A B p q r s hB h hj)

-- Distinct momenta introduce independent nuisance weights.
theorem weighted_collision : (1:ℝ)*1+2*4=1*5+2*2 := by norm_num

theorem weighted_unweighted_difference : (1:ℝ)+4 ≠ 5+2 := by norm_num

-- Exact compensation requires the excitation budget to be large enough.
theorem budget_excludes_collision (D B L : ℝ) (h : D≤L*B) (hs : L*B<D) : False := by linarith

theorem budget_lower_bound (D B L : ℝ) (hL : 0<L) (h : D≤L*B) : D/L≤B := by
  apply (div_le_iff₀ hL).2
  nlinarith only [h]

-- A free background defeats inference from a single total budget, even with positive energies.
theorem positive_background_collision : ∃ C D E F : ℝ,
    0 < C ∧ 0 < D ∧ 0 < E ∧ 0 < F ∧ E ≠ F ∧ C+E=D+F := by
  exact ⟨3,2,1,2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

end GRFP.GlobalAttack

#print axioms GRFP.GlobalAttack.finite_zero_budget
#print axioms GRFP.GlobalAttack.finite_budget_bound
#print axioms GRFP.GlobalAttack.finite_alignment
#print axioms GRFP.GlobalAttack.fixed_background_energy
#print axioms GRFP.GlobalAttack.budget_nonnegative
#print axioms GRFP.GlobalAttack.budget_saturation
#print axioms GRFP.GlobalAttack.background_compensation
#print axioms GRFP.GlobalAttack.dark_energy_global
#print axioms GRFP.GlobalAttack.dark_work_global
#print axioms GRFP.GlobalAttack.dark_state_x
#print axioms GRFP.GlobalAttack.dark_state_y
#print axioms GRFP.GlobalAttack.dark_distinct_global
#print axioms GRFP.GlobalAttack.aligned_mass
#print axioms GRFP.GlobalAttack.resolved_spectrum
#print axioms GRFP.GlobalAttack.aggregate_collision
#print axioms GRFP.GlobalAttack.aggregate_collision_distinct
#print axioms GRFP.GlobalAttack.aggregate_fourth_separation
#print axioms GRFP.GlobalAttack.aggregate_third_moment
#print axioms GRFP.GlobalAttack.aggregate_two_mass_rigidity
#print axioms GRFP.GlobalAttack.weighted_collision
#print axioms GRFP.GlobalAttack.weighted_unweighted_difference
#print axioms GRFP.GlobalAttack.budget_excludes_collision
#print axioms GRFP.GlobalAttack.budget_lower_bound
#print axioms GRFP.GlobalAttack.positive_background_collision

namespace GRFP.Closure37

-- Exact mixed-state solutions of the finite Bloch system.
def mixedEnergy (k m a : ℝ) : ℝ := Real.sqrt (k^2+m^2*a^2)

theorem mixed_state_admissible : (0:ℝ)^2+0^2+0^2 ≤ 1 := by norm_num

theorem mixed_state_stationary (k m a : ℝ) :
    -2*k*0=0 ∧ 2*(k*0-m*a*0)=0 ∧ 2*m*a*0=0 := by simp

theorem mixed_state_derivative (t : ℝ) : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 t := by
  exact hasDerivAt_const t _

theorem mixed_energy_square (k m a : ℝ) :
    mixedEnergy k m a ^ 2=k^2+m^2*a^2 := by
  unfold mixedEnergy
  apply Real.sq_sqrt
  positivity

theorem mixed_energy_nonnegative (k m a : ℝ) : 0 ≤ mixedEnergy k m a := by
  exact Real.sqrt_nonneg _

theorem mixed_energy_positive (k m a : ℝ) (hk : 0 < k) : 0 < mixedEnergy k m a := by
  unfold mixedEnergy
  apply Real.sqrt_pos.2
  positivity

theorem positive_root_unique (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u^2=v^2) : u=v := by
  have hf : (u-v)*(u+v)=0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h' | h'
  · linarith
  · linarith

theorem mixed_energy_scale (k m a l : ℝ) (hl : 0 ≤ l) :
    mixedEnergy (l*k) (l*m) a=l*mixedEnergy k m a := by
  apply positive_root_unique
  · exact mixed_energy_nonnegative _ _ _
  · exact mul_nonneg hl (mixed_energy_nonnegative _ _ _)
  · rw [mixed_energy_square]
    calc
      (l*k)^2+(l*m)^2*a^2 = l^2*(k^2+m^2*a^2) := by ring
      _ = (l*mixedEnergy k m a)^2 := by rw [← mixed_energy_square k m a]; ring

theorem mixed_pair_scale (k m a l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    mixedEnergy (l*k) (l*m) a+mixedEnergy (r*k) (r*m) a=(l+r)*mixedEnergy k m a := by
  rw [mixed_energy_scale _ _ _ _ hl, mixed_energy_scale _ _ _ _ hr]
  ring

theorem mixed_pair_collision (k m a l r s v : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (h : l+r=s+v) :
    mixedEnergy (l*k) (l*m) a+mixedEnergy (r*k) (r*m) a=
    mixedEnergy (s*k) (s*m) a+mixedEnergy (v*k) (v*m) a := by
  rw [mixed_pair_scale _ _ _ _ _ hl hr, mixed_pair_scale _ _ _ _ _ hs hv, h]

-- Equal total energy at every scale, with positive momenta and unequal spectra.
theorem global_positive_momentum_collision (a : ℝ) :
    mixedEnergy 1 1 a+mixedEnergy 4 4 a=mixedEnergy 2 2 a+mixedEnergy 3 3 a := by
  simpa using mixed_pair_collision 1 1 a 1 4 2 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem global_geometry_collision (a : ℝ → ℝ) : ∀ t,
    mixedEnergy 1 1 (a t)+mixedEnergy 4 4 (a t)=
    mixedEnergy 2 2 (a t)+mixedEnergy 3 3 (a t) := by
  intro t
  exact global_positive_momentum_collision (a t)

theorem collision_not_permutation : ¬ (((1:ℝ)=2 ∧ (4:ℝ)=3) ∨ ((1:ℝ)=3 ∧ (4:ℝ)=2)) := by norm_num

theorem collision_second_mass_moment : (1:ℝ)^2+4^2 ≠ 2^2+3^2 := by norm_num

theorem collision_fourth_mass_moment : (1:ℝ)^4+4^4 ≠ 2^4+3^4 := by norm_num

theorem collision_fixed_background (a C K L : ℝ) :
    C+mixedEnergy 1 1 a+mixedEnergy 4 4 a-K*a^2-L*a^4=
    C+mixedEnergy 2 2 a+mixedEnergy 3 3 a-K*a^2-L*a^4 := by
  linarith [global_positive_momentum_collision a]

theorem collision_same_derivative (a : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => mixedEnergy 1 1 (a s)+mixedEnergy 4 4 (a s)) t =
    deriv (fun s => mixedEnergy 2 2 (a s)+mixedEnergy 3 3 (a s)) t := by
  have h : (fun s => mixedEnergy 1 1 (a s)+mixedEnergy 4 4 (a s)) =
      (fun s => mixedEnergy 2 2 (a s)+mixedEnergy 3 3 (a s)) := by
    funext s
    exact global_positive_momentum_collision (a s)
  rw [h]

-- Independent mass moments can break the exact finite-energy degeneracy.
theorem collision_log_coefficient_difference (v a : ℝ) :
    ((1:ℝ)^2+4^2)*v^2+((1:ℝ)^4+4^4)*a^4-
    (((2:ℝ)^2+3^2)*v^2+((2:ℝ)^4+3^4)*a^4)=4*v^2+160*a^4 := by ring

theorem collision_log_coefficient_positive (v a : ℝ) (hv : v ≠ 0) :
    0 < 4*v^2+160*a^4 := by
  have h : 0 < v^2 := sq_pos_of_ne_zero hv
  nlinarith [sq_nonneg (a^2)]

theorem collision_log_channel_excludes (v a : ℝ) (hv : v ≠ 0)
    (h : ((1:ℝ)^2+4^2)*v^2+((1:ℝ)^4+4^4)*a^4=
    ((2:ℝ)^2+3^2)*v^2+((2:ℝ)^4+3^4)*a^4) : False := by
  linarith [collision_log_coefficient_difference v a, collision_log_coefficient_positive v a hv]

-- On a fixed momentum shell the mixed energy is strictly ordered in mass.
theorem fixed_shell_mass_order (k a m n : ℝ) (ha : a ≠ 0) (hm : 0 ≤ m) (hn : m < n) :
    mixedEnergy k m a < mixedEnergy k n a := by
  have hmn : 0 < (n-m)*(n+m) := mul_pos (sub_pos.mpr hn) (by linarith)
  have hsq : 0 < (n^2-m^2)*a^2 := mul_pos (by nlinarith only [hmn]) (sq_pos_of_ne_zero ha)
  by_contra! h
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (mixed_energy_nonnegative k m a) (mixed_energy_nonnegative k n a))
  nlinarith only [hh, hsq, mixed_energy_square k m a, mixed_energy_square k n a]

theorem fixed_shell_mass_inverse (k a m n : ℝ) (ha : a ≠ 0) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : mixedEnergy k m a=mixedEnergy k n a) : m=n := by
  rcases lt_trichotomy m n with hl | he | hg
  · exact False.elim ((ne_of_lt (fixed_shell_mass_order k a m n ha hm hl)) h)
  · exact he
  · exact False.elim ((ne_of_lt (fixed_shell_mass_order k a n m ha hn hg)) h.symm)

-- Finite collective order gives an actual injectivity result without zero budget.
theorem finite_ordered_shell_inverse {ι : Type*} (S : Finset ι) (k m n : ι → ℝ) (a : ℝ)
    (ha : a ≠ 0) (hm : ∀ i ∈ S, 0 ≤ m i) (ho : ∀ i ∈ S, m i ≤ n i)
    (h : (∑ i ∈ S, mixedEnergy (k i) (m i) a) = (∑ i ∈ S, mixedEnergy (k i) (n i) a)) :
    ∀ i ∈ S, m i=n i := by
  classical
  have hp : ∀ i ∈ S, 0 ≤ mixedEnergy (k i) (n i) a-mixedEnergy (k i) (m i) a := by
    intro i hi
    rcases lt_or_eq_of_le (ho i hi) with hl | he
    · exact sub_nonneg.mpr (fixed_shell_mass_order _ _ _ _ ha (hm i hi) hl).le
    · rw [he, sub_self]
  have hz : (∑ i ∈ S, (mixedEnergy (k i) (n i) a-mixedEnergy (k i) (m i) a)) = 0 := by
    rw [Finset.sum_sub_distrib, ← h, sub_self]
  intro i hi
  exact fixed_shell_mass_inverse _ _ _ _ ha (hm i hi) (le_trans (hm i hi) (ho i hi))
    (sub_eq_zero.mp (GRFP.GlobalAttack.finite_zero_budget S _ hp hz i hi)).symm

-- A second independent moment closes the two-species common-ratio fibre.
theorem common_ratio_two_inverse (p q r s : ℝ) (h : p+q=r+s)
    (h2 : p^2+q^2=r^2+s^2) : (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  exact GRFP.DynamicSpectral.two_vacuum_jet_rigidity p q r s h h2

theorem common_ratio_energy_inverse (p q r s U : ℝ) (hU : U ≠ 0)
    (h : (p+q)*U=(r+s)*U) (h2 : p^2+q^2=r^2+s^2) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  have hf : (p+q-(r+s))*U=0 := by linear_combination h
  exact common_ratio_two_inverse p q r s (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hU)) h2

-- Independent renormalized coefficient extraction must not be assumed from energy alone.
theorem two_channel_background_inverse (C D E F J H : ℝ)
    (h : C+E=D+F) (hj : C+J=D+H) : E-F=J-H := by linarith

theorem independent_channel_breaks_background (C D E F J H : ℝ)
    (h : C+E=D+F) (hj : C+J=D+H) (hs : E-F ≠ J-H) : False := by
  exact hs (two_channel_background_inverse C D E F J H h hj)

theorem log_remainder_obstruction (A B R S L : ℝ) (h : A*L+R=B*L+S) :
    (A-B)*L=S-R := by linear_combination h

theorem log_remainder_bound (A B R S L M : ℝ) (h : A*L+R=B*L+S)
    (hb : abs (S-R) ≤ M) : abs (A-B) * abs L ≤ M := by
  rw [← abs_mul, log_remainder_obstruction A B R S L h]
  exact hb

theorem log_coefficient_separation (A B R S L M : ℝ) (h : A*L+R=B*L+S)
    (hb : abs (S-R) ≤ M) (hs : M < abs (A-B) * abs L) : False := by
  exact (not_lt_of_ge (log_remainder_bound A B R S L M h hb)) hs

end GRFP.Closure37
#print axioms GRFP.Closure37.mixed_state_admissible
#print axioms GRFP.Closure37.mixed_state_stationary
#print axioms GRFP.Closure37.mixed_state_derivative
#print axioms GRFP.Closure37.mixed_energy_square
#print axioms GRFP.Closure37.mixed_energy_nonnegative
#print axioms GRFP.Closure37.mixed_energy_positive
#print axioms GRFP.Closure37.positive_root_unique
#print axioms GRFP.Closure37.mixed_energy_scale
#print axioms GRFP.Closure37.mixed_pair_scale
#print axioms GRFP.Closure37.mixed_pair_collision
#print axioms GRFP.Closure37.global_positive_momentum_collision
#print axioms GRFP.Closure37.global_geometry_collision
#print axioms GRFP.Closure37.collision_not_permutation
#print axioms GRFP.Closure37.collision_second_mass_moment
#print axioms GRFP.Closure37.collision_fourth_mass_moment
#print axioms GRFP.Closure37.collision_fixed_background
#print axioms GRFP.Closure37.collision_same_derivative
#print axioms GRFP.Closure37.collision_log_coefficient_difference
#print axioms GRFP.Closure37.collision_log_coefficient_positive
#print axioms GRFP.Closure37.collision_log_channel_excludes
#print axioms GRFP.Closure37.fixed_shell_mass_order
#print axioms GRFP.Closure37.fixed_shell_mass_inverse
#print axioms GRFP.Closure37.finite_ordered_shell_inverse
#print axioms GRFP.Closure37.common_ratio_two_inverse
#print axioms GRFP.Closure37.common_ratio_energy_inverse
#print axioms GRFP.Closure37.two_channel_background_inverse
#print axioms GRFP.Closure37.independent_channel_breaks_background
#print axioms GRFP.Closure37.log_remainder_obstruction
#print axioms GRFP.Closure37.log_remainder_bound
#print axioms GRFP.Closure37.log_coefficient_separation

namespace GRFP.RenormalizedClosure
open Filter
open scoped Topology

-- A normalized two-channel observation. The analytic estimates are hypotheses.
theorem leading_inverse (l : Filter ℝ) [NeBot l] (f u r s : ℝ → ℝ)
    (P Q A B : ℝ) (hu : Tendsto u l (𝓝 0))
    (hr : Tendsto r l (𝓝 0)) (hs : Tendsto s l (𝓝 0))
    (h : ∀ᶠ x in l, f x = P + (A*u x+r x))
    (g : ∀ᶠ x in l, f x = Q + (B*u x+s x)) : P=Q := by
  apply GRFP.SpectralClosure.limit_channel_unique l f _ _ P Q h g
  · simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hu).add hr
  · simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hu).add hs

-- Exact cancellation of a common leading coefficient, with normalized residuals.
theorem subleading_inverse (l : Filter ℝ) [NeBot l] (u r s : ℝ → ℝ)
    (A B : ℝ) (hu : ∀ᶠ x in l, u x ≠ 0)
    (hr : Tendsto (fun x => r x / u x) l (𝓝 0))
    (hs : Tendsto (fun x => s x / u x) l (𝓝 0))
    (h : ∀ᶠ x in l, A*u x+r x=B*u x+s x) : A=B := by
  apply GRFP.SpectralClosure.limit_channel_unique l (fun x => A+r x/u x)
    (fun x => r x/u x) (fun x => s x/u x) A B (Filter.Eventually.of_forall fun _ => rfl) _ hr hs
  filter_upwards [hu,h] with x hx he
  field_simp
  linarith

-- A bounded or even vanishing remainder alone cannot isolate the second channel.
theorem vanishing_remainder_collision (l : Filter ℝ) (u : ℝ → ℝ)
    (hu : Tendsto u l (𝓝 0)) :
    ∃ r : ℝ → ℝ, Tendsto r l (𝓝 0) ∧ ∀ x, (1:ℝ)*u x=2*u x+r x := by
  refine ⟨fun x => -u x, ?_, ?_⟩
  · simpa only [neg_zero] using hu.neg
  · intro x
    ring

-- Smooth polynomial backgrounds can be removed by an exact fourth difference.
theorem fourth_difference_polynomial (A B C D E t : ℝ) :
    (A+B*(4*t)+C*(4*t)^2+D*(4*t)^3+E*(4*t)^4)
    -4*(A+B*(3*t)+C*(3*t)^2+D*(3*t)^3+E*(3*t)^4)
    +6*(A+B*(2*t)+C*(2*t)^2+D*(2*t)^3+E*(2*t)^4)
    -4*(A+B*t+C*t^2+D*t^3+E*t^4)+A=24*E*t^4 := by ring

-- Exact scale contrast removes the fourth-order Taylor coefficient.
theorem scale_contrast (Q C L H t : ℝ) :
    Q*(2*t)^4*(L+H)+C*(2*t)^4-16*(Q*t^4*L+C*t^4)=16*Q*t^4*H := by ring

theorem scale_contrast_inverse (Q R C D L H t : ℝ) (ht : t ≠ 0) (hh : H ≠ 0)
    (h : Q*(2*t)^4*(L+H)+C*(2*t)^4-16*(Q*t^4*L+C*t^4)=
         R*(2*t)^4*(L+H)+D*(2*t)^4-16*(R*t^4*L+D*t^4)) : Q=R := by
  rw [scale_contrast, scale_contrast] at h
  have hf : (Q-R)*(16*t^4*H)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ht)) hh))

-- Two physical mass moments do not determine even three positive integer masses.
theorem integer_spectrum_collision :
    (1:ℤ)^2+11^2+12^2=4^2+9^2+13^2 ∧
    (1:ℤ)^4+11^4+12^4=4^4+9^4+13^4 ∧
    (1:ℤ)^6+11^6+12^6 ≠ 4^6+9^6+13^6 := by norm_num

-- Conditional main theorem for two positive masses, modulo permutation.
theorem two_species_closure (m n p q : ℝ) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (h2 : m^2+n^2=p^2+q^2) (h4 : m^4+n^4=p^4+q^4) :
    (m=p ∧ n=q) ∨ (m=q ∧ n=p) := by
  have h : (m^2)^2+(n^2)^2=(p^2)^2+(q^2)^2 := by nlinarith only [h4]
  rcases GRFP.DynamicSpectral.two_vacuum_jet_rigidity (m^2) (n^2) (p^2) (q^2) h2 h with ha | hb
  · exact Or.inl ⟨GRFP.DynamicSpectral.positive_mass_from_square m p hm hp ha.1, GRFP.DynamicSpectral.positive_mass_from_square n q hn hq ha.2⟩
  · exact Or.inr ⟨GRFP.DynamicSpectral.positive_mass_from_square m q hm hq hb.1, GRFP.DynamicSpectral.positive_mass_from_square n p hn hp hb.2⟩

end GRFP.RenormalizedClosure
#print axioms GRFP.RenormalizedClosure.leading_inverse
#print axioms GRFP.RenormalizedClosure.subleading_inverse
#print axioms GRFP.RenormalizedClosure.vanishing_remainder_collision
#print axioms GRFP.RenormalizedClosure.fourth_difference_polynomial
#print axioms GRFP.RenormalizedClosure.scale_contrast
#print axioms GRFP.RenormalizedClosure.scale_contrast_inverse
#print axioms GRFP.RenormalizedClosure.integer_spectrum_collision
#print axioms GRFP.RenormalizedClosure.two_species_closure

namespace GRFP.Closure39Expanded
open Filter
open scoped Topology

-- Fifth difference at positive arguments annihilates all Taylor terms through degree four.
def contrast (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (6*t) - 5*f (5*t) + 10*f (4*t) - 10*f (3*t) + 5*f (2*t) - f t

theorem contrast_add (f g : ℝ → ℝ) (t : ℝ) :
    contrast (fun x => f x + g x) t = contrast f t + contrast g t := by
  unfold contrast
  ring

theorem contrast_scale (f : ℝ → ℝ) (q t : ℝ) :
    contrast (fun x => q*f x) t = q*contrast f t := by
  unfold contrast
  ring

theorem contrast_taylor (A B C D E t : ℝ) :
    contrast (fun x => A+B*x+C*x^2+D*x^3+E*x^4) t = 0 := by
  unfold contrast
  ring

-- The logarithmic coefficient of log(t) cancels; only the dilation constants remain.
theorem contrast_log_jet (Q L l2 l3 l4 l5 l6 t : ℝ) :
    Q*((6*t)^4*(L+l6)-5*(5*t)^4*(L+l5)+10*(4*t)^4*(L+l4)
       -10*(3*t)^4*(L+l3)+5*(2*t)^4*(L+l2)-t^4*L) =
    Q*t^4*(1296*l6-3125*l5+2560*l4-810*l3+80*l2) := by ring

-- Exact finite-difference remainder bound, without a sign assumption on the errors.
theorem contrast_error (e1 e2 e3 e4 e5 e6 b : ℝ)
    (h1 : |e1| ≤ b) (h2 : |e2| ≤ b) (h3 : |e3| ≤ b)
    (h4 : |e4| ≤ b) (h5 : |e5| ≤ b) (h6 : |e6| ≤ b) :
    |e6-5*e5+10*e4-10*e3+5*e2-e1| ≤ 32*b := by
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

theorem contrast_inverse (Q R K e f b : ℝ) (hK : 0 < K)
    (he : |e| ≤ b) (hf : |f| ≤ b) (h : Q*K+e=R*K+f) :
    |Q-R| * K ≤ 2*b := by
  rw [← abs_of_pos hK, ← abs_mul]
  rw [abs_le] at he hf ⊢
  constructor <;> linarith [show (Q-R)*K = f-e by linear_combination h]

-- Smooth remainder of order five is sufficient after normalization by order four.
theorem fifth_order_normalized (l : Filter ℝ) (t r : ℝ → ℝ) (C : ℝ)
    (ht : Tendsto t l (𝓝 0)) (hr : ∀ᶠ x in l, r x = C*t x) :
    Tendsto r l (𝓝 0) := by
  have h : Tendsto (fun x => C*t x) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul ht : Tendsto (fun x => C*t x) l (𝓝 (C*0)))
  refine h.congr' ?_
  filter_upwards [hr] with x hx
  exact hx.symm

-- Two channels are not enough if the finite counterterm is itself logarithmic.
theorem logarithmic_counterterm_collision (P Q L : ℝ) :
    P*L = Q*L+(P-Q)*L := by ring

-- Exact separation of two moments from two distinct geometric ratios.
theorem two_geometry_inverse (P Q R S u v x y : ℝ)
    (h : P*u+Q*v=R*u+S*v) (g : P*x+Q*y=R*x+S*y)
    (hd : u*y-v*x ≠ 0) : P=R ∧ Q=S := by
  have h1 : (P-R)*(u*y-v*x)=0 := by linear_combination y*h-v*g
  have h2 : (Q-S)*(u*y-v*x)=0 := by linear_combination u*g-x*h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd), sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd)⟩

-- Three squared masses: the first three power sums determine the cubic.
theorem cubic_product (a b c : ℝ) :
    (a+b+c)^3-3*(a+b+c)*(a^2+b^2+c^2)+2*(a^3+b^3+c^3)=6*a*b*c := by ring

theorem cubic_pair (a b c : ℝ) :
    (a+b+c)^2-(a^2+b^2+c^2)=2*(a*b+a*c+b*c) := by ring

theorem cubic_coefficients (a b c d e f : ℝ)
    (h1 : a+b+c=d+e+f) (h2 : a^2+b^2+c^2=d^2+e^2+f^2)
    (h3 : a^3+b^3+c^3=d^3+e^3+f^3) :
    a*b+a*c+b*c=d*e+d*f+e*f ∧ a*b*c=d*e*f := by
  have hp := cubic_pair a b c
  have hq := cubic_pair d e f
  rw [h1,h2] at hp
  have hr := cubic_product a b c
  have hs := cubic_product d e f
  rw [h1,h2,h3] at hr
  constructor <;> linarith

theorem cubic_root_transport (a b c d e f x : ℝ)
    (h1 : a+b+c=d+e+f) (h2 : a*b+a*c+b*c=d*e+d*f+e*f)
    (h3 : a*b*c=d*e*f) :
    (x-a)*(x-b)*(x-c)=(x-d)*(x-e)*(x-f) := by
  linear_combination -x^2*h1+x*h2-h3

theorem cubic_member (a b c d e f : ℝ)
    (h1 : a+b+c=d+e+f) (h2 : a^2+b^2+c^2=d^2+e^2+f^2)
    (h3 : a^3+b^3+c^3=d^3+e^3+f^3) : a=d ∨ a=e ∨ a=f := by
  obtain ⟨hp,hq⟩ := cubic_coefficients a b c d e f h1 h2 h3
  have h := cubic_root_transport a b c d e f a h1 hp hq
  have hz : (a-d)*(a-e)*(a-f)=0 := by simpa using h.symm
  rcases mul_eq_zero.mp hz with hab | hc
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hb))
  · exact Or.inr (Or.inr (sub_eq_zero.mp hc))

-- Ordered triples remove permutation ambiguity.
theorem ordered_cubic_inverse (a b c d e f : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (h1 : a+b+c=d+e+f) (h2 : a^2+b^2+c^2=d^2+e^2+f^2)
    (h3 : a^3+b^3+c^3=d^3+e^3+f^3) : a=d ∧ b=e ∧ c=f := by
  have ha := cubic_member a b c d e f h1 h2 h3
  have hd := cubic_member d e f a b c h1.symm h2.symm h3.symm
  have had : a=d := by
    rcases ha with h | h | h <;> rcases hd with j | j | j <;> linarith
  have hs : b+c=e+f := by linarith
  have hsq : b^2+c^2=e^2+f^2 := by rw [had] at h2; linarith
  rcases GRFP.DynamicSpectral.two_vacuum_jet_rigidity b c e f hs hsq with h | h
  · exact ⟨had,h.1,h.2⟩
  · exact ⟨had,by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

-- State-independent subtraction cannot distinguish equal total bare energy.
theorem common_subtraction (E F C : ℝ) (h : E=F) : E-C=F-C := by rw [h]

-- Distinct subtraction coefficients can break the bare-energy collision.
theorem distinct_subtraction (E F C D : ℝ) (h : E=F) (hc : C ≠ D) : E-C ≠ F-D := by
  intro he
  apply hc
  linarith

-- The two counterterm moments of the positive-momentum collision.
theorem collision_moment_gap (v a : ℝ) :
    (17*v^2+257*a^4)-(13*v^2+97*a^4)=4*v^2+160*a^4 := by ring

theorem collision_gap_nonzero (v a : ℝ) (hv : v ≠ 0) : 0 < 4*v^2+160*a^4 := by
  have h := sq_pos_of_ne_zero hv
  nlinarith [sq_nonneg (a^2)]

-- Unknown finite terms can compensate a single observation, not necessarily a function.
theorem single_observation_counterterm (P Q R S u v C : ℝ) :
    P*u+Q*v+C=R*u+S*v+(C+(P-R)*u+(Q-S)*v) := by ring

-- Two different observations with the same unknown constant leave one linear constraint.
theorem background_difference (P Q R S u v x y C D : ℝ)
    (h : P*u+Q*v+C=R*u+S*v+D) (g : P*x+Q*y+C=R*x+S*y+D) :
    (P-R)*(u-x)+(Q-S)*(v-y)=0 := by linear_combination h-g

-- Three observations eliminate a common unknown finite background.
theorem three_geometry_inverse (P Q R S u v x y z w C D : ℝ)
    (h : P*u+Q*v+C=R*u+S*v+D) (g : P*x+Q*y+C=R*x+S*y+D)
    (j : P*z+Q*w+C=R*z+S*w+D)
    (hd : (u-x)*(v-w)-(v-y)*(u-z) ≠ 0) : P=R ∧ Q=S ∧ C=D := by
  have h1 : P*(u-x)+Q*(v-y)=R*(u-x)+S*(v-y) := by linear_combination h-g
  have h2 : P*(u-z)+Q*(v-w)=R*(u-z)+S*(v-w) := by linear_combination h-j
  obtain ⟨hp,hq⟩ := two_geometry_inverse P Q R S (u-x) (v-y) (u-z) (v-w) h1 h2 hd
  rw [hp,hq] at h
  exact ⟨hp,hq,by linarith⟩

-- A common nonzero renormalization factor preserves the two-channel inverse.
theorem common_factor_inverse (G P Q : ℝ) (hG : G ≠ 0) (h : G*P=G*Q) : P=Q := by
  have hz : G*(P-Q)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hG)

-- If the factor is free, even both mass moments can be rescaled independently of geometry.
theorem free_factor_collision (G P Q s : ℝ) (hs : s ≠ 0) :
    (G/s)*(s*P)=G*P ∧ (G/s)*(s*Q)=G*Q := by
  constructor <;> field_simp

end GRFP.Closure39Expanded

#print axioms GRFP.Closure39Expanded.contrast_add
#print axioms GRFP.Closure39Expanded.contrast_scale
#print axioms GRFP.Closure39Expanded.contrast_taylor
#print axioms GRFP.Closure39Expanded.contrast_log_jet
#print axioms GRFP.Closure39Expanded.contrast_error
#print axioms GRFP.Closure39Expanded.contrast_inverse
#print axioms GRFP.Closure39Expanded.fifth_order_normalized
#print axioms GRFP.Closure39Expanded.logarithmic_counterterm_collision
#print axioms GRFP.Closure39Expanded.two_geometry_inverse
#print axioms GRFP.Closure39Expanded.cubic_product
#print axioms GRFP.Closure39Expanded.cubic_pair
#print axioms GRFP.Closure39Expanded.cubic_coefficients
#print axioms GRFP.Closure39Expanded.cubic_root_transport
#print axioms GRFP.Closure39Expanded.cubic_member
#print axioms GRFP.Closure39Expanded.ordered_cubic_inverse
#print axioms GRFP.Closure39Expanded.common_subtraction
#print axioms GRFP.Closure39Expanded.distinct_subtraction
#print axioms GRFP.Closure39Expanded.collision_moment_gap
#print axioms GRFP.Closure39Expanded.collision_gap_nonzero
#print axioms GRFP.Closure39Expanded.single_observation_counterterm
#print axioms GRFP.Closure39Expanded.background_difference
#print axioms GRFP.Closure39Expanded.three_geometry_inverse
#print axioms GRFP.Closure39Expanded.common_factor_inverse
#print axioms GRFP.Closure39Expanded.free_factor_collision

namespace GRFP.LogClosure40
open Filter
open scoped Topology

-- Uniformly bounded residuals cannot hide an unbounded logarithmic channel.
theorem bounded_log_inverse (P Q B : ℝ) (r s : ℝ → ℝ)
    (hr : ∀ L : ℝ, L < 0 → |r L| ≤ B)
    (hs : ∀ L : ℝ, L < 0 → |s L| ≤ B)
    (h : ∀ L : ℝ, L < 0 → P*L+r L=Q*L+s L) : P=Q := by
  by_contra hn
  have hd : 0 < |P-Q| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hb : 0 ≤ B := le_trans (abs_nonneg _) (hr (-1) (by norm_num))
  let L : ℝ := -(2*B+1)/|P-Q|
  have hl : L < 0 := div_neg_of_neg_of_pos (by linarith) hd
  have he : (P-Q)*L=s L-r L := by linarith [h L hl]
  have ha : |(P-Q)*L| ≤ 2*B := by
    rw [he, abs_le]
    have hrb := abs_le.mp (hr L hl)
    have hsb := abs_le.mp (hs L hl)
    constructor <;> linarith
  rw [abs_mul, abs_of_neg hl] at ha
  have hx : |P-Q| * (-L) = 2*B+1 := by
    dsimp [L]
    field_simp [ne_of_gt hd]
  linarith

-- The coefficient of a^4 log a is identifiable with O(a^4), not only o(a^4 log a).
-- The parameter L represents log a; the scale is allowed to be arbitrary positive.
theorem fourth_log_inverse (P Q B : ℝ) (a r s : ℝ → ℝ)
    (ha : ∀ L : ℝ, L < 0 → 0 < a L)
    (hr : ∀ L : ℝ, L < 0 → |r L / (a L)^4| ≤ B)
    (hs : ∀ L : ℝ, L < 0 → |s L / (a L)^4| ≤ B)
    (h : ∀ L : ℝ, L < 0 → P*(a L)^4*L+r L=Q*(a L)^4*L+s L) : P=Q := by
  apply bounded_log_inverse P Q B (fun L => r L / (a L)^4) (fun L => s L / (a L)^4) hr hs
  intro L hL
  have hz : (a L)^4 ≠ 0 := pow_ne_zero _ (ne_of_gt (ha L hL))
  apply (mul_right_cancel₀ hz)
  calc
    (P * L + r L / (a L)^4) * (a L)^4 = P*(a L)^4*L+r L := by
      rw [add_mul, div_mul_cancel₀ _ hz]
      ring
    _ = Q*(a L)^4*L+s L := h L hL
    _ = (Q * L + s L / (a L)^4) * (a L)^4 := by
      rw [add_mul, div_mul_cancel₀ _ hz]
      ring

-- Geometric velocity jet: the leading mass moment also contributes to order four.
theorem velocity_log_mixing (P Q c d e a L : ℝ) :
    (P*(c+d*a^2+e*a^4)+Q*a^4)*L =
    P*c*L+P*d*a^2*L+(P*e+Q)*a^4*L := by ring

theorem corrected_fourth_coefficient (P Q R e : ℝ) (h : P*e+Q=P*e+R) : Q=R := by linarith

-- If the velocity coefficient is not fixed by geometry, the fourth channel is ambiguous.
theorem free_velocity_collision (P Q R e : ℝ) (hP : P ≠ 0) :
    P*(e+(Q-R)/P)+R=P*e+Q := by
  field_simp
  ring

-- In the flat radiation/negative-Lambda model v²=C-h²a⁴.
theorem lemniscatic_log_channels (P Q C h a L : ℝ) :
    (P*(C-h^2*a^4)+Q*a^4)*L=P*C*L+(Q-P*h^2)*a^4*L := by ring

theorem lemniscatic_channel_inverse (P Q R S C h : ℝ) (hC : C ≠ 0)
    (h1 : P*C=R*C) (h2 : Q-P*h^2=S-R*h^2) : P=R ∧ Q=S := by
  have hp : P=R := by
    have hz : (P-R)*C=0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hC)
  exact ⟨hp,by rw [hp] at h2; linarith⟩

-- The actual positive-momentum collision has distinct corrected coefficients,
-- except at a specific curvature scale; its leading channel remains distinct.
theorem collision_leading_separation (C : ℝ) (hC : 0 < C) : 17*C ≠ 13*C := by
  intro he
  linarith

theorem collision_subleading_gap (h : ℝ) :
    (257-17*h^2)-(97-13*h^2)=160-4*h^2 := by ring

-- Three species: a single additional independent sixth moment closes the inverse.
theorem three_species_joint_closure (a b c d e f C h : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f) (hC : C ≠ 0)
    (h1 : (a+b+c)*C=(d+e+f)*C)
    (h2 : a^2+b^2+c^2-(a+b+c)*h^2=d^2+e^2+f^2-(d+e+f)*h^2)
    (h3 : a^3+b^3+c^3=d^3+e^3+f^3) : a=d ∧ b=e ∧ c=f := by
  obtain ⟨hp,hq⟩ := lemniscatic_channel_inverse (a+b+c) (a^2+b^2+c^2)
    (d+e+f) (d^2+e^2+f^2) C h hC h1 h2
  exact GRFP.Closure39Expanded.ordered_cubic_inverse a b c d e f hab hbc hde hef hp hq h3

end GRFP.LogClosure40

#print axioms GRFP.LogClosure40.bounded_log_inverse
#print axioms GRFP.LogClosure40.fourth_log_inverse
#print axioms GRFP.LogClosure40.velocity_log_mixing
#print axioms GRFP.LogClosure40.corrected_fourth_coefficient
#print axioms GRFP.LogClosure40.free_velocity_collision
#print axioms GRFP.LogClosure40.lemniscatic_log_channels
#print axioms GRFP.LogClosure40.lemniscatic_channel_inverse
#print axioms GRFP.LogClosure40.collision_leading_separation
#print axioms GRFP.LogClosure40.collision_subleading_gap
#print axioms GRFP.LogClosure40.three_species_joint_closure

namespace GRFP.ExactGeometry41
open Filter
open scoped Topology BigOperators

-- FHT N202 numerator, evaluated on the exact radiation/negative-Lambda jets.
theorem curvature_numerator (a v h : ℝ) :
    36*a*v*(-6*h^2*a^2*v)-72*v^2*(-2*h^2*a^3)-18*a*(-2*h^2*a^3)^2 =
      -72*h^2*a^3*(v^2+h^2*a^4) := by ring

theorem curvature_constant (a v h C : ℝ) (ha : a ≠ 0)
    (hv : v^2=C-h^2*a^4) :
    (36*a*v*(-6*h^2*a^2*v)-72*v^2*(-2*h^2*a^3)-18*a*(-2*h^2*a^3)^2)/a^3 = -72*h^2*C := by
  rw [curvature_numerator, show v^2+h^2*a^4=C by linarith]
  field_simp

-- The local quartic logarithm is uniformly bounded in log-scale coordinates.
theorem quartic_log_bound (L : ℝ) (hL : L < 0) : |Real.exp (4*L)*L| ≤ 1 := by
  have hp : 0 < Real.exp (-4*L) := Real.exp_pos _
  have he : 1 + (-4*L) ≤ Real.exp (-4*L) := by
    linarith [Real.add_one_le_exp (-4*L)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_neg hL]
  have hi : Real.exp (4*L) = (Real.exp (-4*L))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hi, inv_mul_eq_div]
  apply (div_le_iff₀ hp).2
  linarith

-- A bounded classical plus mode remainder cannot support a nonzero leading log.
theorem leading_no_go (P Q B D : ℝ) (r : ℝ → ℝ)
    (hr : ∀ L : ℝ, L < 0 → |r L| ≤ B)
    (he : ∀ L : ℝ, L < 0 → D=P*L+Q*(Real.exp (4*L)*L)+r L) : P=0 := by
  apply GRFP.LogClosure40.bounded_log_inverse P 0 (|D|+|Q|+B)
    (fun L => Q*(Real.exp (4*L)*L)+r L) (fun _ => D)
  · intro L hL
    calc
      |Q*(Real.exp (4*L)*L)+r L| ≤ |Q*(Real.exp (4*L)*L)|+|r L| := abs_add_le _ _
      _ ≤ |D|+|Q|+B := by
        rw [abs_mul]
        have hm := mul_le_mul_of_nonneg_left (quartic_log_bound L hL) (abs_nonneg Q)
        linarith [hr L hL, abs_nonneg D]
  · intro L hL
    have hb := le_trans (abs_nonneg _) (hr L hL)
    linarith [abs_nonneg Q]
  · intro L hL
    linarith [he L hL]

-- The Einstein velocity term is bounded and can be absorbed without a fourth-order estimate.
theorem exact_geometry_no_go (G C h α P Q B : ℝ) (r : ℝ → ℝ)
    (hG : G ≠ 0) (hC : C ≠ 0)
    (hr : ∀ L : ℝ, L < 0 → |r L| ≤ B)
    (he : ∀ L : ℝ, L < 0 →
      C-h^2*Real.exp (4*L)-72*α*h^2*C =
      G*C*P*L+G*(Q-h^2*P)*(Real.exp (4*L)*L)+r L) : P=0 := by
  have hz : G*C*P=0 := by
    apply leading_no_go (G*C*P) (G*(Q-h^2*P)) (B+h^2) (C-72*α*h^2*C)
      (fun L => r L+h^2*Real.exp (4*L))
    · intro L hL
      have hx : Real.exp (4*L) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        |r L+h^2*Real.exp (4*L)| ≤ |r L|+|h^2*Real.exp (4*L)| := abs_add_le _ _
        _ ≤ B+h^2 := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg h) (Real.exp_pos _).le)]
          have hm := mul_le_mul_of_nonneg_left hx (sq_nonneg h)
          linarith [hr L hL]
    · intro L hL
      linarith [he L hL]
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hG hC)

-- All real masses vanish, not just a selected mass or a spectral moment.
theorem all_masses_zero {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (hs : ∑ i, (m i)^2 = 0) (j : ι) : m j=0 := by
  have hb : (m j)^2 ≤ ∑ i, (m i)^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (m i)) (Finset.mem_univ j)
  rw [hs] at hb
  nlinarith [sq_nonneg (m j)]

-- Direct exclusion of a massive spectrum on the exact anomaly-free geometry.
theorem massive_geometry_excluded {ι : Type*} [Fintype ι] (m : ι → ℝ) (j : ι)
    (G C h α B : ℝ) (r : ℝ → ℝ) (hG : G ≠ 0) (hC : C ≠ 0) (hm : m j ≠ 0)
    (hr : ∀ L : ℝ, L < 0 → |r L| ≤ B)
    (he : ∀ L : ℝ, L < 0 →
      C-h^2*Real.exp (4*L)-72*α*h^2*C =
      G*C*(∑ i, (m i)^2)*L+
      G*((∑ i, (m i)^4)-h^2*(∑ i, (m i)^2))*(Real.exp (4*L)*L)+r L) : False := by
  exact hm (all_masses_zero m (exact_geometry_no_go G C h α _ _ B r hG hC hr he) j)

end GRFP.ExactGeometry41

#print axioms GRFP.ExactGeometry41.curvature_numerator
#print axioms GRFP.ExactGeometry41.curvature_constant
#print axioms GRFP.ExactGeometry41.quartic_log_bound
#print axioms GRFP.ExactGeometry41.leading_no_go
#print axioms GRFP.ExactGeometry41.exact_geometry_no_go
#print axioms GRFP.ExactGeometry41.all_masses_zero
#print axioms GRFP.ExactGeometry41.massive_geometry_excluded

namespace GRFP.MainClosure42
open scoped BigOperators

-- Exact fixed-momentum collision, including both local renormalization moments.
-- Mixed Bloch states are used only in the finite reduced model.
def shell (k m a : ℝ) : ℝ := Real.sqrt (k^2+m^2*a^2)

theorem shell_scale (k r a : ℝ) (hk : 0 ≤ k) :
    shell k (k*r) a = k * Real.sqrt (1+r^2*a^2) := by
  unfold shell
  rw [show k^2+(k*r)^2*a^2 = k^2*(1+r^2*a^2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs, abs_of_nonneg hk]

def energyAValue (a : ℝ) : ℝ := shell 1 1 a + shell 4 4 a + shell 10 10 a + shell 12 12 a + shell 13 13 a + shell 7 14 a + shell 8 16 a + shell 11 22 a + shell 14 28 a
def moment2A : ℝ := (1:ℝ)^2 + (4:ℝ)^2 + (10:ℝ)^2 + (12:ℝ)^2 + (13:ℝ)^2 + (14:ℝ)^2 + (16:ℝ)^2 + (22:ℝ)^2 + (28:ℝ)^2
def moment4A : ℝ := (1:ℝ)^4 + (4:ℝ)^4 + (10:ℝ)^4 + (12:ℝ)^4 + (13:ℝ)^4 + (14:ℝ)^4 + (16:ℝ)^4 + (22:ℝ)^4 + (28:ℝ)^4
def moment6A : ℝ := (1:ℝ)^6 + (4:ℝ)^6 + (10:ℝ)^6 + (12:ℝ)^6 + (13:ℝ)^6 + (14:ℝ)^6 + (16:ℝ)^6 + (22:ℝ)^6 + (28:ℝ)^6
def energyBValue (a : ℝ) : ℝ := shell 1 2 a + shell 4 8 a + shell 10 20 a + shell 12 24 a + shell 13 26 a + shell 7 7 a + shell 8 8 a + shell 11 11 a + shell 14 14 a
def moment2B : ℝ := (2:ℝ)^2 + (8:ℝ)^2 + (20:ℝ)^2 + (24:ℝ)^2 + (26:ℝ)^2 + (7:ℝ)^2 + (8:ℝ)^2 + (11:ℝ)^2 + (14:ℝ)^2
def moment4B : ℝ := (2:ℝ)^4 + (8:ℝ)^4 + (20:ℝ)^4 + (24:ℝ)^4 + (26:ℝ)^4 + (7:ℝ)^4 + (8:ℝ)^4 + (11:ℝ)^4 + (14:ℝ)^4
def moment6B : ℝ := (2:ℝ)^6 + (8:ℝ)^6 + (20:ℝ)^6 + (24:ℝ)^6 + (26:ℝ)^6 + (7:ℝ)^6 + (8:ℝ)^6 + (11:ℝ)^6 + (14:ℝ)^6

theorem moment2_equal : moment2A = moment2B := by
  norm_num [moment2A, moment2B]

theorem moment4_equal : moment4A = moment4B := by
  norm_num [moment4A, moment4B]

theorem moment6_distinct : moment6A ≠ moment6B := by
  norm_num [moment6A, moment6B]

theorem energyA (a : ℝ) : energyAValue a =
    40*Real.sqrt (1+a^2)+40*Real.sqrt (1+4*a^2) := by
  unfold energyAValue
  rw [show shell 1 1 a = 1 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (1:ℝ)*1 = 1 by norm_num] using shell_scale 1 1 a (by norm_num)]
  rw [show shell 4 4 a = 4 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (4:ℝ)*1 = 4 by norm_num] using shell_scale 4 1 a (by norm_num)]
  rw [show shell 10 10 a = 10 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (10:ℝ)*1 = 10 by norm_num] using shell_scale 10 1 a (by norm_num)]
  rw [show shell 12 12 a = 12 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (12:ℝ)*1 = 12 by norm_num] using shell_scale 12 1 a (by norm_num)]
  rw [show shell 13 13 a = 13 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (13:ℝ)*1 = 13 by norm_num] using shell_scale 13 1 a (by norm_num)]
  rw [show shell 7 14 a = 7 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (7:ℝ)*2 = 14 by norm_num] using shell_scale 7 2 a (by norm_num)]
  rw [show shell 8 16 a = 8 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (8:ℝ)*2 = 16 by norm_num] using shell_scale 8 2 a (by norm_num)]
  rw [show shell 11 22 a = 11 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (11:ℝ)*2 = 22 by norm_num] using shell_scale 11 2 a (by norm_num)]
  rw [show shell 14 28 a = 14 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (14:ℝ)*2 = 28 by norm_num] using shell_scale 14 2 a (by norm_num)]
  simp only [one_pow, one_mul, show (2:ℝ)^2 = 4 by norm_num]
  ring

theorem energyB (a : ℝ) : energyBValue a =
    40*Real.sqrt (1+a^2)+40*Real.sqrt (1+4*a^2) := by
  unfold energyBValue
  rw [show shell 1 2 a = 1 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (1:ℝ)*2 = 2 by norm_num] using shell_scale 1 2 a (by norm_num)]
  rw [show shell 4 8 a = 4 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (4:ℝ)*2 = 8 by norm_num] using shell_scale 4 2 a (by norm_num)]
  rw [show shell 10 20 a = 10 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (10:ℝ)*2 = 20 by norm_num] using shell_scale 10 2 a (by norm_num)]
  rw [show shell 12 24 a = 12 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (12:ℝ)*2 = 24 by norm_num] using shell_scale 12 2 a (by norm_num)]
  rw [show shell 13 26 a = 13 * Real.sqrt (1+(2:ℝ)^2*a^2) by
    simpa only [show (13:ℝ)*2 = 26 by norm_num] using shell_scale 13 2 a (by norm_num)]
  rw [show shell 7 7 a = 7 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (7:ℝ)*1 = 7 by norm_num] using shell_scale 7 1 a (by norm_num)]
  rw [show shell 8 8 a = 8 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (8:ℝ)*1 = 8 by norm_num] using shell_scale 8 1 a (by norm_num)]
  rw [show shell 11 11 a = 11 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (11:ℝ)*1 = 11 by norm_num] using shell_scale 11 1 a (by norm_num)]
  rw [show shell 14 14 a = 14 * Real.sqrt (1+(1:ℝ)^2*a^2) by
    simpa only [show (14:ℝ)*1 = 14 by norm_num] using shell_scale 14 1 a (by norm_num)]
  simp only [one_pow, one_mul, show (2:ℝ)^2 = 4 by norm_num]
  ring

theorem same_energy (a : ℝ) : energyAValue a =
    energyBValue a := by
  rw [energyA, energyB]

theorem same_log_channel (a v : ℝ) :
    (moment2A*v^2+moment4A*a^4)*Real.log a =
    (moment2B*v^2+moment4B*a^4)*Real.log a := by
  rw [moment2_equal, moment4_equal]

-- The joint reduced observation map is not injective even at fixed momenta.
theorem joint_observation_not_injective :
    (∀ a : ℝ, energyAValue a = energyBValue a) ∧
    (∀ a v : ℝ, (moment2A*v^2+moment4A*a^4)*Real.log a =
      (moment2B*v^2+moment4B*a^4)*Real.log a) ∧
    moment6A ≠ moment6B :=
  ⟨same_energy, same_log_channel, moment6_distinct⟩

end GRFP.MainClosure42

#print axioms GRFP.MainClosure42.shell_scale
#print axioms GRFP.MainClosure42.moment2_equal
#print axioms GRFP.MainClosure42.moment4_equal
#print axioms GRFP.MainClosure42.moment6_distinct
#print axioms GRFP.MainClosure42.energyA
#print axioms GRFP.MainClosure42.energyB
#print axioms GRFP.MainClosure42.same_energy
#print axioms GRFP.MainClosure42.same_log_channel
#print axioms GRFP.MainClosure42.joint_observation_not_injective

namespace GRFP.Admissible43
open scoped BigOperators

-- Difference of two solutions of the same Dirac system: the vacuum subtraction cancels.
theorem difference_energy (k m a x z X Z U : ℝ) :
    (U+k*z+m*a*x)-(U+k*Z+m*a*X)=k*(z-Z)+m*a*(x-X) := by ring

-- The difference evolves by the same skew generator, not by an inhomogeneous source.
theorem difference_generator (k b x y z X Y Z : ℝ) :
    (-2*k*y)-(-2*k*Y) = -2*k*(y-Y) ∧
    2*(k*x-b*z)-2*(k*X-b*Z)=2*(k*(x-X)-b*(z-Z)) ∧
    2*b*y-2*b*Y=2*b*(y-Y) := by
  constructor
  · ring
  · constructor <;> ring

theorem difference_norm_derivative (k b x y z : ℝ) :
    2*x*(-2*k*y)+2*y*(2*(k*x-b*z))+2*z*(2*b*y)=0 := by ring

theorem difference_norm_analytic (x y z : ℝ → ℝ) (t k b : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hy : HasDerivAt y (2*(k*x t-b*z t)) t)
    (hz : HasDerivAt z (2*b*y t) t) :
    HasDerivAt (fun s => x s*x s+y s*y s+z s*z s) 0 t := by
  have h := ((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)
  convert h using 1; ring

-- Componentwise energy control from a conserved distance bound.
theorem mode_difference_bound (k b x z d : ℝ) (hx : |x| ≤ d) (hz : |z| ≤ d) :
    |k*z+b*x| ≤ (|k|+|b|)*d := by
  calc
    |k*z+b*x| ≤ |k*z|+|b*x| := abs_add_le _ _
    _ ≤ (|k|+|b|)*d := by
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg k))
        (mul_le_mul_of_nonneg_left hx (abs_nonneg b))

theorem mode_distance_components (x y z d : ℝ) (hd : 0 ≤ d)
    (h : x^2+y^2+z^2 ≤ d^2) : |x| ≤ d ∧ |y| ≤ d ∧ |z| ≤ d := by
  have hx : |x|^2 = x^2 := sq_abs x
  have hy : |y|^2 = y^2 := sq_abs y
  have hz : |z|^2 = z^2 := sq_abs z
  constructor
  · by_contra hn
    have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (show 0 < |x|+d by linarith [abs_nonneg x])
    nlinarith [sq_nonneg y, sq_nonneg z]
  · constructor
    · by_contra hn
      have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (show 0 < |y|+d by linarith [abs_nonneg y])
      nlinarith [sq_nonneg x, sq_nonneg z]
    · by_contra hn
      have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (show 0 < |z|+d by linarith [abs_nonneg z])
      nlinarith [sq_nonneg x, sq_nonneg y]

-- Infinite-mode comparison: a summable majorant rules out unbounded state compensation.
theorem all_mode_difference_bound {ι : Type*} (f : ι → ℝ → ℝ) (w : ι → ℝ)
    (hw : Summable w) (hf : ∀ i t, |f i t| ≤ w i) (t : ℝ) :
    |∑' i, f i t| ≤ ∑' i, w i := by
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded hw.hasSum
  intro i
  rw [Real.norm_eq_abs]
  exact hf i t

-- A summable fourth-order Taylor majorant survives the full mode sum.
theorem all_mode_fourth_bound {ι : Type*} (f : ι → ℝ → ℝ) (w : ι → ℝ)
    (hw : Summable w) (hf : ∀ i t, |f i t| ≤ w i*t^4) (t : ℝ) :
    |∑' i, f i t| ≤ (∑' i, w i)*t^4 := by
  rw [← tsum_mul_right]
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded (hw.mul_right (t^4)).hasSum
  intro i
  rw [Real.norm_eq_abs]
  exact hf i t

-- The exponential anomaly cannot be cancelled by a logarithm and a bounded remainder.
theorem anomaly_quadratic_lower (L : ℝ) (hL : L < 0) :
    4*L^2 ≤ Real.exp (-4*L) := by
  have he : 1-2*L ≤ Real.exp (-2*L) := by linarith [Real.add_one_le_exp (-2*L)]
  have hs := mul_le_mul he he (show 0 ≤ 1-2*L by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add, show -2*L + -2*L = -4*L by ring] at hs
  nlinarith

theorem anomaly_excluded (A P B : ℝ) (r : ℝ → ℝ)
    (hr : ∀ L : ℝ, L < 0 → |r L| ≤ B)
    (he : ∀ L : ℝ, L < 0 → A*Real.exp (-4*L)=P*L+r L) : A=0 := by
  by_contra hn
  have ha : 0 < |A| := abs_pos.mpr hn
  have hb : 0 ≤ B := le_trans (abs_nonneg _) (hr (-1) (by norm_num))
  let T : ℝ := 1+(|P|+B+1)/|A|
  have ht : 1 ≤ T := by
    dsimp [T]
    linarith [div_nonneg (show 0 ≤ |P|+B+1 by linarith [abs_nonneg P]) ha.le]
  have hl : -T < 0 := by linarith
  have hh : |A| *Real.exp (-4*(-T)) ≤ |P| *T+B := by
    calc
      |A| *Real.exp (-4*(-T)) = |A*Real.exp (-4*(-T))| := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ = |P*(-T)+r (-T)| := by rw [he (-T) hl]
      _ ≤ |P*(-T)|+|r (-T)| := abs_add_le _ _
      _ ≤ |P| *T+B := by rw [abs_mul, abs_of_neg hl, neg_neg]; linarith [hr (-T) hl]
  have hq := mul_le_mul_of_nonneg_left (anomaly_quadratic_lower (-T) hl) ha.le
  have hT : |A| *T=|A|+|P|+B+1 := by
    dsimp [T]
    field_simp [ha.ne']
    ring
  have hmul := mul_le_mul_of_nonneg_left (show |P|+B+1 ≤ |A| *T by linarith) (show 0 ≤ T by linarith)
  have hbt : B ≤ B*T := by nlinarith [mul_nonneg hb (show 0 ≤ T-1 by linarith)]
  have hsmall : |A| *T*T ≤ |P| *T+B := by
    nlinarith [mul_nonneg ha.le (sq_nonneg T)]
  nlinarith

-- Exact geometry anomaly separates into a singular term and bounded terms.
theorem anomaly_geometry_split (C h A a : ℝ) (ha : a ≠ 0) :
    A*(C-h^2*a^4)^2/a^4 = A*C^2/a^4-2*A*C*h^2+A*h^4*a^4 := by
  field_simp
  ring

-- Joint leading channels: once the anomaly is eliminated the mass coefficient is forced to zero.
theorem joint_singular_closure (A P B : ℝ) (r : ℝ → ℝ)
    (hr : ∀ L : ℝ, L < 0 → |r L| ≤ B)
    (he : ∀ L : ℝ, L < 0 → A*Real.exp (-4*L)=P*L+r L) : A=0 ∧ P=0 := by
  have hA := anomaly_excluded A P B r hr he
  refine ⟨hA, ?_⟩
  apply GRFP.LogClosure40.bounded_log_inverse P 0 B r (fun _ => 0) hr
  · intro L hL
    have hb := le_trans (abs_nonneg _) (hr L hL)
    simpa using hb
  · intro L hL
    have hh := he L hL
    rw [hA, zero_mul] at hh
    linarith

end GRFP.Admissible43

#print axioms GRFP.Admissible43.difference_energy
#print axioms GRFP.Admissible43.difference_generator
#print axioms GRFP.Admissible43.difference_norm_derivative
#print axioms GRFP.Admissible43.difference_norm_analytic
#print axioms GRFP.Admissible43.mode_difference_bound
#print axioms GRFP.Admissible43.mode_distance_components
#print axioms GRFP.Admissible43.all_mode_difference_bound
#print axioms GRFP.Admissible43.all_mode_fourth_bound
#print axioms GRFP.Admissible43.anomaly_quadratic_lower
#print axioms GRFP.Admissible43.anomaly_excluded
#print axioms GRFP.Admissible43.anomaly_geometry_split
#print axioms GRFP.Admissible43.joint_singular_closure

namespace GRFP.Admissible43

-- Uniform control for a full state difference, with no truncation of the momentum sum.
theorem state_sum_bound {ι : Type*} (k m d : ι → ℝ) (a : ℝ → ℝ)
    (x z : ι → ℝ → ℝ) (M : ℝ)
    (ha : ∀ t, |a t| ≤ M) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i t, |x i t| ≤ d i) (hz : ∀ i t, |z i t| ≤ d i)
    (hs : Summable (fun i => (|k i|+|m i| *M)*d i)) (t : ℝ) :
    |∑' i, (k i*z i t+m i*a t*x i t)| ≤ ∑' i, (|k i|+|m i| *M)*d i := by
  apply all_mode_difference_bound _ _ hs _ t
  intro i u
  calc
    |k i*z i u+m i*a u*x i u| ≤ (|k i|+|m i*a u|)*d i :=
      mode_difference_bound _ _ _ _ _ (hx i u) (hz i u)
    _ ≤ (|k i|+|m i| *M)*d i := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (hd i)
      exact add_le_add (le_refl (|k i|)) (mul_le_mul_of_nonneg_left (ha u) (abs_nonneg (m i)))

-- Any fourth-order summable state remainder is incapable of hiding the fourth logarithm.
theorem state_fourth_log_rigidity {ι : Type*} (f g : ι → ℝ → ℝ) (w : ι → ℝ)
    (a : ℝ → ℝ) (P Q : ℝ) (hw : Summable w)
    (ha : ∀ L : ℝ, L < 0 → 0 < a L)
    (hf : ∀ i L, |f i L| ≤ w i*(a L)^4)
    (hg : ∀ i L, |g i L| ≤ w i*(a L)^4)
    (he : ∀ L : ℝ, L < 0 → P*(a L)^4*L+(∑' i, f i L)=Q*(a L)^4*L+(∑' i, g i L)) : P=Q := by
  apply GRFP.LogClosure40.fourth_log_inverse P Q (∑' i, w i) a (fun L => ∑' i, f i L) (fun L => ∑' i, g i L) ha
  · intro L hL
    rw [abs_div, abs_of_pos (pow_pos (ha L hL) 4)]
    apply (div_le_iff₀ (pow_pos (ha L hL) 4)).2
    rw [← tsum_mul_right]
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hw.mul_right ((a L)^4)).hasSum
    intro i
    rw [Real.norm_eq_abs]
    exact hf i L
  · intro L hL
    rw [abs_div, abs_of_pos (pow_pos (ha L hL) 4)]
    apply (div_le_iff₀ (pow_pos (ha L hL) 4)).2
    rw [← tsum_mul_right]
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hw.mul_right ((a L)^4)).hasSum
    intro i
    rw [Real.norm_eq_abs]
    exact hg i L
  · exact he

end GRFP.Admissible43
#print axioms GRFP.Admissible43.state_sum_bound
#print axioms GRFP.Admissible43.state_fourth_log_rigidity

namespace GRFP.StateRegularity44

-- The state-dependent energy has no explicit momentum term in its first derivative.
theorem work_identity (k b db x y _z : ℝ) :
    k*(2*b*y)+db*x+b*(-2*k*y)=db*x := by ring

theorem work_derivative (x z b : ℝ → ℝ) (t k y db : ℝ)
    (hx : HasDerivAt x (-2*k*y) t)
    (hz : HasDerivAt z (2*b t*y) t)
    (hb : HasDerivAt b db t) :
    HasDerivAt (fun s => k*z s+b s*x s) (db*x t) t := by
  have h := (hz.const_mul k).add (hb.mul hx)
  convert h using 1
  ring

-- Differentiated Bloch generator, with the geometric derivative retained.
theorem transverse_second (k b x z : ℝ) :
    -2*k*(2*(k*x-b*z)) = -4*k^2*x+4*k*b*z := by ring

theorem transverse_third (k b db y z : ℝ) :
    -4*k^2*(-2*k*y)+4*k*(db*z+b*(2*b*y)) =
      8*k*(k^2+b^2)*y+4*k*db*z := by ring

theorem work_fourth_expansion (k b b1 b2 b3 b4 x y z : ℝ) :
    b4*x+3*b3*(-2*k*y)+3*b2*(-4*k^2*x+4*k*b*z)+
      b1*(8*k*(k^2+b^2)*y+4*k*b1*z) =
    (b4-12*b2*k^2)*x+(-6*b3*k+8*b1*k*(k^2+b^2))*y+
      (12*b2*k*b+4*k*b1^2)*z := by ring

-- A general three-component majorant, valid for every momentum shell.
theorem linear_majorant (A B C x y z d : ℝ)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) :
    |A*x+B*y+C*z| ≤ (|A|+|B|+|C|)*d := by
  calc
    |A*x+B*y+C*z| ≤ |A*x+B*y|+|C*z| := abs_add_le _ _
    _ ≤ |A*x|+|B*y|+|C*z| :=
      add_le_add (abs_add_le (A*x) (B*y)) (le_refl (|C*z|))
    _ ≤ (|A|+|B|+|C|)*d := by
      rw [abs_mul, abs_mul, abs_mul, add_mul, add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg A))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg B)))
        (mul_le_mul_of_nonneg_left hz (abs_nonneg C))

theorem fourth_jet_majorant (k b b1 b2 b3 b4 x y z d : ℝ)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) :
    |b4*x+3*b3*(-2*k*y)+3*b2*(-4*k^2*x+4*k*b*z)+
      b1*(8*k*(k^2+b^2)*y+4*k*b1*z)| ≤
    (|b4-12*b2*k^2|+|(-6*b3*k+8*b1*k*(k^2+b^2))|+
      |12*b2*k*b+4*k*b1^2|)*d := by
  rw [work_fourth_expansion]
  exact linear_majorant _ _ _ _ _ _ _ hx hy hz

-- Fourth-order finite contrast annihilates every cubic Taylor polynomial.
def contrast (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (5*t)-4*f (4*t)+6*f (3*t)-4*f (2*t)+f t

theorem contrast_cubic (c0 c1 c2 c3 t : ℝ) :
    contrast (fun a => c0+c1*a+c2*a^2+c3*a^3) t=0 := by
  unfold contrast
  ring

theorem contrast_fourth (t : ℝ) : contrast (fun a => a^4) t=24*t^4 := by
  unfold contrast
  ring

theorem contrast_add (f g : ℝ → ℝ) (t : ℝ) :
    contrast (fun a => f a+g a) t=contrast f t+contrast g t := by
  unfold contrast
  ring

-- Taylor polynomial terms need not agree between states.
theorem contrast_removes_state_jets (r : ℝ → ℝ) (c0 c1 c2 c3 t : ℝ) :
    contrast (fun a => (c0+c1*a+c2*a^2+c3*a^3)+r a) t=contrast r t := by
  rw [contrast_add, contrast_cubic, zero_add]

end GRFP.StateRegularity44
#print axioms GRFP.StateRegularity44.work_identity
#print axioms GRFP.StateRegularity44.work_derivative
#print axioms GRFP.StateRegularity44.transverse_second
#print axioms GRFP.StateRegularity44.transverse_third
#print axioms GRFP.StateRegularity44.work_fourth_expansion
#print axioms GRFP.StateRegularity44.linear_majorant
#print axioms GRFP.StateRegularity44.fourth_jet_majorant
#print axioms GRFP.StateRegularity44.contrast_cubic
#print axioms GRFP.StateRegularity44.contrast_fourth
#print axioms GRFP.StateRegularity44.contrast_add
#print axioms GRFP.StateRegularity44.contrast_removes_state_jets

namespace GRFP.Hadamard46

-- Fourier elliptic weight: an eighth-order bound controls a cubic moment.
theorem cubic_weight (k : ℝ) (_hk : 0 ≤ k) :
    1+k^3 ≤ 2*(1+k^2)^2 := by
  nlinarith [mul_nonneg _hk (sq_nonneg (k-1)), sq_nonneg (k^2)]

theorem weighted_decay (k d M : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (h : (1+k^2)^4*d ≤ M) :
    (1+k^3)*d ≤ 2*M/(1+k^2)^2 := by
  have hp : 0 < (1+k^2)^2 := by positivity
  apply (le_div_iff₀ hp).2
  have h1 := mul_le_mul_of_nonneg_right (cubic_weight k hk) hd
  have h2 := mul_le_mul_of_nonneg_right h1 hp.le
  calc
    (1+k^3)*d*(1+k^2)^2 ≤ (2*(1+k^2)^2)*d*(1+k^2)^2 := h2
    _ = 2*((1+k^2)^4*d) := by ring
    _ ≤ 2*M := by linarith

-- A summable Fourier envelope yields the required weighted moment.
theorem weighted_summable {ι : Type*} (k d w : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (hw : Summable w) (hb : ∀ i, (1+k i^3)*d i ≤ w i) :
    Summable (fun i => (1+k i^3)*d i) := by
  apply Summable.of_nonneg_of_le _ hb hw
  intro i
  exact mul_nonneg (add_nonneg (by norm_num) (pow_nonneg (hk i) 3)) (hd i)

-- Independent reference states: their regular corrections may differ.
theorem two_reference_bound (u v A B t : ℝ)
    (hu : |u| ≤ A*t^4) (hv : |v| ≤ B*t^4) :
    |u-v| ≤ (A+B)*t^4 := by
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith

-- Fourth contrast, expressed in units of t^4, retains the divergent log.
def D (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  GRFP.StateRegularity44.contrast f t

theorem log_contrast (P L l2 l3 l4 l5 t : ℝ) :
    P*((5*t)^4*(L+l5)-4*(4*t)^4*(L+l4)+6*(3*t)^4*(L+l3)
      -4*(2*t)^4*(L+l2)+t^4*L) =
    t^4*(24*P*L+P*(625*l5-1024*l4+486*l3-64*l2)) := by ring

theorem contrast_remainder (e1 e2 e3 e4 e5 B t : ℝ)
    (h1 : |e1| ≤ B*t^4) (h2 : |e2| ≤ B*(2*t)^4)
    (h3 : |e3| ≤ B*(3*t)^4) (h4 : |e4| ≤ B*(4*t)^4)
    (h5 : |e5| ≤ B*(5*t)^4) :
    |e5-4*e4+6*e3-4*e2+e1| ≤ 2200*B*t^4 := by
  rw [abs_le] at h1 h2 h3 h4 h5 ⊢
  constructor <;> linarith [show B*(2*t)^4=16*B*t^4 by ring,
    show B*(3*t)^4=81*B*t^4 by ring,
    show B*(4*t)^4=256*B*t^4 by ring,
    show B*(5*t)^4=625*B*t^4 by ring]

-- Actual logarithm at positive dilations.
theorem actual_log_contrast (P t : ℝ) (ht : 0 < t) :
    D (fun a => P*a^4*Real.log a) t =
    t^4*(24*P*Real.log t+P*(625*Real.log 5-1024*Real.log 4+
      486*Real.log 3-64*Real.log 2)) := by
  unfold D GRFP.StateRegularity44.contrast
  change P*(5*t)^4*Real.log (5*t)-4*(P*(4*t)^4*Real.log (4*t))+
    6*(P*(3*t)^4*Real.log (3*t))-4*(P*(2*t)^4*Real.log (2*t))+
    P*t^4*Real.log t = _
  rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) ht.ne',
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) ht.ne',
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) ht.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ht.ne']
  ring

-- The normalized contrast can absorb independent constant offsets, but not a log slope.
theorem independent_reference_inverse (P Q A B M : ℝ) (r s : ℝ → ℝ)
    (hr : ∀ L, L < 0 → |r L| ≤ M) (hs : ∀ L, L < 0 → |s L| ≤ M)
    (he : ∀ L, L < 0 → 24*P*L+A+r L=24*Q*L+B+s L) : P=Q := by
  have h := GRFP.LogClosure40.bounded_log_inverse (24*P) (24*Q)
    (|A|+|B|+M) (fun L => A+r L) (fun L => B+s L)
    (by intro L hL; exact le_trans (abs_add_le _ _) (by linarith [hr L hL, abs_nonneg B]))
    (by intro L hL; exact le_trans (abs_add_le _ _) (by linarith [hs L hL, abs_nonneg A]))
    (by intro L hL; linarith [he L hL])
  linarith

end GRFP.Hadamard46
#print axioms GRFP.Hadamard46.cubic_weight
#print axioms GRFP.Hadamard46.weighted_decay
#print axioms GRFP.Hadamard46.weighted_summable
#print axioms GRFP.Hadamard46.two_reference_bound
#print axioms GRFP.Hadamard46.log_contrast
#print axioms GRFP.Hadamard46.contrast_remainder
#print axioms GRFP.Hadamard46.actual_log_contrast
#print axioms GRFP.Hadamard46.independent_reference_inverse

namespace GRFP.Transport47

-- A regular conformal evolution transports the initial norm without loss.
theorem norm_transport (x y z b : ℝ → ℝ) (k t0 t : ℝ)
    (hx : ∀ u, HasDerivAt x (-2*k*y u) u)
    (hy : ∀ u, HasDerivAt y (2*(k*x u-b u*z u)) u)
    (hz : ∀ u, HasDerivAt z (2*b u*y u) u) :
    x t*x t+y t*y t+z t*z t = x t0*x t0+y t0*y t0+z t0*z t0 := by
  let f : ℝ → ℝ := fun u => x u*x u+y u*y u+z u*z u
  have hf : ∀ u, HasDerivAt f 0 u := fun u =>
    GRFP.Admissible43.difference_norm_analytic x y z u k (b u) (hx u) (hy u) (hz u)
  have hd : ∀ u, deriv f u = 0 := fun u => (hf u).deriv
  change f t = f t0
  exact is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) hd t t0

-- The envelope is prescribed on one regular slice only.
theorem transported_components (x y z b : ℝ → ℝ) (k t0 t d : ℝ)
    (hd : 0 ≤ d) (h0 : x t0^2+y t0^2+z t0^2 ≤ d^2)
    (hx : ∀ u, HasDerivAt x (-2*k*y u) u)
    (hy : ∀ u, HasDerivAt y (2*(k*x u-b u*z u)) u)
    (hz : ∀ u, HasDerivAt z (2*b u*y u) u) :
    |x t| ≤ d ∧ |y t| ≤ d ∧ |z t| ≤ d := by
  apply GRFP.Admissible43.mode_distance_components _ _ _ _ hd
  have h := norm_transport x y z b k t0 t hx hy hz
  nlinarith only [h,h0]

-- Uniform summability is transported from the slice, not assumed at the bang.
theorem transported_energy_sum {ι : Type*} (k m d : ι → ℝ) (a : ℝ → ℝ)
    (x y z : ι → ℝ → ℝ) (M t0 t : ℝ)
    (ha : ∀ u, |a u| ≤ M) (hd : ∀ i, 0 ≤ d i)
    (h0 : ∀ i, x i t0^2+y i t0^2+z i t0^2 ≤ d i^2)
    (hx : ∀ i u, HasDerivAt (x i) (-2*k i*y i u) u)
    (hy : ∀ i u, HasDerivAt (y i) (2*(k i*x i u-(m i*a u)*z i u)) u)
    (hz : ∀ i u, HasDerivAt (z i) (2*(m i*a u)*y i u) u)
    (hs : Summable (fun i => (|k i|+|m i| *M)*d i)) :
    |∑' i, (k i*z i t+m i*a t*x i t)| ≤ ∑' i, (|k i|+|m i| *M)*d i := by
  have hc : ∀ i u, |x i u| ≤ d i ∧ |y i u| ≤ d i ∧ |z i u| ≤ d i := by
    intro i u
    exact transported_components (x i) (y i) (z i) (fun v => m i*a v)
      (k i) t0 u (d i) (hd i) (h0 i) (hx i) (hy i) (hz i)
  exact GRFP.Admissible43.state_sum_bound k m d a x z M ha hd
    (fun i u => (hc i u).1) (fun i u => (hc i u).2.2) hs t

-- Cubic momentum majorant with bounded conformal geometry jets.
theorem cubic_majorant (k B : ℝ) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    B*(1+k+k^2+k^3) ≤ 4*B*(1+k^3) := by
  have h : k+k^2 ≤ 2*(1+k^3) := by
    by_cases h1 : k ≤ 1
    · have h2 := mul_le_mul_of_nonneg_left h1 hk
      nlinarith [pow_nonneg hk 3]
    · have h1' : 1 ≤ k := le_of_lt (lt_of_not_ge h1)
      have h2 := mul_le_mul_of_nonneg_left h1' hk
      have h3 := mul_le_mul_of_nonneg_left h2 hk
      nlinarith
  have hh := mul_le_mul_of_nonneg_left h hB
  nlinarith [mul_nonneg hB (pow_nonneg hk 3)]

-- A bounded correction from each mass-specific reference cannot hide a log.
theorem reference_log_inverse (P Q M N : ℝ) (r s : ℝ → ℝ)
    (hr : ∀ L, L < 0 → |r L| ≤ M)
    (hs : ∀ L, L < 0 → |s L| ≤ N)
    (he : ∀ L, L < 0 → P*L+r L=Q*L+s L) : P=Q := by
  apply GRFP.LogClosure40.bounded_log_inverse P Q (|M|+|N|) r s
  · intro L hL
    linarith [hr L hL, le_abs_self M, abs_nonneg N]
  · intro L hL
    linarith [hs L hL, le_abs_self N, abs_nonneg M]
  · exact he

end GRFP.Transport47
#print axioms GRFP.Transport47.norm_transport
#print axioms GRFP.Transport47.transported_components
#print axioms GRFP.Transport47.transported_energy_sum
#print axioms GRFP.Transport47.cubic_majorant
#print axioms GRFP.Transport47.reference_log_inverse

namespace GRFP.Closure47Expanded

-- Actual derivative chain, rather than formal jet substitution.
theorem transverse_derivative_two (x y z b : ℝ → ℝ) (k t : ℝ)
    (hy : HasDerivAt y (2*(k*x t-b t*z t)) t) :
    HasDerivAt (fun u => -2*k*y u) (-4*k^2*x t+4*k*b t*z t) t := by
  have hc : (-2*k)*(2*(k*x t-b t*z t)) =
      -4*k^2*x t+4*k*b t*z t := by ring
  rw [← hc]
  exact hy.const_mul (-2*k)

theorem transverse_derivative_three (x y z b : ℝ → ℝ) (k t db : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hz : HasDerivAt z (2*b t*y t) t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun u => -4*k^2*x u+4*k*b u*z u)
      (8*k*(k^2+b t^2)*y t+4*k*db*z t) t := by
  have hd := (hx.const_mul (-4*k^2)).add ((hb.mul hz).const_mul (4*k))
  have hf : (fun u => -4*k^2*x u+4*k*b u*z u) =
      (fun u => (-4*k^2)*x u+4*k*(b u*z u)) := by
    funext u
    ring
  rw [hf]
  have hc : (-4*k^2)*(-2*k*y t)+4*k*(db*z t+b t*(2*b t*y t)) =
      8*k*(k^2+b t^2)*y t+4*k*db*z t := by ring
  rw [← hc]
  exact hd

theorem energy_derivative_two (x y b1 : ℝ → ℝ) (k t b2 : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t) (hb : HasDerivAt b1 b2 t) :
    HasDerivAt (fun u => b1 u*x u) (b2*x t-2*k*b1 t*y t) t := by
  have hc : b2*x t+b1 t*(-2*k*y t) =
      b2*x t-2*k*b1 t*y t := by ring
  rw [← hc]
  exact hb.mul hx

theorem energy_derivative_three (x y z b b1 b2 : ℝ → ℝ) (k t b3 : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hy : HasDerivAt y (2*(k*x t-b t*z t)) t)
    (h1 : HasDerivAt b1 (b2 t) t) (h2 : HasDerivAt b2 b3 t) :
    HasDerivAt (fun u => b2 u*x u-2*k*b1 u*y u)
      (b3*x t-4*k*b2 t*y t+b1 t*(-4*k^2*x t+4*k*b t*z t)) t := by
  have hd := (h2.mul hx).sub ((h1.mul hy).const_mul (2*k))
  have hf : (fun u => b2 u*x u-2*k*b1 u*y u) =
      (fun u => b2 u*x u-2*k*(b1 u*y u)) := by
    funext u
    ring
  rw [hf]
  have hc : b3*x t+b2 t*(-2*k*y t)-2*k*(b2 t*y t+b1 t*(2*(k*x t-b t*z t))) =
      b3*x t-4*k*b2 t*y t+b1 t*(-4*k^2*x t+4*k*b t*z t) := by ring
  rw [← hc]
  exact hd

theorem energy_derivative_four (x y z b b1 b2 b3 : ℝ → ℝ) (k t b4 : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hy : HasDerivAt y (2*(k*x t-b t*z t)) t)
    (hz : HasDerivAt z (2*b t*y t) t)
    (hb : HasDerivAt b (b1 t) t)
    (h1 : HasDerivAt b1 (b2 t) t) (h2 : HasDerivAt b2 (b3 t) t)
    (h3 : HasDerivAt b3 b4 t) :
    HasDerivAt (fun u => b3 u*x u-4*k*b2 u*y u+
      b1 u*(-4*k^2*x u+4*k*b u*z u))
      ((b4-12*b2 t*k^2)*x t+(-6*b3 t*k+8*b1 t*k*(k^2+b t^2))*y t+
      (12*b2 t*k*b t+4*k*b1 t^2)*z t) t := by
  have h := transverse_derivative_three x y z b k t (b1 t) hx hz hb
  have hd := ((h3.mul hx).sub ((h2.mul hy).const_mul (4*k))).add (h1.mul h)
  have hf : (fun u => b3 u*x u-4*k*b2 u*y u+b1 u*(-4*k^2*x u+4*k*b u*z u)) =
      (fun u => b3 u*x u-4*k*(b2 u*y u)+b1 u*(-4*k^2*x u+4*k*b u*z u)) := by
    funext u
    ring
  rw [hf]
  have hc : b4*x t+b3 t*(-2*k*y t)-4*k*(b3 t*y t+b2 t*(2*(k*x t-b t*z t)))+
      (b2 t*(-4*k^2*x t+4*k*b t*z t)+b1 t*(8*k*(k^2+b t^2)*y t+4*k*b1 t*z t)) =
      (b4-12*b2 t*k^2)*x t+(-6*b3 t*k+8*b1 t*k*(k^2+b t^2))*y t+
      (12*b2 t*k*b t+4*k*b1 t^2)*z t := by ring
  rw [← hc]
  exact hd

-- Polynomial envelopes for the actual fourth derivative coefficients.
theorem fourth_x_bound (k b2 b4 M : ℝ) (_hk : 0 ≤ k) (_hM : 0 ≤ M)
    (h2 : |b2| ≤ M) (h4 : |b4| ≤ M) :
    |b4-12*b2*k^2| ≤ M*(1+12*k^2) := by
  calc
    |b4-12*b2*k^2| ≤ |b4|+|12*b2*k^2| := abs_sub _ _
    _ ≤ M*(1+12*k^2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12)]
      have h := mul_le_mul_of_nonneg_right h2 (sq_nonneg k)
      nlinarith only [h,h4]

theorem fourth_z_bound (k b b1 b2 M : ℝ) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hb : |b| ≤ M) (h1 : |b1| ≤ M) (h2 : |b2| ≤ M) :
    |12*b2*k*b+4*k*b1^2| ≤ 16*k*M^2 := by
  have hA : |b2| * |b| ≤ M*M := mul_le_mul h2 hb (abs_nonneg _) hM
  have hB : |b1| * |b1| ≤ M*M := mul_le_mul h1 h1 (abs_nonneg _) hM
  calc
    |12*b2*k*b+4*k*b1^2| ≤ |12*b2*k*b|+|4*k*b1^2| := abs_add_le _ _
    _ ≤ 16*k*M^2 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg hk, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      have hA' := mul_le_mul_of_nonneg_left hA hk
      have hB' := mul_le_mul_of_nonneg_left hB hk
      nlinarith only [hA', hB']

-- A finite difference of order four is bounded by four successive
-- increment estimates; this interface does not assume Taylor coefficients.
def inc (f : ℝ → ℝ) (h t : ℝ) : ℝ := f (t+h)-f t

theorem inc_four_identity (f : ℝ → ℝ) (h : ℝ) :
    inc (fun t => inc (fun s => inc (fun u => inc f h u) h s) h t) h h =
      GRFP.StateRegularity44.contrast f h := by
  unfold inc GRFP.StateRegularity44.contrast
  ring_nf

theorem inc_bound (f : ℝ → ℝ) (h t M : ℝ)
    (hf : ∀ u v, |f u-f v| ≤ M*|u-v|) :
    |inc f h t| ≤ M*|h| := by
  unfold inc
  convert hf (t+h) t using 1
  ring_nf

-- Shell multiplicities: an explicit summable majorant on natural shells.
theorem shell_weight (n : ℕ) :
    ((n:ℝ)+1)^2 / ((n:ℝ)+1)^4 = 1/((n:ℝ)+1)^2 := by
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem shell_telescope (n : ℕ) :
    1/((n:ℝ)+1)-1/((n:ℝ)+2) = 1/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

theorem shell_comparison (n : ℕ) :
    1/((n:ℝ)+1)^2 ≤ 2*(1/((n:ℝ)+1)-1/((n:ℝ)+2)) := by
  rw [shell_telescope]
  apply (div_le_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).2
  have hp : 0 < ((n:ℝ)+1)*((n:ℝ)+2) := by positivity
  field_simp
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

end GRFP.Closure47Expanded

#print axioms GRFP.Closure47Expanded.transverse_derivative_two
#print axioms GRFP.Closure47Expanded.transverse_derivative_three
#print axioms GRFP.Closure47Expanded.energy_derivative_two
#print axioms GRFP.Closure47Expanded.energy_derivative_three
#print axioms GRFP.Closure47Expanded.energy_derivative_four
#print axioms GRFP.Closure47Expanded.fourth_x_bound
#print axioms GRFP.Closure47Expanded.fourth_z_bound
#print axioms GRFP.Closure47Expanded.inc_four_identity
#print axioms GRFP.Closure47Expanded.inc_bound
#print axioms GRFP.Closure47Expanded.shell_weight
#print axioms GRFP.Closure47Expanded.shell_telescope
#print axioms GRFP.Closure47Expanded.shell_comparison

namespace GRFP.Closure51
open Set

-- Actual differentiation of a series on an open interval.
theorem mode_series_derivative {ι : Type*} (f g : ι → ℝ → ℝ)
    (w : ι → ℝ) (l r t : ℝ) (hw : Summable w)
    (hd : ∀ i u, u ∈ Ioo l r → HasDerivAt (f i) (g i u) u)
    (hb : ∀ i u, u ∈ Ioo l r → ‖g i u‖ ≤ w i)
    (ht : t ∈ Ioo l r) (hs : Summable (fun i => f i t)) :
    HasDerivAt (fun u => ∑' i, f i u) (∑' i, g i t) t := by
  exact hasDerivAt_tsum_of_isPreconnected hw isOpen_Ioo isPreconnected_Ioo hd hb ht hs ht

-- Four differentiations with summable envelopes, not formal jet identities.
theorem mode_series_four_derivatives {ι : Type*}
    (f g h j q : ι → ℝ → ℝ) (w1 w2 w3 w4 : ι → ℝ)
    (l r t : ℝ) (ht : t ∈ Ioo l r)
    (s1 : Summable w1) (s2 : Summable w2) (s3 : Summable w3) (s4 : Summable w4)
    (d1 : ∀ i u, u ∈ Ioo l r → HasDerivAt (f i) (g i u) u)
    (d2 : ∀ i u, u ∈ Ioo l r → HasDerivAt (g i) (h i u) u)
    (d3 : ∀ i u, u ∈ Ioo l r → HasDerivAt (h i) (j i u) u)
    (d4 : ∀ i u, u ∈ Ioo l r → HasDerivAt (j i) (q i u) u)
    (b1 : ∀ i u, u ∈ Ioo l r → ‖g i u‖ ≤ w1 i)
    (b2 : ∀ i u, u ∈ Ioo l r → ‖h i u‖ ≤ w2 i)
    (b3 : ∀ i u, u ∈ Ioo l r → ‖j i u‖ ≤ w3 i)
    (b4 : ∀ i u, u ∈ Ioo l r → ‖q i u‖ ≤ w4 i)
    (sf : Summable (fun i => f i t)) :
    HasDerivAt (fun u => ∑' i, f i u) (∑' i, g i t) t ∧
    HasDerivAt (fun u => ∑' i, g i u) (∑' i, h i t) t ∧
    HasDerivAt (fun u => ∑' i, h i u) (∑' i, j i t) t ∧
    HasDerivAt (fun u => ∑' i, j i u) (∑' i, q i t) t := by
  have sg : Summable (fun i => g i t) := Summable.of_norm_bounded s1 (fun i => b1 i t ht)
  have sh : Summable (fun i => h i t) := Summable.of_norm_bounded s2 (fun i => b2 i t ht)
  have sj : Summable (fun i => j i t) := Summable.of_norm_bounded s3 (fun i => b3 i t ht)
  exact ⟨mode_series_derivative f g w1 l r t s1 d1 b1 ht sf,
    mode_series_derivative g h w2 l r t s2 d2 b2 ht sg,
    mode_series_derivative h j w3 l r t s3 d3 b3 ht sh,
    mode_series_derivative j q w4 l r t s4 d4 b4 ht sj⟩

-- Mean value estimate on the actual interval of an increment.
theorem derivative_increment (f g : ℝ → ℝ) (B t h : ℝ)
    (hh : 0 ≤ h) (hd : ∀ u, HasDerivAt f (g u) u)
    (hb : ∀ u, |g u| ≤ B) : |f (t+h)-f t| ≤ B*h := by
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := g) (C := B)
    (a := t) (b := t+h) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hb x) (t+h)
    (show t+h ∈ Icc t (t+h) from ⟨by linarith, le_rfl⟩)
  rw [Real.norm_eq_abs, show t+h-t=h by ring] at hm
  exact hm

def delta (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t+h)-f t

theorem delta_derivative (f g : ℝ → ℝ) (h t : ℝ)
    (hd : ∀ u, HasDerivAt f (g u) u) :
    HasDerivAt (delta h f) (delta h g t) t := by
  unfold delta
  have hc : HasDerivAt (fun u : ℝ => u+h) 1 t := (hasDerivAt_id t).add_const h
  have hh : HasDerivAt (fun u : ℝ => f (u+h)) (g (t+h)) t := by
    have H := (hd (t+h)).comp t hc
    change HasDerivAt (fun u : ℝ => f (u+h)) (g (t+h) * 1) t at H
    rw [mul_one] at H
    exact H
  exact hh.sub (hd t)

theorem delta_bound (f g : ℝ → ℝ) (B h : ℝ) (hh : 0 ≤ h)
    (hd : ∀ u, HasDerivAt f (g u) u) (hb : ∀ u, |g u| ≤ B) :
    ∀ t, |delta h f t| ≤ B*h := by
  intro t
  exact derivative_increment f g B t h hh hd hb

-- Fourth finite difference bound derived from derivatives by four mean value steps.
theorem fourth_difference_bound (f g j p q : ℝ → ℝ) (B h : ℝ) (hh : 0 ≤ h)
    (d1 : ∀ u, HasDerivAt f (g u) u) (d2 : ∀ u, HasDerivAt g (j u) u)
    (d3 : ∀ u, HasDerivAt j (p u) u) (d4 : ∀ u, HasDerivAt p (q u) u)
    (hb : ∀ u, |q u| ≤ B) (t : ℝ) :
    |delta h (delta h (delta h (delta h f))) t| ≤ B*h^4 := by
  have b1 := delta_bound p q B h hh d4 hb
  have b2 := delta_bound (delta h j) (delta h p) (B*h) h hh
    (fun u => delta_derivative j p h u d3) b1
  have b3 := delta_bound (delta h (delta h g)) (delta h (delta h j)) (B*h*h) h hh
    (fun u => delta_derivative (delta h g) (delta h j) h u
      (fun v => delta_derivative g j h v d2)) b2
  have b4 := delta_bound (delta h (delta h (delta h f))) (delta h (delta h (delta h g)))
    (B*h*h*h) h hh (fun u => delta_derivative (delta h (delta h f)) (delta h (delta h g)) h u
      (fun v => delta_derivative (delta h f) (delta h g) h v
        (fun s => delta_derivative f g h s d1))) b3 t
  calc
    _ ≤ B*h*h*h*h := b4
    _ = B*h^4 := by ring

theorem fourth_contrast_bound (f g j p q : ℝ → ℝ) (B h : ℝ) (hh : 0 ≤ h)
    (d1 : ∀ u, HasDerivAt f (g u) u) (d2 : ∀ u, HasDerivAt g (j u) u)
    (d3 : ∀ u, HasDerivAt j (p u) u) (d4 : ∀ u, HasDerivAt p (q u) u)
    (hb : ∀ u, |q u| ≤ B) : |GRFP.Hadamard46.D f h| ≤ B*h^4 := by
  have he : delta h (delta h (delta h (delta h f))) h = GRFP.Hadamard46.D f h := by
    unfold delta GRFP.Hadamard46.D GRFP.StateRegularity44.contrast
    ring_nf
  rw [← he]
  exact fourth_difference_bound f g j p q B h hh d1 d2 d3 d4 hb h

-- Negative attack: maximally mixed modes cannot form a pure mode covariance.
theorem mixed_not_pure : ¬ ((0:ℝ)^2+0^2+0^2=1) := by norm_num

-- The collision survives adding identical reference contributions, but not arbitrary ones.
theorem common_reference_collision (a R : ℝ) :
    GRFP.MainClosure42.energyAValue a+R=GRFP.MainClosure42.energyBValue a+R := by
  rw [GRFP.MainClosure42.energyA, GRFP.MainClosure42.energyB]

theorem reference_gap_exact (a R S : ℝ) :
    (GRFP.MainClosure42.energyAValue a+R)-(GRFP.MainClosure42.energyBValue a+S)=R-S := by
  rw [GRFP.MainClosure42.energyA, GRFP.MainClosure42.energyB]
  ring

theorem reference_gap_necessary (a R S : ℝ)
    (he : GRFP.MainClosure42.energyAValue a+R=GRFP.MainClosure42.energyBValue a+S) : R=S := by
  have h := reference_gap_exact a R S
  linarith

end GRFP.Closure51
#print axioms GRFP.Closure51.mode_series_derivative
#print axioms GRFP.Closure51.mode_series_four_derivatives
#print axioms GRFP.Closure51.derivative_increment
#print axioms GRFP.Closure51.delta_derivative
#print axioms GRFP.Closure51.delta_bound
#print axioms GRFP.Closure51.fourth_difference_bound
#print axioms GRFP.Closure51.fourth_contrast_bound
#print axioms GRFP.Closure51.mixed_not_pure
#print axioms GRFP.Closure51.common_reference_collision
#print axioms GRFP.Closure51.reference_gap_exact
#print axioms GRFP.Closure51.reference_gap_necessary

namespace GRFP.Closure52
open Set

-- A single summable envelope suffices for all four differentiations.
theorem common_envelope_series {ι : Type*} (f g j p q : ι → ℝ → ℝ)
    (w : ι → ℝ) (l r t : ℝ) (ht : t ∈ Ioo l r) (sw : Summable w)
    (d1 : ∀ i u, u ∈ Ioo l r → HasDerivAt (f i) (g i u) u)
    (d2 : ∀ i u, u ∈ Ioo l r → HasDerivAt (g i) (j i u) u)
    (d3 : ∀ i u, u ∈ Ioo l r → HasDerivAt (j i) (p i u) u)
    (d4 : ∀ i u, u ∈ Ioo l r → HasDerivAt (p i) (q i u) u)
    (b1 : ∀ i u, u ∈ Ioo l r → ‖g i u‖ ≤ w i)
    (b2 : ∀ i u, u ∈ Ioo l r → ‖j i u‖ ≤ w i)
    (b3 : ∀ i u, u ∈ Ioo l r → ‖p i u‖ ≤ w i)
    (b4 : ∀ i u, u ∈ Ioo l r → ‖q i u‖ ≤ w i)
    (sf : Summable (fun i => f i t)) :
    HasDerivAt (fun u => ∑' i, f i u) (∑' i, g i t) t ∧
    HasDerivAt (fun u => ∑' i, g i u) (∑' i, j i t) t ∧
    HasDerivAt (fun u => ∑' i, j i u) (∑' i, p i t) t ∧
    HasDerivAt (fun u => ∑' i, p i u) (∑' i, q i t) t := by
  exact GRFP.Closure51.mode_series_four_derivatives f g j p q w w w w l r t ht
    sw sw sw sw d1 d2 d3 d4 b1 b2 b3 b4 sf

-- Independent smooth reference corrections cannot cancel a logarithmic contrast.
theorem regular_reference_contrast_inverse (P Q A B M N : ℝ)
    (f g j p q F G J R S : ℝ → ℝ)
    (d1 : ∀ u, HasDerivAt f (g u) u) (d2 : ∀ u, HasDerivAt g (j u) u)
    (d3 : ∀ u, HasDerivAt j (p u) u) (d4 : ∀ u, HasDerivAt p (q u) u)
    (e1 : ∀ u, HasDerivAt F (G u) u) (e2 : ∀ u, HasDerivAt G (J u) u)
    (e3 : ∀ u, HasDerivAt J (R u) u) (e4 : ∀ u, HasDerivAt R (S u) u)
    (hm : ∀ u, |q u| ≤ M) (hn : ∀ u, |S u| ≤ N)
    (he : ∀ t, 0 < t → t < 1 →
      t^4*(24*P*Real.log t+A)+GRFP.Hadamard46.D f t =
      t^4*(24*Q*Real.log t+B)+GRFP.Hadamard46.D F t) : P=Q := by
  let r : ℝ → ℝ := fun L => GRFP.Hadamard46.D f (Real.exp L)/(Real.exp L)^4
  let s : ℝ → ℝ := fun L => GRFP.Hadamard46.D F (Real.exp L)/(Real.exp L)^4
  have hr : ∀ L, L < 0 → |r L| ≤ M := by
    intro L _
    have hp := Real.exp_pos L
    dsimp [r]
    rw [abs_div, abs_of_pos (pow_pos hp 4)]
    exact (div_le_iff₀ (pow_pos hp 4)).2
      (GRFP.Closure51.fourth_contrast_bound f g j p q M (Real.exp L) hp.le d1 d2 d3 d4 hm)
  have hs : ∀ L, L < 0 → |s L| ≤ N := by
    intro L _
    have hp := Real.exp_pos L
    dsimp [s]
    rw [abs_div, abs_of_pos (pow_pos hp 4)]
    exact (div_le_iff₀ (pow_pos hp 4)).2
      (GRFP.Closure51.fourth_contrast_bound F G J R S N (Real.exp L) hp.le e1 e2 e3 e4 hn)
  apply GRFP.Hadamard46.independent_reference_inverse P Q A B (|M|+|N|) r s
  · intro L hL
    linarith [hr L hL, le_abs_self M, abs_nonneg N]
  · intro L hL
    linarith [hs L hL, le_abs_self N, abs_nonneg M]
  · intro L hL
    have hp := Real.exp_pos L
    have ht : Real.exp L < 1 := by simpa using Real.exp_lt_exp.mpr hL
    have h := he (Real.exp L) hp ht
    rw [Real.log_exp] at h
    dsimp [r,s]
    field_simp [hp.ne']
    linear_combination h

end GRFP.Closure52
#print axioms GRFP.Closure52.common_envelope_series
#print axioms GRFP.Closure52.regular_reference_contrast_inverse

namespace GRFP.Closure53
open Set

-- Opposite pure covariances evolve under exactly the same generator.
theorem antipodal_evolution (x y z b : ℝ → ℝ) (k t : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hy : HasDerivAt y (2*(k*x t-b t*z t)) t)
    (hz : HasDerivAt z (2*b t*y t) t) :
    HasDerivAt (fun u => -x u) (-2*k*(-y t)) t ∧
    HasDerivAt (fun u => -y u) (2*(k*(-x t)-b t*(-z t))) t ∧
    HasDerivAt (fun u => -z u) (2*b t*(-y t)) t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show -2*k*(-y t) = -(-2*k*y t) by ring]
    exact hx.neg
  · rw [show 2*(k*(-x t)-b t*(-z t)) = -(2*(k*x t-b t*z t)) by ring]
    exact hy.neg
  · rw [show 2*b t*(-y t) = -(2*b t*y t) by ring]
    exact hz.neg

theorem pure_transport (x y z b : ℝ → ℝ) (k t0 t : ℝ)
    (h0 : x t0*x t0+y t0*y t0+z t0*z t0=1)
    (hx : ∀ u, HasDerivAt x (-2*k*y u) u)
    (hy : ∀ u, HasDerivAt y (2*(k*x u-b u*z u)) u)
    (hz : ∀ u, HasDerivAt z (2*b u*y u) u) :
    x t*x t+y t*y t+z t*z t=1 := by
  rw [GRFP.Transport47.norm_transport x y z b k t0 t hx hy hz, h0]

theorem antipodal_purity (x y z : ℝ) (h : x*x+y*y+z*z=1) :
    (-x)*(-x)+(-y)*(-y)+(-z)*(-z)=1 := by nlinarith only [h]

-- Purity alone cannot remove a collision when two independent copies are allowed.
theorem antipodal_energy (u k b x z : ℝ) :
    (u+k*z+b*x)+(u+k*(-z)+b*(-x))=2*u := by ring

theorem antipodal_work (b1 x : ℝ) : b1*x+b1*(-x)=0 := by ring

theorem doubled_collision (a v : ℝ) :
    2*GRFP.MainClosure42.energyAValue a=2*GRFP.MainClosure42.energyBValue a ∧
    2*((GRFP.MainClosure42.moment2A*v^2+GRFP.MainClosure42.moment4A*a^4)*Real.log a)=
    2*((GRFP.MainClosure42.moment2B*v^2+GRFP.MainClosure42.moment4B*a^4)*Real.log a) ∧
    2*GRFP.MainClosure42.moment6A ≠ 2*GRFP.MainClosure42.moment6B := by
  refine ⟨?_, ?_, ?_⟩
  · rw [GRFP.MainClosure42.same_energy]
  · rw [GRFP.MainClosure42.same_log_channel]
  · intro h
    apply GRFP.MainClosure42.moment6_distinct
    linarith only [h]

-- A transported component envelope controls all actual derivative orders.
def E0 (k b x z : ℝ) := k*z+b*x
def E1 (b1 x : ℝ) := b1*x
def E2 (k b1 b2 x y : ℝ) := b2*x-2*k*b1*y
def E3 (k b b1 b2 b3 x y z : ℝ) :=
  b3*x-4*k*b2*y+b1*(-4*k^2*x+4*k*b*z)
def E4 (k b b1 b2 b3 b4 x y z : ℝ) :=
  (b4-12*b2*k^2)*x+(-6*b3*k+8*b1*k*(k^2+b^2))*y+
  (12*b2*k*b+4*k*b1^2)*z

theorem actual_mode_chain (x y z b b1 b2 b3 b4 : ℝ → ℝ) (k t : ℝ)
    (hx : HasDerivAt x (-2*k*y t) t)
    (hy : HasDerivAt y (2*(k*x t-b t*z t)) t)
    (hz : HasDerivAt z (2*b t*y t) t)
    (hb : HasDerivAt b (b1 t) t)
    (h1 : HasDerivAt b1 (b2 t) t) (h2 : HasDerivAt b2 (b3 t) t)
    (h3 : HasDerivAt b3 (b4 t) t) :
    HasDerivAt (fun u => E0 k (b u) (x u) (z u)) (E1 (b1 t) (x t)) t ∧
    HasDerivAt (fun u => E1 (b1 u) (x u)) (E2 k (b1 t) (b2 t) (x t) (y t)) t ∧
    HasDerivAt (fun u => E2 k (b1 u) (b2 u) (x u) (y u))
      (E3 k (b t) (b1 t) (b2 t) (b3 t) (x t) (y t) (z t)) t ∧
    HasDerivAt (fun u => E3 k (b u) (b1 u) (b2 u) (b3 u) (x u) (y u) (z u))
      (E4 k (b t) (b1 t) (b2 t) (b3 t) (b4 t) (x t) (y t) (z t)) t := by
  exact ⟨GRFP.StateRegularity44.work_derivative x z b t k (y t) (b1 t) hx hz hb,
    GRFP.Closure47Expanded.energy_derivative_two x y b1 k t (b2 t) hx h1,
    GRFP.Closure47Expanded.energy_derivative_three x y z b b1 b2 k t (b3 t) hx hy h1 h2,
    GRFP.Closure47Expanded.energy_derivative_four x y z b b1 b2 b3 k t (b4 t) hx hy hz hb h1 h2 h3⟩

-- The initial slice, rather than the singular endpoint, fixes the envelope.
theorem transported_fourth_bound (x y z b b1 b2 b3 b4 : ℝ → ℝ) (k t0 t d : ℝ)
    (hd : 0 ≤ d) (h0 : x t0^2+y t0^2+z t0^2 ≤ d^2)
    (hx : ∀ u, HasDerivAt x (-2*k*y u) u)
    (hy : ∀ u, HasDerivAt y (2*(k*x u-b u*z u)) u)
    (hz : ∀ u, HasDerivAt z (2*b u*y u) u) :
    |E4 k (b t) (b1 t) (b2 t) (b3 t) (b4 t) (x t) (y t) (z t)| ≤
    (|b4 t-12*b2 t*k^2|+|(-6*b3 t*k+8*b1 t*k*(k^2+b t^2))|+
      |12*b2 t*k*b t+4*k*(b1 t)^2|)*d := by
  obtain ⟨hX,hY,hZ⟩ := GRFP.Transport47.transported_components x y z b k t0 t d hd h0 hx hy hz
  exact GRFP.StateRegularity44.linear_majorant _ _ _ _ _ _ _ hX hY hZ

-- All four derivatives of the actual state series, with one envelope.
theorem actual_state_series {ι : Type*} (k w : ι → ℝ)
    (x y z b b1 b2 b3 b4 : ι → ℝ → ℝ) (l r t : ℝ)
    (ht : t ∈ Ioo l r) (sw : Summable w)
    (hx : ∀ i u, HasDerivAt (x i) (-2*k i*y i u) u)
    (hy : ∀ i u, HasDerivAt (y i) (2*(k i*x i u-b i u*z i u)) u)
    (hz : ∀ i u, HasDerivAt (z i) (2*b i u*y i u) u)
    (hb : ∀ i u, HasDerivAt (b i) (b1 i u) u)
    (h1 : ∀ i u, HasDerivAt (b1 i) (b2 i u) u)
    (h2 : ∀ i u, HasDerivAt (b2 i) (b3 i u) u)
    (h3 : ∀ i u, HasDerivAt (b3 i) (b4 i u) u)
    (B1 : ∀ i u, u ∈ Ioo l r → ‖E1 (b1 i u) (x i u)‖ ≤ w i)
    (B2 : ∀ i u, u ∈ Ioo l r → ‖E2 (k i) (b1 i u) (b2 i u) (x i u) (y i u)‖ ≤ w i)
    (B3 : ∀ i u, u ∈ Ioo l r → ‖E3 (k i) (b i u) (b1 i u) (b2 i u) (b3 i u) (x i u) (y i u) (z i u)‖ ≤ w i)
    (B4 : ∀ i u, u ∈ Ioo l r → ‖E4 (k i) (b i u) (b1 i u) (b2 i u) (b3 i u) (b4 i u) (x i u) (y i u) (z i u)‖ ≤ w i)
    (sf : Summable (fun i => E0 (k i) (b i t) (x i t) (z i t))) :
    HasDerivAt (fun u => ∑' i, E0 (k i) (b i u) (x i u) (z i u))
      (∑' i, E1 (b1 i t) (x i t)) t ∧
    HasDerivAt (fun u => ∑' i, E1 (b1 i u) (x i u))
      (∑' i, E2 (k i) (b1 i t) (b2 i t) (x i t) (y i t)) t ∧
    HasDerivAt (fun u => ∑' i, E2 (k i) (b1 i u) (b2 i u) (x i u) (y i u))
      (∑' i, E3 (k i) (b i t) (b1 i t) (b2 i t) (b3 i t) (x i t) (y i t) (z i t)) t ∧
    HasDerivAt (fun u => ∑' i, E3 (k i) (b i u) (b1 i u) (b2 i u) (b3 i u) (x i u) (y i u) (z i u))
      (∑' i, E4 (k i) (b i t) (b1 i t) (b2 i t) (b3 i t) (b4 i t) (x i t) (y i t) (z i t)) t := by
  have H := fun i u => actual_mode_chain (x i) (y i) (z i) (b i) (b1 i) (b2 i) (b3 i) (b4 i)
    (k i) u (hx i u) (hy i u) (hz i u) (hb i u) (h1 i u) (h2 i u) (h3 i u)
  apply GRFP.Closure52.common_envelope_series _ _ _ _ _ w l r t ht sw
  · exact fun i u _ => (H i u).1
  · exact fun i u _ => (H i u).2.1
  · exact fun i u _ => (H i u).2.2.1
  · exact fun i u _ => (H i u).2.2.2
  · exact B1
  · exact B2
  · exact B3
  · exact B4
  · exact sf

end GRFP.Closure53
#print axioms GRFP.Closure53.antipodal_evolution
#print axioms GRFP.Closure53.pure_transport
#print axioms GRFP.Closure53.antipodal_purity
#print axioms GRFP.Closure53.antipodal_energy
#print axioms GRFP.Closure53.antipodal_work
#print axioms GRFP.Closure53.doubled_collision
#print axioms GRFP.Closure53.actual_mode_chain
#print axioms GRFP.Closure53.transported_fourth_bound
#print axioms GRFP.Closure53.actual_state_series

namespace GRFP.Closure54
open Set

-- The same cubic envelope controls all four derivative orders, without
-- assuming a separate bound for each derivative of the state energy.
theorem cubic_dominates (k : ℝ) (hk : 0 ≤ k) :
    k ≤ 1+k^3 ∧ k^2 ≤ 1+k^3 := by
  by_cases h : k ≤ 1
  · have h2 := mul_le_mul_of_nonneg_left h hk
    constructor <;> nlinarith [pow_nonneg hk 3]
  · have h1 : 1 ≤ k := le_of_lt (lt_of_not_ge h)
    have h2 := mul_le_mul_of_nonneg_left h1 hk
    have h3 := mul_le_mul_of_nonneg_left h2 hk
    constructor <;> linarith

-- Uniform geometry jets imply a summable fourth derivative envelope.
theorem fourth_envelope (k b b1 b2 b3 b4 x y z d M : ℝ)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hb : |b| ≤ M) (h1 : |b1| ≤ M) (h2 : |b2| ≤ M)
    (h3 : |b3| ≤ M) (h4 : |b4| ≤ M)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) :
    |GRFP.Closure53.E4 k b b1 b2 b3 b4 x y z| ≤
      (27*M+16*M^2+8*M^3)*(1+k^3)*d := by
  obtain ⟨hk1,hk2⟩ := cubic_dominates k hk
  have hbs : b^2 ≤ M^2 := by
    rw [abs_le] at hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ M + b by linarith [hb.1])]
  have h1s : b1^2 ≤ M^2 := by
    rw [abs_le] at h1
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.2) (show 0 ≤ M + b1 by linarith [h1.1])]
  have hA : |b4-12*b2*k^2| ≤ M+12*M*k^2 := by
    calc
      _ ≤ |b4|+|12*b2*k^2| := abs_sub _ _
      _ ≤ M+12*M*k^2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12), abs_of_nonneg (sq_nonneg k)]
        gcongr
  have hB : |(-6*b3*k+8*b1*k*(k^2+b^2))| ≤ 6*M*k+8*M*k*(k^2+M^2) := by
    calc
      _ ≤ |(-6*b3*k)|+|8*b1*k*(k^2+b^2)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        norm_num [abs_of_nonneg hk, abs_of_nonneg (add_nonneg (sq_nonneg k) (sq_nonneg b))]
        gcongr
  have hC : |12*b2*k*b+4*k*b1^2| ≤ 16*M^2*k := by
    calc
      _ ≤ |12*b2*k*b|+|4*k*b1^2| := abs_add_le _ _
      _ ≤ 12*M*k*M+4*k*M^2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        norm_num [abs_of_nonneg hk, abs_of_nonneg (sq_nonneg b1)]
        gcongr
      _ = _ := by ring
  have H := GRFP.StateRegularity44.linear_majorant (b4-12*b2*k^2)
    (-6*b3*k+8*b1*k*(k^2+b^2)) (12*b2*k*b+4*k*b1^2) x y z d hx hy hz
  unfold GRFP.Closure53.E4
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ hd
  have hsum := add_le_add (add_le_add hA hB) hC
  apply hsum.trans
  nlinarith [mul_le_mul_of_nonneg_left hk1 (show 0 ≤ 6*M+8*M^3+16*M^2 by positivity),
    mul_le_mul_of_nonneg_left hk2 (show 0 ≤ 12*M by positivity), mul_nonneg hM (pow_nonneg hk 3)]

-- A cubic weighted initial envelope suffices for the fourth-order sum.
theorem fourth_series_bound {ι : Type*} (k d : ι → ℝ)
    (b b1 b2 b3 b4 x y z : ι → ℝ) (M : ℝ)
    (hk : ∀ i, 0 ≤ k i) (hd : ∀ i, 0 ≤ d i) (hM : 0 ≤ M)
    (hb : ∀ i, |b i| ≤ M) (h1 : ∀ i, |b1 i| ≤ M) (h2 : ∀ i, |b2 i| ≤ M)
    (h3 : ∀ i, |b3 i| ≤ M) (h4 : ∀ i, |b4 i| ≤ M)
    (hx : ∀ i, |x i| ≤ d i) (hy : ∀ i, |y i| ≤ d i) (hz : ∀ i, |z i| ≤ d i)
    (hs : Summable (fun i => (1+k i^3)*d i)) :
    Summable (fun i => GRFP.Closure53.E4 (k i) (b i) (b1 i) (b2 i) (b3 i) (b4 i) (x i) (y i) (z i)) := by
  apply Summable.of_norm_bounded (g := fun i => (27*M+16*M^2+8*M^3)*((1+k i^3)*d i)) (hs.mul_left _)
  intro i
  rw [Real.norm_eq_abs, ← mul_assoc]
  exact fourth_envelope _ _ _ _ _ _ _ _ _ _ _ (hk i) (hd i) hM (hb i) (h1 i) (h2 i) (h3 i) (h4 i) (hx i) (hy i) (hz i)

end GRFP.Closure54
#print axioms GRFP.Closure54.cubic_dominates
#print axioms GRFP.Closure54.fourth_envelope
#print axioms GRFP.Closure54.fourth_series_bound

namespace GRFP.FHTBridge56
open FHTNTorusLattice FHTNTorusFourier FHTNTorusCriterion FHTLCompletion FHTLSeries
open scoped BigOperators Matrix.Norms.L2Operator

-- Use the actual certified torus Fourier converse, not a new decay axiom.
theorem smooth_sample_moments {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l)
    (hs : SmoothPhysicalCoefficients G θ l) (p : ℕ) :
    Summable (fun m : Mode => (1+sampleK θ l m)^p*sampledError G θ l m) :=
  sampled_weighted_summable G θ hθ l hl (smooth_to_rapid G θ l hl hs) p

-- A bounded extraction of the Bloch distance from the sampled matrix
-- suffices. The physical identification is deliberately explicit.
theorem extracted_cubic_moment {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l)
    (hs : SmoothPhysicalCoefficients G θ l) (d : Mode → ℝ) (B : ℝ)
    (hd : ∀ i, 0 ≤ d i) (_hB : 0 ≤ B)
    (he : ∀ i, d i ≤ B*sampledError G θ l i) :
    Summable (fun i => (1+(sampleK θ l i)^3)*d i) := by
  apply Summable.of_nonneg_of_le _ _ ((smooth_sample_moments G θ l hθ hl hs 3).mul_left B)
  · intro i
    have hk := sampleK_nonnegative θ l hl i
    exact mul_nonneg (add_nonneg (by norm_num) (pow_nonneg hk 3)) (hd i)
  · intro i
    have hk := sampleK_nonnegative θ l hl i
    have hp : 1+(sampleK θ l i)^3 ≤ (1+sampleK θ l i)^3 := by
      nlinarith [sq_nonneg (sampleK θ l i)]
    calc
      _ ≤ (1+sampleK θ l i)^3*d i := mul_le_mul_of_nonneg_right hp (hd i)
      _ ≤ (1+sampleK θ l i)^3*(B*sampledError G θ l i) :=
        mul_le_mul_of_nonneg_left (he i) (pow_nonneg (by linarith) 3)
      _ = _ := by ring

-- Fourth derivative summability now follows from smooth FHT data and
-- bounded extraction, without a separate weighted summability premise.
theorem smooth_fourth_series {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l)
    (hs : SmoothPhysicalCoefficients G θ l) (d : Mode → ℝ) (B H : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (he : ∀ i, d i ≤ B*sampledError G θ l i)
    (b b1 b2 b3 b4 x y z : Mode → ℝ)
    (hb : ∀ i, |b i| ≤ H) (h1 : ∀ i, |b1 i| ≤ H)
    (h2 : ∀ i, |b2 i| ≤ H) (h3 : ∀ i, |b3 i| ≤ H)
    (h4 : ∀ i, |b4 i| ≤ H)
    (hx : ∀ i, |x i| ≤ d i) (hy : ∀ i, |y i| ≤ d i) (hz : ∀ i, |z i| ≤ d i) :
    Summable (fun i => GRFP.Closure53.E4 (sampleK θ l i) (b i) (b1 i) (b2 i) (b3 i) (b4 i) (x i) (y i) (z i)) :=
  GRFP.Closure54.fourth_series_bound (sampleK θ l) d b b1 b2 b3 b4 x y z H
    (sampleK_nonnegative θ l hl) hd hH hb h1 h2 h3 h4 hx hy hz
    (extracted_cubic_moment G θ l hθ hl hs d B hd hB he)

end GRFP.FHTBridge56
#print axioms GRFP.FHTBridge56.smooth_sample_moments
#print axioms GRFP.FHTBridge56.extracted_cubic_moment
#print axioms GRFP.FHTBridge56.smooth_fourth_series

namespace GRFP.FHTBridge57
open Set
open FHTNTorusLattice FHTNTorusFourier FHTNTorusCriterion FHTLCompletion FHTLSeries FHTMResonance
open scoped Matrix.Norms.L2Operator

-- Exact extraction from the actual FHT projector norm.
theorem projector_initial_distance (x y z u v w : ℝ) :
    (x-u)^2+(y-v)^2+(z-w)^2 =
      (2*‖FHTProjector.proj x y z-FHTProjector.proj u v w‖)^2 := by
  have h := FHTKClosure.proj_distance_sq x y z u v w
  rw [mul_pow]
  nlinarith only [h]

-- Identification with the sampled FHT matrices removes the extraction inequality.
theorem sampled_initial_distance {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ) (i : Mode)
    (x y z u v w : ℝ)
    (hp : selected G (sampleK θ l i) = FHTProjector.proj x y z)
    (hq : reference G (sampleK θ l i) = FHTProjector.proj u v w) :
    (x-u)^2+(y-v)^2+(z-w)^2 = (2*sampledError G θ l i)^2 := by
  unfold sampledError
  rw [hp,hq]
  exact projector_initial_distance x y z u v w

-- The initial norm envelope is now obtained without an independent extraction premise.
theorem exact_cubic_moment {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l)
    (hs : SmoothPhysicalCoefficients G θ l) :
    Summable (fun i : Mode => (1+(sampleK θ l i)^3)*(2*sampledError G θ l i)) := by
  apply GRFP.FHTBridge56.extracted_cubic_moment G θ l hθ hl hs _ 2
  · intro i
    unfold sampledError
    positivity
  · norm_num
  · intro i
    exact le_refl _

-- Actual FHT matrix identification on one slice, followed by exact Bloch transport.
theorem matrix_transport {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ) (i : Mode)
    (x y z b : ℝ → ℝ) (u v w t0 t : ℝ)
    (hp : selected G (sampleK θ l i) = FHTProjector.proj (x t0+u) (y t0+v) (z t0+w))
    (hq : reference G (sampleK θ l i) = FHTProjector.proj u v w)
    (hx : ∀ s, HasDerivAt x (-2*sampleK θ l i*y s) s)
    (hy : ∀ s, HasDerivAt y (2*(sampleK θ l i*x s-b s*z s)) s)
    (hz : ∀ s, HasDerivAt z (2*b s*y s) s) :
    |x t| ≤ 2*sampledError G θ l i ∧ |y t| ≤ 2*sampledError G θ l i ∧
      |z t| ≤ 2*sampledError G θ l i := by
  have h := sampled_initial_distance G θ l i (x t0+u) (y t0+v) (z t0+w) u v w hp hq
  have h0 : x t0^2+y t0^2+z t0^2 ≤ (2*sampledError G θ l i)^2 := by
    ring_nf at h ⊢
    exact h.le
  apply GRFP.Transport47.transported_components x y z b (sampleK θ l i) t0 t _ _ h0 hx hy hz
  unfold sampledError
  positivity

-- The compact-interval estimate used in FHT N223, independently imported
-- as a short proof, without assuming the newer universe existence theorem.
theorem compact_jet_bound (f : ℝ → ℝ) (e : ℝ)
    (h : ContinuousOn f (Set.Icc 0 e)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 e, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC t ht).trans (le_max_left _ _)

-- One compact geometric bound for all five jets.
theorem compact_geometry_envelope (b b1 b2 b3 b4 : ℝ → ℝ) (e : ℝ)
    (h0 : ContinuousOn b (Set.Icc 0 e)) (h1 : ContinuousOn b1 (Set.Icc 0 e))
    (h2 : ContinuousOn b2 (Set.Icc 0 e)) (h3 : ContinuousOn b3 (Set.Icc 0 e))
    (h4 : ContinuousOn b4 (Set.Icc 0 e)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Set.Icc 0 e,
      |b t| ≤ H ∧ |b1 t| ≤ H ∧ |b2 t| ≤ H ∧ |b3 t| ≤ H ∧ |b4 t| ≤ H := by
  obtain ⟨C0,p0,q0⟩ := compact_jet_bound b e h0
  obtain ⟨C1,p1,q1⟩ := compact_jet_bound b1 e h1
  obtain ⟨C2,p2,q2⟩ := compact_jet_bound b2 e h2
  obtain ⟨C3,p3,q3⟩ := compact_jet_bound b3 e h3
  obtain ⟨C4,p4,q4⟩ := compact_jet_bound b4 e h4
  refine ⟨C0+C1+C2+C3+C4, by linarith, fun t ht => ?_⟩
  exact ⟨by linarith [q0 t ht], by linarith [q1 t ht], by linarith [q2 t ht],
    by linarith [q3 t ht], by linarith [q4 t ht]⟩

-- Combine actual sampled matrices, smooth physical data, transport and
-- the compact geometric envelope. No independent decay or jet bounds.
theorem transported_fourth_summable {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l) (hs : SmoothPhysicalCoefficients G θ l)
    (x y z : Mode → ℝ → ℝ) (u v w : Mode → ℝ)
    (b b1 b2 b3 b4 : ℝ → ℝ) (e t0 t : ℝ) (ht : t ∈ Set.Icc 0 e)
    (hp : ∀ i, selected G (sampleK θ l i) = FHTProjector.proj (x i t0+u i) (y i t0+v i) (z i t0+w i))
    (hq : ∀ i, reference G (sampleK θ l i) = FHTProjector.proj (u i) (v i) (w i))
    (hx : ∀ i s, HasDerivAt (x i) (-2*sampleK θ l i*y i s) s)
    (hy : ∀ i s, HasDerivAt (y i) (2*(sampleK θ l i*x i s-b s*z i s)) s)
    (hz : ∀ i s, HasDerivAt (z i) (2*b s*y i s) s)
    (h0 : ContinuousOn b (Set.Icc 0 e)) (h1 : ContinuousOn b1 (Set.Icc 0 e))
    (h2 : ContinuousOn b2 (Set.Icc 0 e)) (h3 : ContinuousOn b3 (Set.Icc 0 e))
    (h4 : ContinuousOn b4 (Set.Icc 0 e)) :
    Summable (fun i => GRFP.Closure53.E4 (sampleK θ l i) (b t) (b1 t) (b2 t) (b3 t) (b4 t)
      (x i t) (y i t) (z i t)) := by
  obtain ⟨H,hH,hB⟩ := compact_geometry_envelope b b1 b2 b3 b4 e h0 h1 h2 h3 h4
  obtain ⟨B0,B1,B2,B3,B4⟩ := hB t ht
  have hc := fun i => matrix_transport G θ l i (x i) (y i) (z i) b (u i) (v i) (w i) t0 t
    (hp i) (hq i) (hx i) (hy i) (hz i)
  exact GRFP.Closure54.fourth_series_bound (sampleK θ l) (fun i => 2*sampledError G θ l i)
    (fun _ => b t) (fun _ => b1 t) (fun _ => b2 t) (fun _ => b3 t) (fun _ => b4 t)
    (fun i => x i t) (fun i => y i t) (fun i => z i t) H
    (sampleK_nonnegative θ l hl) (fun i => by unfold sampledError; positivity) hH
    (fun _ => B0) (fun _ => B1) (fun _ => B2) (fun _ => B3) (fun _ => B4)
    (fun i => (hc i).1) (fun i => (hc i).2.1) (fun i => (hc i).2.2)
    (exact_cubic_moment G θ l hθ hl hs)

end GRFP.FHTBridge57
#print axioms GRFP.FHTBridge57.projector_initial_distance
#print axioms GRFP.FHTBridge57.sampled_initial_distance
#print axioms GRFP.FHTBridge57.exact_cubic_moment
#print axioms GRFP.FHTBridge57.matrix_transport
#print axioms GRFP.FHTBridge57.compact_jet_bound
#print axioms GRFP.FHTBridge57.compact_geometry_envelope
#print axioms GRFP.FHTBridge57.transported_fourth_summable

namespace GRFP.Closure58
open Set
open GRFP.Closure53

-- One envelope for the lower derivatives, including the energy itself.
theorem lower_envelopes (k b b1 b2 b3 x y z d H : ℝ)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hb : |b| ≤ H) (h1 : |b1| ≤ H) (h2 : |b2| ≤ H) (h3 : |b3| ≤ H)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) :
    |E0 k b x z| ≤ (1+H)*(1+k^3)*d ∧
    |E1 b1 x| ≤ H*(1+k^3)*d ∧
    |E2 k b1 b2 x y| ≤ (3*H)*(1+k^3)*d ∧
    |E3 k b b1 b2 b3 x y z| ≤ (9*H+4*H^2)*(1+k^3)*d := by
  obtain ⟨K1,K2⟩ := GRFP.Closure54.cubic_dominates k hk
  have K0 : 1 ≤ 1+k^3 := by linarith [pow_nonneg hk 3]
  have A : |E0 k b x z| ≤ (k+H)*d := by
    unfold E0
    apply (GRFP.Admissible43.mode_difference_bound k b x z d hx hz).trans
    rw [abs_of_nonneg hk]
    apply mul_le_mul_of_nonneg_right _ hd
    linarith [hb]
  have B : |E1 b1 x| ≤ H*d := by
    unfold E1
    rw [abs_mul]
    gcongr
  have C : |E2 k b1 b2 x y| ≤ (H+2*k*H)*d := by
    unfold E2
    calc
      _ ≤ |b2*x|+|2*k*b1*y| := abs_sub _ _
      _ ≤ H*d+2*k*H*d := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk]
        norm_num
        gcongr
      _ = _ := by ring
  have D : |E3 k b b1 b2 b3 x y z| ≤ (H+4*k*H+4*k^2*H+4*k*H^2)*d := by
    have eq : E3 k b b1 b2 b3 x y z = (b3-4*k^2*b1)*x+(-4*k*b2)*y+(4*k*b*b1)*z := by
      unfold E3
      ring
    rw [eq]
    apply (GRFP.StateRegularity44.linear_majorant _ _ _ _ _ _ _ hx hy hz).trans
    apply mul_le_mul_of_nonneg_right _ hd
    have D1 : |b3-4*k^2*b1| ≤ H+4*k^2*H := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k)]
      norm_num
      gcongr
    have D2 : |(-4*k*b2)| ≤ 4*k*H := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk]
      norm_num
      gcongr
    have D3 : |4*k*b*b1| ≤ 4*k*H^2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk]
      norm_num
      rw [pow_two]
      calc
        4*k * |b| * |b1| ≤ 4*k*H*H := by gcongr
        _ = 4*k*(H*H) := by ring
    nlinarith only [D1,D2,D3]
  refine ⟨A.trans ?_, B.trans ?_, C.trans ?_, D.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hd
    nlinarith [mul_le_mul_of_nonneg_left K0 hH]
  · apply mul_le_mul_of_nonneg_right _ hd
    exact le_mul_of_one_le_right hH K0
  · apply mul_le_mul_of_nonneg_right _ hd
    nlinarith [mul_le_mul_of_nonneg_left K0 hH, mul_le_mul_of_nonneg_left K1 hH]
  · apply mul_le_mul_of_nonneg_right _ hd
    nlinarith [mul_le_mul_of_nonneg_left K0 hH, mul_le_mul_of_nonneg_left K1 hH,
      mul_le_mul_of_nonneg_left K2 hH, mul_le_mul_of_nonneg_left K1 (sq_nonneg H)]

-- The common constant is deliberately larger than every order-specific one.
theorem common_mode_envelope (k b b1 b2 b3 b4 x y z d H : ℝ)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hb : |b| ≤ H) (h1 : |b1| ≤ H) (h2 : |b2| ≤ H) (h3 : |b3| ≤ H) (h4 : |b4| ≤ H)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) :
    let W := (1+27*H+16*H^2+8*H^3)*(1+k^3)*d
    |E0 k b x z| ≤ W ∧ |E1 b1 x| ≤ W ∧ |E2 k b1 b2 x y| ≤ W ∧
    |E3 k b b1 b2 b3 x y z| ≤ W ∧ |E4 k b b1 b2 b3 b4 x y z| ≤ W := by
  obtain ⟨A,B,C,D⟩ := lower_envelopes k b b1 b2 b3 x y z d H hk hd hH hb h1 h2 h3 hx hy hz
  have E := GRFP.Closure54.fourth_envelope k b b1 b2 b3 b4 x y z d H hk hd hH hb h1 h2 h3 h4 hx hy hz
  have p : 0 ≤ 1+k^3 := by positivity
  have q : 0 ≤ H^3 := pow_nonneg hH 3
  dsimp
  refine ⟨A.trans ?_, B.trans ?_, C.trans ?_, D.trans ?_, E.trans ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ hd
    apply mul_le_mul_of_nonneg_right _ p
    nlinarith [sq_nonneg H]

end GRFP.Closure58
#print axioms GRFP.Closure58.lower_envelopes
#print axioms GRFP.Closure58.common_mode_envelope

namespace GRFP.Closure58
open Set GRFP.Closure53
open FHTNTorusLattice FHTNTorusFourier FHTNTorusCriterion FHTLCompletion FHTLSeries FHTMResonance
open scoped Matrix.Norms.L2Operator

-- A single time-independent summable majorant obtained from actual FHT data.
theorem uniform_fht_envelope {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l) (hs : SmoothPhysicalCoefficients G θ l)
    (x y z : Mode → ℝ → ℝ) (u v w : Mode → ℝ)
    (b b1 b2 b3 b4 : ℝ → ℝ) (e t0 : ℝ)
    (hp : ∀ i, selected G (sampleK θ l i) = FHTProjector.proj (x i t0+u i) (y i t0+v i) (z i t0+w i))
    (hq : ∀ i, reference G (sampleK θ l i) = FHTProjector.proj (u i) (v i) (w i))
    (hx : ∀ i s, HasDerivAt (x i) (-2*sampleK θ l i*y i s) s)
    (hy : ∀ i s, HasDerivAt (y i) (2*(sampleK θ l i*x i s-b s*z i s)) s)
    (hz : ∀ i s, HasDerivAt (z i) (2*b s*y i s) s)
    (h0 : ContinuousOn b (Set.Icc 0 e)) (h1 : ContinuousOn b1 (Set.Icc 0 e))
    (h2 : ContinuousOn b2 (Set.Icc 0 e)) (h3 : ContinuousOn b3 (Set.Icc 0 e))
    (h4 : ContinuousOn b4 (Set.Icc 0 e)) :
    ∃ W : Mode → ℝ, Summable W ∧ ∀ i t, t ∈ Set.Icc 0 e →
      |E0 (sampleK θ l i) (b t) (x i t) (z i t)| ≤ W i ∧
      |E1 (b1 t) (x i t)| ≤ W i ∧
      |E2 (sampleK θ l i) (b1 t) (b2 t) (x i t) (y i t)| ≤ W i ∧
      |E3 (sampleK θ l i) (b t) (b1 t) (b2 t) (b3 t) (x i t) (y i t) (z i t)| ≤ W i ∧
      |E4 (sampleK θ l i) (b t) (b1 t) (b2 t) (b3 t) (b4 t) (x i t) (y i t) (z i t)| ≤ W i := by
  obtain ⟨H,hH,hB⟩ := GRFP.FHTBridge57.compact_geometry_envelope b b1 b2 b3 b4 e h0 h1 h2 h3 h4
  let C := 1+27*H+16*H^2+8*H^3
  refine ⟨fun i => C*((1+(sampleK θ l i)^3)*(2*sampledError G θ l i)),
    (GRFP.FHTBridge57.exact_cubic_moment G θ l hθ hl hs).mul_left C, ?_⟩
  intro i t ht
  obtain ⟨B0,B1,B2,B3,B4⟩ := hB t ht
  obtain ⟨X,Y,Z⟩ := GRFP.FHTBridge57.matrix_transport G θ l i (x i) (y i) (z i) b (u i) (v i) (w i) t0 t
    (hp i) (hq i) (hx i) (hy i) (hz i)
  have hd : 0 ≤ 2*sampledError G θ l i := by unfold sampledError; positivity
  have Q := common_mode_envelope (sampleK θ l i) (b t) (b1 t) (b2 t) (b3 t) (b4 t)
    (x i t) (y i t) (z i t) (2*sampledError G θ l i) H
    (sampleK_nonnegative θ l hl i) hd hH B0 B1 B2 B3 B4 X Y Z
  simpa only [C, mul_assoc] using Q

end GRFP.Closure58
#print axioms GRFP.Closure58.uniform_fht_envelope

namespace GRFP.Closure58
open Set GRFP.Closure53
open FHTNTorusLattice FHTNTorusFourier FHTNTorusCriterion FHTLCompletion FHTLSeries FHTMResonance
open scoped Matrix.Norms.L2Operator

theorem fht_state_derivative_chain {M : ℝ → ℝ} {T τ : ℝ}
    (G : GeneralCertificate M T τ) (θ : Shift) (l : ℝ)
    (hθ : ∀ i, |θ i| ≤ 1) (hl : 0 < l) (hs : SmoothPhysicalCoefficients G θ l)
    (x y z : Mode → ℝ → ℝ) (u v w : Mode → ℝ)
    (b b1 b2 b3 b4 : ℝ → ℝ) (e t0 t : ℝ)
    (hp : ∀ i, selected G (sampleK θ l i) = FHTProjector.proj (x i t0+u i) (y i t0+v i) (z i t0+w i))
    (hq : ∀ i, reference G (sampleK θ l i) = FHTProjector.proj (u i) (v i) (w i))
    (hx : ∀ i s, HasDerivAt (x i) (-2*sampleK θ l i*y i s) s)
    (hy : ∀ i s, HasDerivAt (y i) (2*(sampleK θ l i*x i s-b s*z i s)) s)
    (hz : ∀ i s, HasDerivAt (z i) (2*b s*y i s) s)
    (h0 : ContinuousOn b (Set.Icc 0 e)) (h1 : ContinuousOn b1 (Set.Icc 0 e))
    (h2 : ContinuousOn b2 (Set.Icc 0 e)) (h3 : ContinuousOn b3 (Set.Icc 0 e))
    (h4 : ContinuousOn b4 (Set.Icc 0 e))
    (ht : t ∈ Set.Ioo 0 e)
    (hb : ∀ u, HasDerivAt b (b1 u) u)
    (hb1 : ∀ u, HasDerivAt b1 (b2 u) u)
    (hb2 : ∀ u, HasDerivAt b2 (b3 u) u)
    (hb3 : ∀ u, HasDerivAt b3 (b4 u) u) :
    HasDerivAt (fun u => ∑' i : Mode, E0 ((sampleK θ l i)) (b u) (x i u) (z i u))
      (∑' i : Mode, E1 (b1 t) (x i t)) t ∧
    HasDerivAt (fun u => ∑' i : Mode, E1 (b1 u) (x i u))
      (∑' i : Mode, E2 ((sampleK θ l i)) (b1 t) (b2 t) (x i t) (y i t)) t ∧
    HasDerivAt (fun u => ∑' i : Mode, E2 ((sampleK θ l i)) (b1 u) (b2 u) (x i u) (y i u))
      (∑' i : Mode, E3 ((sampleK θ l i)) (b t) (b1 t) (b2 t) (b3 t) (x i t) (y i t) (z i t)) t ∧
    HasDerivAt (fun u => ∑' i : Mode, E3 ((sampleK θ l i)) (b u) (b1 u) (b2 u) (b3 u) (x i u) (y i u) (z i u))
      (∑' i : Mode, E4 ((sampleK θ l i)) (b t) (b1 t) (b2 t) (b3 t) (b4 t) (x i t) (y i t) (z i t)) t := by
  obtain ⟨W, sW, BW⟩ := uniform_fht_envelope G θ l hθ hl hs x y z u v w b b1 b2 b3 b4 e t0 hp hq hx hy hz h0 h1 h2 h3 h4
  have H : ∀ i q, q ∈ Set.Ioo 0 e → _ := fun i q hq' => BW i q ⟨le_of_lt hq'.1, le_of_lt hq'.2⟩
  apply GRFP.Closure53.actual_state_series (sampleK θ l) W x y z (fun _ => b) (fun _ => b1) (fun _ => b2) (fun _ => b3) (fun _ => b4) 0 e t ht sW hx hy hz (fun _ => hb) (fun _ => hb1) (fun _ => hb2) (fun _ => hb3)
  · intro i q hq'
    simpa only [Real.norm_eq_abs] using (H i q hq').2.1
  · intro i q hq'
    simpa only [Real.norm_eq_abs] using (H i q hq').2.2.1
  · intro i q hq'
    simpa only [Real.norm_eq_abs] using (H i q hq').2.2.2.1
  · intro i q hq'
    simpa only [Real.norm_eq_abs] using (H i q hq').2.2.2.2
  · apply Summable.of_norm_bounded sW
    intro i
    simpa only [Real.norm_eq_abs] using (H i t ht).1

end GRFP.Closure58
#print axioms GRFP.Closure58.fht_state_derivative_chain

namespace GRFP.Reference60

-- Exact subtraction from FHT N200, with M=m*a and M1=m*v.
noncomputable def rest (k m a v x z : ℝ) : ℝ :=
  k*z+m*a*x+k+(m*a)^2*k⁻¹/2-((m*v)^2+(m*a)^4)*k⁻¹^3/8

theorem same_mass_difference (k m a v x z X Z : ℝ) :
    rest k m a v x z-rest k m a v X Z=k*(z-Z)+m*a*(x-X) := by
  unfold rest
  ring

theorem different_mass_difference (k m n a v x z X Z : ℝ) :
    rest k m a v x z-rest k n a v X Z =
    k*(z-Z)+a*(m*x-n*X)+(m^2-n^2)*a^2*k⁻¹/2-
    ((m^2-n^2)*v^2+(m^4-n^4)*a^4)*k⁻¹^3/8 := by
  unfold rest
  ring

-- The actual N216 high momentum bang state has z=-sqrt(1-u), u=m²c²/(4k⁴).
-- Its subtracted energy is k times this nonnegative residual.
noncomputable def tail (u : ℝ) : ℝ := 1-Real.sqrt (1-u)-u/2

theorem tail_square (u : ℝ) (hu : u ≤ 1) :
    tail u=(1-Real.sqrt (1-u))^2/2 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hu)
  unfold tail
  nlinarith

theorem tail_rational (u : ℝ) (hu : u ≤ 1) :
    tail u=u^2/(2*(1+Real.sqrt (1-u))^2) := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hs := Real.sqrt_nonneg (1-u)
  have hn : 1+Real.sqrt (1-u) ≠ 0 := by linarith
  have he : (1-Real.sqrt (1-u))*(1+Real.sqrt (1-u))=u := by nlinarith
  rw [tail_square u hu]
  field_simp [hn]
  nlinarith [congrArg (fun x : ℝ => x^2) he]

theorem tail_nonnegative (u : ℝ) (hu : u ≤ 1) : 0 ≤ tail u := by
  rw [tail_square u hu]
  positivity

theorem tail_positive (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) : 0 < tail u := by
  rw [tail_rational u h1]
  have hs := Real.sqrt_nonneg (1-u)
  positivity

theorem tail_bounds (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u^2/8 ≤ tail u ∧ tail u ≤ u^2/2 := by
  have hs := Real.sqrt_nonneg (1-u)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hle : Real.sqrt (1-u) ≤ 1 := by nlinarith
  have hd : 0 < 2*(1+Real.sqrt (1-u))^2 := by positivity
  rw [tail_rational u h1]
  constructor
  · apply (le_div_iff₀ hd).2
    have hh : 2*(1+Real.sqrt (1-u))^2 ≤ 8 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg u)]
  · apply (div_le_iff₀ hd).2
    have hh : 2 ≤ 2*(1+Real.sqrt (1-u))^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg u)]

theorem tail_strict_mono (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    tail u < tail v := by
  have hu1 : u ≤ 1 := by linarith
  have su := Real.sqrt_nonneg (1-u)
  have sv := Real.sqrt_nonneg (1-v)
  have eu := Real.sq_sqrt (sub_nonneg.mpr hu1)
  have ev := Real.sq_sqrt (sub_nonneg.mpr hv)
  have hs : Real.sqrt (1-v) < Real.sqrt (1-u) := by
    by_contra hn
    have h := mul_le_mul (le_of_not_gt hn) (le_of_not_gt hn) su sv
    nlinarith
  have hle : Real.sqrt (1-u) ≤ 1 := by nlinarith
  rw [tail_square u hu1, tail_square v hv]
  have h := mul_pos (show 0 < Real.sqrt (1-u)-Real.sqrt (1-v) by linarith)
    (show 0 < 2-Real.sqrt (1-u)-Real.sqrt (1-v) by linarith)
  nlinarith

theorem bang_rest (k m c u : ℝ) (hk : k ≠ 0)
    (hu : u=m^2*c^2/(4*k^4)) :
    rest k m 0 c 0 (-Real.sqrt (1-u))=k*tail u := by
  unfold rest tail
  rw [hu]
  field_simp [hk]; ring

-- A reference comparison at a common momentum already distinguishes a single positive mass.
theorem bang_reference_injective (k u v : ℝ) (hk : 0 < k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    (he : k*tail u=k*tail v) : u=v := by
  rcases lt_trichotomy u v with h|h|h
  · have H := mul_lt_mul_of_pos_left (tail_strict_mono u v hu h hv1) hk
    linarith
  · exact h
  · have H := mul_lt_mul_of_pos_left (tail_strict_mono v u hv h hu1) hk
    linarith

-- Leading logarithmic coefficient of the exact FHT Friedmann equation.
-- Normalize by the common nonzero velocity squared. All bounded terms,
-- including the fourth-moment log term, must be included in the residual.
theorem leading_mass_inverse (G P Q B : ℝ) (hG : G ≠ 0)
    (r s : ℝ → ℝ)
    (hr : ∀ L, L < 0 → |r L| ≤ B) (hs : ∀ L, L < 0 → |s L| ≤ B)
    (he : ∀ L, L < 0 → G*P*L+r L=G*Q*L+s L) : P=Q := by
  have H := GRFP.LogClosure40.bounded_log_inverse (G*P) (G*Q) B r s hr hs he
  exact mul_left_cancel₀ hG H

-- The lower bound on velocity makes division of bounded reference terms safe.
theorem normalized_reference_bound (r v c B : ℝ) (hc : 0 < c)
    (hv : c ≤ v) (hr : |r| ≤ B) : |r/v^2| ≤ B/c^2 := by
  have hv0 : 0 < v := hc.trans_le hv
  have hB : 0 ≤ B := (abs_nonneg r).trans hr
  rw [abs_div, abs_of_pos (pow_pos hv0 2)]
  apply (div_le_div_iff₀ (pow_pos hv0 2) (pow_pos hc 2)).2
  have hsq : c^2 ≤ v^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hr (sq_nonneg c)).trans
    (mul_le_mul_of_nonneg_left hsq hB)

end GRFP.Reference60
#print axioms GRFP.Reference60.same_mass_difference
#print axioms GRFP.Reference60.different_mass_difference
#print axioms GRFP.Reference60.tail_square
#print axioms GRFP.Reference60.tail_rational
#print axioms GRFP.Reference60.tail_nonnegative
#print axioms GRFP.Reference60.tail_positive
#print axioms GRFP.Reference60.tail_bounds
#print axioms GRFP.Reference60.tail_strict_mono
#print axioms GRFP.Reference60.bang_rest
#print axioms GRFP.Reference60.bang_reference_injective
#print axioms GRFP.Reference60.leading_mass_inverse
#print axioms GRFP.Reference60.normalized_reference_bound

namespace GRFP.Reference61
open GRFP.Reference60

-- Exact successive residuals, not a formal Taylor assumption.
theorem quadratic_residual (u : ℝ) (hu : u ≤ 1) :
    tail u - u^2/8 = tail u * (u/2 + tail u)/2 + u*tail u/4 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hu)
  unfold tail
  nlinarith

theorem tail_equation (u : ℝ) (hu : u ≤ 1) :
    2*tail u = (u/2+tail u)^2 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hu)
  unfold tail
  nlinarith

theorem cubic_residual (u : ℝ) (hu : u ≤ 1) :
    tail u-u^2/8-u^3/16 = u*(tail u-u^2/8)/2+(tail u)^2/2 := by
  have h := tail_equation u hu
  nlinarith

theorem quadratic_error (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ tail u-u^2/8 ∧ tail u-u^2/8 ≤ 3*u^3/8 := by
  obtain ⟨hl, hh⟩ := tail_bounds u h0 h1
  have ht := tail_nonnegative u h1
  have he := tail_equation u h1
  have htu : tail u ≤ u/2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hA := mul_le_mul_of_nonneg_left hh h0
  have hB := mul_le_mul_of_nonneg_left htu ht
  constructor
  · linarith
  · nlinarith

theorem cubic_error (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ tail u-u^2/8-u^3/16 ∧ tail u-u^2/8-u^3/16 ≤ 5*u^4/16 := by
  obtain ⟨hl, hh⟩ := quadratic_error u h0 h1
  obtain ⟨_, ht⟩ := tail_bounds u h0 h1
  have hn := tail_nonnegative u h1
  have hA := mul_le_mul_of_nonneg_left hh h0
  have hB := mul_le_mul ht ht hn (by positivity : 0 ≤ u^2/2)
  rw [cubic_residual u h1]
  constructor
  · positivity
  · nlinarith

-- A fourth-moment collision can be separated by a sixth-moment gap
-- whenever the controlled fourth-order residual is smaller than the gap.
theorem finite_tail_separation {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (g0 : ∀ i, 0 ≤ v i) (g1 : ∀ i, v i ≤ 1)
    (h2 : ∑ i, (u i)^2 = ∑ i, (v i)^2)
    (hgap : (∑ i, (v i)^3) + 5*(∑ i, (v i)^4) < ∑ i, (u i)^3) :
    (∑ i, tail (v i)) < ∑ i, tail (u i) := by
  classical
  have A : (∑ i, ((u i)^2/8+(u i)^3/16)) ≤ ∑ i, tail (u i) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [(cubic_error (u i) (h0 i) (h1 i)).1]
  have B : (∑ i, tail (v i)) ≤ ∑ i, ((v i)^2/8+(v i)^3/16+5*(v i)^4/16) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [(cubic_error (v i) (g0 i) (g1 i)).2]
  have C : (∑ i, ((u i)^2/8+(u i)^3/16)) =
      (∑ i, (u i)^2)/8+(∑ i, (u i)^3)/16 := by
    simp [Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  have D : (∑ i, ((v i)^2/8+(v i)^3/16+5*(v i)^4/16)) =
      (∑ i, (v i)^2)/8+(∑ i, (v i)^3)/16+5*(∑ i, (v i)^4)/16 := by
    simp [Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  linarith

end GRFP.Reference61

#print axioms GRFP.Reference61.quadratic_residual
#print axioms GRFP.Reference61.tail_equation
#print axioms GRFP.Reference61.cubic_residual
#print axioms GRFP.Reference61.quadratic_error
#print axioms GRFP.Reference61.cubic_error
#print axioms GRFP.Reference61.finite_tail_separation

namespace GRFP.Reference62
open GRFP.Reference60 GRFP.Reference61

-- Scaling the spectral argument gives a quantitative separation threshold.
theorem scaled_gap (t A B C : ℝ) (ht : 0 < t)
    (h : 5*t*C < A-B) : t^3*B+5*t^4*C < t^3*A := by
  have H := mul_lt_mul_of_pos_left h (pow_pos ht 3)
  nlinarith

-- Exact compensation budget required to hide a reference gap.
theorem compensation_cost (R S x y : ℝ) (h : R+x=S+y) :
    |R-S| ≤ |x|+|y| := by
  have H : R-S=y-x := by linarith
  rw [H, sub_eq_add_neg]
  simpa [abs_neg, add_comm] using abs_add_le y (-x)

theorem compensation_excluded (R S x y B : ℝ)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hg : 2*B < |R-S|) :
    R+x ≠ S+y := by
  intro h
  have H := compensation_cost R S x y h
  linarith

-- A finite spectral gap survives any common positive normalization.
theorem normalized_gap (R S k : ℝ) (hk : 0 < k) (h : S < R) :
    k*S < k*R := mul_lt_mul_of_pos_left h hk

-- A nonzero sixth moment cannot be hidden by a uniformly fourth-order error
-- in the scaled spectral argument.
theorem asymptotic_gap (A B C : ℝ) (h : B < A) (hC : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t^3*B+5*t^4*C < t^3*A := by
  let t := min 1 ((A-B)/(10*(C+1)))
  have hd : 0 < 10*(C+1) := by linarith
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr h) hd)
  have h1 : t ≤ 1 := min_le_left _ _
  have h2 : t ≤ (A-B)/(10*(C+1)) := min_le_right _ _
  have h3 := (le_div_iff₀ hd).mp h2
  have h4 : 5*t*C < A-B := by nlinarith
  exact ⟨t,ht, h1, scaled_gap t A B C ht h4⟩

end GRFP.Reference62
#print axioms GRFP.Reference62.scaled_gap
#print axioms GRFP.Reference62.compensation_cost
#print axioms GRFP.Reference62.compensation_excluded
#print axioms GRFP.Reference62.normalized_gap
#print axioms GRFP.Reference62.asymptotic_gap
