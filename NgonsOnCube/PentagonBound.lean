import NgonsOnCube.TiltedPentagon

/-! The construction half is unconditional. The upper-bound implications explicitly
take the still-unproved diagonal-width statement as an argument. -/
noncomputable section
open Real
namespace NgonsOnCube

theorem pentagon_all_sizes : Set.Ioc 0 sPentMax ⊆ SideLengths 5 := by
  rintro s ⟨hs,hmax⟩
  by_cases hpar : s ≤ sPentPar
  · exact parallelPentagonFamily ⟨hs,hpar⟩
  · exact tiltedPentagonFamily ⟨lt_trans pentagonFamiliesOverlap (lt_of_not_ge hpar),hmax⟩

lemma pentagon_max_pos : 0 < sPentMax := by
  rw [sPentMax_eq_bound.2]
  have ht : 0 < tau := div_pos (by positivity) tau_den_pos
  exact div_pos zero_lt_one (mul_pos phi_pos ht)

theorem pentagon_max_mem : sPentMax ∈ SideLengths 5 :=
  pentagon_all_sizes ⟨pentagon_max_pos,le_rfl⟩

lemma dot_div (a b : Pt) (r : ℝ) :
    dot (fun i => a i/r) (fun i => b i/r) = dot a b / r^2 := by unfold dot; ring

def pentDiagonalFrame (P : RegPoly 5) : RegPoly 5 :=
  RegPoly.ofFrame 5 P.c P.a P.b P.R P.R_pos P.a_sq P.b_sq P.ab (π/2+2*π/5)

lemma pent_diagonal_projection (P : RegPoly 5) (j : ℤ) (i : Fin 3) :
    |P.vertex (3*j+2) i - P.vertex (3*j) i| =
      2*sin (2*π/5) * |cos ((j : ℝ)*π/5) * (pentDiagonalFrame P).a i +
        sin ((j : ℝ)*π/5) * (pentDiagonalFrame P).b i| := by
  have hs : 0 < sin (2*π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have he (k : ℤ) : P.vertex (k+2) i - P.vertex k i =
      2*sin (2*π/5) * (-sin (RegPoly.angle 5 k+2*π/5)*P.a i +
        cos (RegPoly.angle 5 k+2*π/5)*P.b i) := by
    rw [RegPoly.vertex_apply,RegPoly.vertex_apply]
    have ea : (RegPoly.angle 5 (k+2) + RegPoly.angle 5 k)/2 = RegPoly.angle 5 k+2*π/5 := by
      unfold RegPoly.angle; push_cast; ring
    have eb : (RegPoly.angle 5 (k+2) - RegPoly.angle 5 k)/2 = 2*π/5 := by
      unfold RegPoly.angle; push_cast; ring
    have hc := cos_sub_cos (RegPoly.angle 5 (k+2)) (RegPoly.angle 5 k)
    have ht := sin_sub_sin (RegPoly.angle 5 (k+2)) (RegPoly.angle 5 k)
    rw [ea,eb] at hc ht
    linear_combination P.a i * hc + P.b i * ht
  have ef : cos ((j : ℝ)*π/5) * (pentDiagonalFrame P).a i +
      sin ((j : ℝ)*π/5) * (pentDiagonalFrame P).b i =
      -sin ((j : ℝ)*π/5+2*π/5)*P.a i + cos ((j : ℝ)*π/5+2*π/5)*P.b i := by
    dsimp [pentDiagonalFrame,RegPoly.ofFrame]
    rw [show π/2+2*π/5 = 2*π/5+π/2 by ring, cos_add_pi_div_two,sin_add_pi_div_two,
      sin_add,cos_add]
    ring
  rw [he,ef]
  have ea : RegPoly.angle 5 (3*j)+2*π/5 = ((j : ℝ)*π/5+2*π/5)+(j : ℝ)*π := by
    unfold RegPoly.angle; push_cast; ring
  rw [ea,sin_add_int_mul_pi,cos_add_int_mul_pi]
  have e : -((-1 : ℝ)^j * sin ((j : ℝ)*π/5+2*π/5))*P.a i +
      ((-1 : ℝ)^j * cos ((j : ℝ)*π/5+2*π/5))*P.b i =
      (-1 : ℝ)^j * (-sin ((j : ℝ)*π/5+2*π/5)*P.a i+cos ((j : ℝ)*π/5+2*π/5)*P.b i) := by ring
  rw [e]
  simp only [abs_mul,abs_zpow,abs_of_pos hs]
  norm_num

/-- The paper's upper-bound deduction, with its outstanding width lemma explicit. -/
theorem pentagon_bound_of_width (width : Claim.decagonWidth) {P : RegPoly 5}
    (hP : Inscribed P) : P.side ≤ sPentMax := by
  let Q := pentDiagonalFrame P
  let u : Pt := fun i => Q.a i/P.R
  let v : Pt := fun i => Q.b i/P.R
  have hr := P.R_pos
  have hu : dot u u = 1 := by dsimp [u]; rw [dot_div,Q.a_sq]; exact div_self (pow_ne_zero _ hr.ne')
  have hv : dot v v = 1 := by dsimp [v]; rw [dot_div,Q.b_sq]; exact div_self (pow_ne_zero _ hr.ne')
  have huv : dot u v = 0 := by dsimp [u,v]; rw [dot_div,Q.ab,zero_div]
  obtain ⟨i,j,hj⟩ := width u v hu hv huv
  let d := cos ((j : ℝ)*π/5)*Q.a i + sin ((j : ℝ)*π/5)*Q.b i
  have hd : tau*P.R ≤ |d| := by
    have he : (cos ((j : ℝ)*π/5) • u + sin ((j : ℝ)*π/5) • v) i = d/P.R := by
      dsimp [u,v,d]; ring
    rw [he,abs_div,abs_of_pos hr] at hj
    exact (le_div_iff₀ hr).mp hj
  have hcube : |P.vertex (3*(j : ℤ)+2) i-P.vertex (3*(j : ℤ)) i| ≤ 1 := by
    have h0 := inCube_vertex hP (3*(j : ℤ)+2) i
    have h1 := inCube_vertex hP (3*(j : ℤ)) i
    rw [abs_le]; constructor <;> linarith
  have hp := pent_diagonal_projection P (j : ℤ) i
  norm_cast at hp
  have hproj : 2*sin (2*π/5)*|d| ≤ 1 := by simpa only [d,Q] using hp ▸ hcube
  have hs : 0 < sin (2*π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hbound := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*sin (2*π/5))).trans hproj
  have he : sin (2*π/5) = phi*sin (π/5) := by
    rw [show 2*π/5 = 2*(π/5) by ring,sin_two_mul,cos_pi_div_five]; unfold phi; ring
  rw [he] at hbound
  rw [sPentMax_eq_bound.2]
  have ht : 0 < tau := div_pos (by positivity) tau_den_pos
  apply (le_div_iff₀ (mul_pos phi_pos ht)).mpr
  unfold RegPoly.side; norm_num only [Nat.cast_ofNat]
  nlinarith only [hbound]

theorem table5_of_width (width : Claim.decagonWidth) : Claim.table5 := by
  apply Set.Subset.antisymm _ pentagon_all_sizes
  rintro s ⟨P,hP,rfl⟩
  exact ⟨side_pos (by norm_num) P,pentagon_bound_of_width width hP⟩

theorem largestPentagon_of_width (width : Claim.decagonWidth) : Claim.largestPentagon := by
  refine ⟨pentagon_max_mem,?_⟩
  rintro s ⟨P,hP,rfl⟩
  exact pentagon_bound_of_width width hP

end NgonsOnCube
