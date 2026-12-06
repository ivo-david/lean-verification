import NgonsOnCube.ContactPatterns
import NgonsOnCube.Pentagon
import NgonsOnCube.OctagonClass

noncomputable section
open Real
namespace NgonsOnCube

def decT : ℝ := (5 - √5) / 10
def decB : ℝ := sin (π / 5) * decT
def decA (k : ℤ) : ℝ := cos (RegPoly.angle 10 k) / 2 - decB * sin (RegPoly.angle 10 k)
def decD (k : ℤ) : ℝ := sin (RegPoly.angle 10 k) / 2 + decB * cos (RegPoly.angle 10 k)

lemma decT_pos : 0 < decT := by unfold decT; linarith [sqrt5_bounds.2]

lemma dec_sin_sq : sin (π / 5) ^ 2 = (5 - √5) / 8 := by
  have h := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at h
  nlinarith [sqrt5_sq]

lemma decB_sin : decB * sin (π / 5) = (1 - cos (π / 5)) / 2 := by
  unfold decB decT
  rw [cos_pi_div_five]
  have h := dec_sin_sq
  nlinarith [sqrt5_sq]

lemma dec_base_sq : 1 / 4 + decB ^ 2 = decT := by
  have h : decB ^ 2 = decT * ((1 - cos (π / 5)) / 2) := by
    rw [← decB_sin]; unfold decB; ring
  rw [h, cos_pi_div_five]
  unfold decT
  nlinarith [sqrt5_sq]

lemma dec_norm (k : ℤ) : decA k ^ 2 + decD k ^ 2 = decT := by
  have h := sin_sq_add_cos_sq (RegPoly.angle 10 k)
  unfold decA decD
  linear_combination (1 / 4 + decB ^ 2) * h + dec_base_sq

lemma dec_inner (k l : ℤ) : decA k * decA l + decD k * decD l =
    decT * cos (RegPoly.angle 10 (k - l)) := by
  have he : RegPoly.angle 10 (k - l) = RegPoly.angle 10 k - RegPoly.angle 10 l := by
    unfold RegPoly.angle; push_cast; ring
  rw [he, cos_sub]
  unfold decA decD
  linear_combination (cos (RegPoly.angle 10 k) * cos (RegPoly.angle 10 l)
    + sin (RegPoly.angle 10 k) * sin (RegPoly.angle 10 l)) * dec_base_sq

lemma dec_opposite (P : RegPoly 10) (j : ℤ) (i : Fin 3) :
    P.vertex (j + 5) i = 2 * P.c i - P.vertex j i := by
  rw [RegPoly.vertex_apply, RegPoly.vertex_apply]
  have e : RegPoly.angle 10 (j + 5) = RegPoly.angle 10 j + π := by
    unfold RegPoly.angle; push_cast; ring
  rw [e, cos_add_pi, sin_add_pi]; ring

lemma dec_edge_coeffs (P : RegPoly 10) (i : Fin 3) (k : ℤ)
    (h0 : P.vertex k i = 1) (h1 : P.vertex (k + 1) i = 1)
    (h5 : P.vertex (k + 5) i = 0) :
    P.c i = 1 / 2 ∧ P.a i = decA k ∧ P.b i = decD k := by
  have hc : P.c i = 1 / 2 := by rw [dec_opposite, h0] at h5; linarith
  let Q := P.shift k
  have q0 : Q.vertex 0 i = 1 := by dsimp [Q]; rw [RegPoly.shift_vertex]; simpa using h0
  have q1 : Q.vertex 1 i = 1 := by dsimp [Q]; rw [RegPoly.shift_vertex]; simpa [add_comm] using h1
  have qc : Q.c i = 1 / 2 := hc
  have qa : Q.a i = 1 / 2 := by
    rw [RegPoly.vertex_apply] at q0
    simp only [RegPoly.angle, Int.cast_zero, mul_zero, zero_div, cos_zero, sin_zero,
      one_mul, zero_mul, add_zero] at q0
    linarith
  have qs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have qb : Q.b i = decB := by
    rw [RegPoly.vertex_apply, qc, qa] at q1
    have e : RegPoly.angle 10 1 = π / 5 := by unfold RegPoly.angle; norm_num; ring
    rw [e] at q1
    have hz : sin (π / 5) * (Q.b i - decB) = 0 := by nlinarith only [q1, decB_sin]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left qs.ne')
  have eqa : cos (RegPoly.angle 10 k) * P.a i + sin (RegPoly.angle 10 k) * P.b i = 1 / 2 := qa
  have eqb : -sin (RegPoly.angle 10 k) * P.a i + cos (RegPoly.angle 10 k) * P.b i = decB := qb
  have ht := sin_sq_add_cos_sq (RegPoly.angle 10 k)
  refine ⟨hc, ?_, ?_⟩
  · unfold decA
    linear_combination cos (RegPoly.angle 10 k) * eqa - sin (RegPoly.angle 10 k) * eqb - P.a i * ht
  · unfold decD
    linear_combination sin (RegPoly.angle 10 k) * eqa + cos (RegPoly.angle 10 k) * eqb - P.b i * ht

/-- A tight three-row frame with two equal row norms determines the third norm. -/
lemma frame_third_norm {a b c d e f t : ℝ}
    (hA : a ^ 2 + c ^ 2 + e ^ 2 = b ^ 2 + d ^ 2 + f ^ 2)
    (hAB : a * b + c * d + e * f = 0)
    (h0 : a ^ 2 + b ^ 2 = t) (h1 : c ^ 2 + d ^ 2 = t) :
    (e ^ 2 + f ^ 2) ^ 2 = 4 * (a * c + b * d) ^ 2 := by
  have he : e ^ 2 - f ^ 2 = -(a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) := by linarith
  have hf : e * f = -(a * b + c * d) := by linarith
  calc
    (e ^ 2 + f ^ 2) ^ 2 = (e ^ 2 - f ^ 2) ^ 2 + 4 * (e * f) ^ 2 := by ring
    _ = (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) ^ 2 + 4 * (a * b + c * d) ^ 2 := by rw [he, hf]; ring
    _ = (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2)) ^ 2 + 4 * (a * c + b * d) ^ 2 := by ring
    _ = 4 * (a * c + b * d) ^ 2 := by rw [h0, h1]; ring

lemma dec_center_interior {P : RegPoly 10} (hP : Inscribed P) (i : Fin 3) :
    0 < P.c i ∧ P.c i < 1 := by
  have hc0 : 0 ≤ P.c i := by
    have h0 := inCube_vertex hP 0 i; have h5 := inCube_vertex hP (0 + 5) i
    rw [dec_opposite] at h5; linarith
  have hc1 : P.c i ≤ 1 := by
    have h0 := inCube_vertex hP 0 i; have h5 := inCube_vertex hP (0 + 5) i
    rw [dec_opposite] at h5; linarith
  constructor
  · by_contra h
    have hc : P.c i = 0 := by linarith
    apply hP.2
    refine ⟨⟨i, false⟩, fun j => ⟨inCube_vertex hP j, ?_⟩⟩
    have h0 := inCube_vertex hP j i; have h5 := inCube_vertex hP (j + 5) i
    rw [dec_opposite, hc] at h5
    norm_num [Face.level]; linarith
  · by_contra h
    have hc : P.c i = 1 := by linarith
    apply hP.2
    refine ⟨⟨i, true⟩, fun j => ⟨inCube_vertex hP j, ?_⟩⟩
    have h0 := inCube_vertex hP j i; have h5 := inCube_vertex hP (j + 5) i
    rw [dec_opposite, hc] at h5
    norm_num [Face.level]; linarith

lemma dec_opposite_contacts_norm {P : RegPoly 10} (hP : Inscribed P) (i : Fin 3) (j : ℤ)
    (h0 : Lv (P.vertex j i)) (h5 : Lv (P.vertex (j + 5) i)) :
    1 / 4 ≤ P.a i ^ 2 + P.b i ^ 2 := by
  have hc := dec_center_interior hP i
  rw [dec_opposite] at h5
  have hp : (P.vertex j i - P.c i) ^ 2 = 1 / 4 := by
    rcases h0 with h0 | h0 <;> rcases h5 with h5 | h5 <;> nlinarith
  rw [RegPoly.vertex_apply] at hp
  have ht := sin_sq_add_cos_sq (RegPoly.angle 10 j)
  have he : (cos (RegPoly.angle 10 j) * P.a i + sin (RegPoly.angle 10 j) * P.b i) ^ 2
      + (sin (RegPoly.angle 10 j) * P.a i - cos (RegPoly.angle 10 j) * P.b i) ^ 2
      = P.a i ^ 2 + P.b i ^ 2 := by
    linear_combination (P.a i ^ 2 + P.b i ^ 2) * ht
  nlinarith only [hp, he, sq_nonneg (sin (RegPoly.angle 10 j) * P.a i - cos (RegPoly.angle 10 j) * P.b i)]

end NgonsOnCube
