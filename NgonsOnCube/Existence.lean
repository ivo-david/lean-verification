import NgonsOnCube.DecagonFinal
import NgonsOnCube.SquareBound
import NgonsOnCube.HeptagonClass
import NgonsOnCube.Dodecagon
import NgonsOnCube.Nonagon

noncomputable section
open Real
namespace NgonsOnCube

/-- The cited existence classification, now a consequence of the constructions
and the proved obstructions. This does not assume a pentagon upper bound. -/
theorem inscribable_iff (n : ℕ) (hn : 3 ≤ n) :
    (SideLengths n).Nonempty ↔ n ≤ 9 ∨ n = 12 := by
  constructor
  · intro h
    have h12 := atMostTwelve n hn h
    have h10 : n ≠ 10 := by intro he; subst n; rw [table10] at h; exact Set.not_nonempty_empty h
    have h11 : n ≠ 11 := by intro he; subst n; rw [table11] at h; exact Set.not_nonempty_empty h
    omega
  · intro h
    have h12 : n ≤ 12 := by omega
    interval_cases n
    · rw [table3]; exact ⟨√2,by positivity,le_rfl⟩
    · rw [table4]; exact ⟨3*√2/4,by positivity,le_rfl⟩
    · exact ⟨sPentPar,parallelPentagonFamily ⟨by unfold sPentPar; exact sqrt_pos.2 (by nlinarith [sqrt5_bounds.1]),le_rfl⟩⟩
    · rw [table6]; exact ⟨√2/2,by positivity,le_rfl⟩
    · exact ⟨sHept4,hept4_mem⟩
    · exact ⟨sOct4,oct4_mem⟩
    · rw [table9]; exact Set.singleton_nonempty _
    · omega
    · omega
    · rw [table12]; exact Set.singleton_nonempty _

end NgonsOnCube
