import Mathlib.Algebra.BigOperators.Fin
import Counting

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

/-- Absolute values allow independent coordinate signs. -/
def orbit (v : Pt) : Set Pt :=
  {x | ∃ σ : Equiv.Perm (Fin 3), ∀ i, |x i| = |v (σ i)|}

lemma orbit_sub {k t : ℝ} {v : Pt} (hv : v ∈ layer k t) : orbit v ⊆ layer k t := by
  rintro x ⟨σ,hσ⟩
  have e (i : Fin 3) : x i = 0 ↔ v (σ i) = 0 := by
    rw [← abs_eq_zero, hσ, abs_eq_zero]
  constructor
  · intro i
    rw [e,hσ]
    exact hv.1 (σ i)
  · have hn (i : Fin 3) : nz (x i) = nz (v (σ i)) := by simp [nz,e i]
    have eq := Equiv.sum_comp σ (fun i => nz (v i))
    simp only [Fin.sum_univ_three] at eq
    unfold count
    rw [hn,hn,hn,eq]
    exact hv.2

lemma edge_orbit {t : ℝ} (ht : 0 < t) : layer 2 t = orbit ![t,t,0] := by
  apply Subset.antisymm _ (orbit_sub (by
    constructor
    · intro i
      fin_cases i <;> simp [abs_of_pos ht]
    · change nz t + nz t + nz 0 = 2
      norm_num [nz,ht.ne']))
  rintro x ⟨h,e⟩
  unfold count nz at e
  by_cases a : x 0 = 0
  · have b : x 1 ≠ 0 := by intro b; rw [if_pos a, if_pos b] at e; split at e <;> norm_num at e
    have c : x 2 ≠ 0 := by intro c; rw [if_pos a, if_pos c,if_neg b] at e; norm_num at e
    refine ⟨Equiv.swap 0 2, ?_⟩
    intro i
    fin_cases i
    · exact (congrArg abs a)
    · exact ((h 1).resolve_left b).trans (abs_of_pos ht).symm
    · exact ((h 2).resolve_left c).trans (abs_of_pos ht).symm
  by_cases b : x 1 = 0
  · have c : x 2 ≠ 0 := by intro c; rw [if_neg a, if_pos b,if_pos c] at e; norm_num at e
    refine ⟨Equiv.swap 1 2, ?_⟩
    intro i
    fin_cases i
    · exact ((h 0).resolve_left a).trans (abs_of_pos ht).symm
    · exact (congrArg abs b)
    · exact ((h 2).resolve_left c).trans (abs_of_pos ht).symm
  have c : x 2 = 0 := by
    by_cases hc : x 2 = 0
    · exact hc
    rw [if_neg a,if_neg b,if_neg hc] at e
    norm_num at e
  refine ⟨Equiv.refl _, ?_⟩
  intro i
  fin_cases i
  · exact ((h 0).resolve_left a).trans (abs_of_pos ht).symm
  · exact ((h 1).resolve_left b).trans (abs_of_pos ht).symm
  · exact (congrArg abs c)

lemma face_orbit {t : ℝ} (ht : 0 < t) : layer 3 t = orbit ![t,t,t] := by
  apply Subset.antisymm _ (orbit_sub (by
    constructor
    · intro i
      fin_cases i <;> simp [abs_of_pos ht]
    · change nz t + nz t + nz t = 3
      norm_num [nz,ht.ne']))
  rintro x ⟨h,e⟩
  have hn : x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ≠ 0 := by
    unfold count nz at e
    split_ifs at e <;> norm_num at e
    simp_all
  refine ⟨Equiv.refl _, ?_⟩
  intro i
  fin_cases i
  · exact ((h 0).resolve_left hn.1).trans (abs_of_pos ht).symm
  · exact ((h 1).resolve_left hn.2.1).trans (abs_of_pos ht).symm
  · exact ((h 2).resolve_left hn.2.2).trans (abs_of_pos ht).symm
end Octa

