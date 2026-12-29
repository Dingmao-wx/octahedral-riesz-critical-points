import Orbits
import Model

noncomputable section
namespace Octa

/-- The full critical set for every real exponent above the Coulomb exponent. -/
theorem classification (p : ℝ) (hp : 1 < p) :
    ∃ a d : ℝ, 0 < a ∧ 2*a < 1 ∧ 0 < d ∧ 3*d < 1 ∧
      (∀ t : ℝ, 0 < t → (rad 2 (p/2+1) t = 0 ↔ t = a)) ∧
      (∀ t : ℝ, 0 < t → (rad 3 (p/2+1) t = 0 ↔ t = d)) ∧
      equilibria p = insert (0 : Pt) (orbit ![a,a,0] ∪ orbit ![d,d,d]) ∧
      (orbit ![a,a,0]).ncard = 12 ∧ (orbit ![d,d,d]).ncard = 8 ∧
      (equilibria p).ncard = 21 := by
  have hb : 3/2 < p/2+1 := by linarith
  obtain ⟨a,ha,ha',ea⟩ := rad_root (k := 2) le_rfl (by norm_num) hb
  obtain ⟨d,hd,hd',ed⟩ := rad_root (k := 3) (by norm_num) le_rfl hb
  have eq : equilibria p = insert (0 : Pt) (layer 2 a ∪ layer 3 d) := by
    ext x
    rw [mem_equilibria,Set.mem_insert_iff,Set.mem_union]
    constructor
    · intro hc
      by_cases hx : x = 0
      · exact .inl hx
      obtain ⟨t,ht,h,ez⟩ := get_pattern hp hc hx
      rcases count_cases x with e|e|e|e
      · exact (hx ((zero_count x).mp e)).elim
      · rw [e] at ez
        exact (axis hb ht ez).elim
      · rw [e] at ez
        rw [← (ea t ht).mp ez]
        exact .inr (.inl ⟨h,e⟩)
      · rw [e] at ez
        rw [← (ed t ht).mp ez]
        exact .inr (.inr ⟨h,e⟩)
    · rintro (rfl|h|h)
      · exact origin hp
      · exact of_layer hp le_rfl ha ((ea a ha).mpr rfl) h
      · exact of_layer hp (by norm_num : (2:ℝ) ≤ 3) hd ((ed d hd).mpr rfl) h
  refine ⟨a,d,ha,ha',hd,hd',ea,ed,?_⟩
  rw [← edge_orbit ha,← face_orbit hd,eq]
  exact ⟨rfl,total_card ha hd⟩

end Octa

#print axioms Octa.classification

