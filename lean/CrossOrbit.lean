import CrossWords

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ}
def orbit (v : Point d) : Set (Point d) :=
  {x | ∃ σ : Equiv.Perm (Fin d), ∀ i, |x i| = |v (σ i)|}

lemma match_supp {v x : Point d} (h : size x = size v) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, x i ≠ 0 ↔ v (σ i) ≠ 0 := by
  let f (i : Fin d) := x i ≠ 0
  let g (i : Fin d) := v i ≠ 0
  have e : Fintype.card {i // f i} = Fintype.card {i // g i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]; exact h
  have e' : Fintype.card {i // ¬f i} = Fintype.card {i // ¬g i} := by
    rw [Fintype.card_subtype_compl f,Fintype.card_subtype_compl g,e]
  let l := Fintype.equivOfCardEq e
  let r := Fintype.equivOfCardEq e'
  let σ := (Equiv.sumCompl f).symm.trans ((Equiv.sumCongr l r).trans (Equiv.sumCompl g))
  refine ⟨σ,fun i => ?_⟩
  change f i ↔ g (σ i)
  by_cases hi : f i
  · have he : (Equiv.sumCompl f).symm i = Sum.inl ⟨i,hi⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hs : σ i = (l ⟨i,hi⟩).val := by
      unfold σ
      simp only [Equiv.trans_apply,he]
      rfl
    rw [hs]
    exact iff_of_true hi (l ⟨i,hi⟩).property
  · have he : (Equiv.sumCompl f).symm i = Sum.inr ⟨i,hi⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hs : σ i = (r ⟨i,hi⟩).val := by
      unfold σ
      simp only [Equiv.trans_apply,he]
      rfl
    rw [hs]
    exact iff_of_false hi (r ⟨i,hi⟩).property

lemma layer_orbit {v : Point d} {k : ℕ} {t : ℝ} (hv : v ∈ layer d k t) :
    layer d k t = orbit v := by
  ext x
  constructor
  · rintro ⟨hx,e⟩
    obtain ⟨σ,h⟩ := match_supp (e.trans hv.2.symm)
    refine ⟨σ,fun i => ?_⟩
    by_cases hi : x i ≠ 0
    · rw [(hx i).resolve_left hi,(hv.1 _).resolve_left ((h i).mp hi)]
    · have hj := mt (h i).mpr hi
      rw [of_not_not hi,of_not_not hj]
  · rintro ⟨σ,h⟩
    have e (i : Fin d) : x i = 0 ↔ v (σ i) = 0 := by rw [← abs_eq_zero,h,abs_eq_zero]
    constructor
    · intro i
      rw [e,h]
      exact hv.1 (σ i)
    · rw [← hv.2]
      unfold size supp
      rw [Finset.card_filter,Finset.card_filter]
      simp only [Ne,e]
      exact Equiv.sum_comp σ (fun i => if v i ≠ 0 then 1 else (0:ℕ))

end Cross

