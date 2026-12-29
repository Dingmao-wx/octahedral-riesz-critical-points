import CrossSpaces

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

open Module
variable {d : ℕ} {x : Point d} {p : ℝ}

def negative (J : Point d →L[ℝ] Point d) (S : Submodule ℝ (Point d)) : Prop :=
  ∀ v ∈ S, v ≠ 0 → dot (J v) v < 0

/-- Nondegeneracy and the largest dimension of a negative definite subspace. -/
def Morse (p : ℝ) (x : Point d) (m : ℕ) : Prop :=
  HasFDerivAt (grad p) (Hess p x) x ∧ Function.Injective (Hess p x) ∧
  (∃ S, negative (Hess p x) S ∧ finrank ℝ S = m) ∧
  ∀ S, negative (Hess p x) S → finrank ℝ S ≤ m

lemma signature_of (hj : HasFDerivAt (grad p) (Hess p x) x)
    (N T : Submodule ℝ (Point d)) (he : N ⊔ T = ⊤)
    (hn : negative (Hess p x) N)
    (ht : ∀ v ∈ T, v ≠ 0 → 0 < dot (Hess p x v) v)
    (hi : ∀ v ∈ N, Hess p x v ∈ N)
    (hi' : ∀ v ∈ T, Hess p x v ∈ T) : Morse p x (finrank ℝ N) := by
  have dis (S : Submodule ℝ (Point d)) (hs : negative (Hess p x) S) : S ⊓ T = ⊥ := by
    apply disjoint_iff.mp
    apply Submodule.disjoint_def.mpr
    intro v h1 h2
    by_contra hv
    exact (not_lt_of_ge (ht v h2 hv).le) (hs v h1 hv)
  refine ⟨hj,?_,⟨N,hn,rfl⟩,?_⟩
  · have zer (v : Point d) (hv : Hess p x v = 0) : v = 0 := by
      have h : v ∈ N ⊔ T := by rw [he]; trivial
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
      rw [map_add] at hv
      have e : Hess p x a ∈ N ⊓ T :=
        ⟨hi a ha,by rw [eq_neg_of_add_eq_zero_left hv]; exact T.neg_mem (hi' b hb)⟩
      rw [dis N hn,Submodule.mem_bot] at e
      rw [e,zero_add] at hv
      have za : a = 0 := by
        by_contra hne
        have q := hn a ha hne
        simp [e,dot] at q
      have zb : b = 0 := by
        by_contra hne
        have q := ht b hb hne
        simp [hv,dot] at q
      rw [za,zb,add_zero]
    intro a b hab
    exact sub_eq_zero.mp (zer (a-b) (by rw [map_sub,hab,sub_self]))
  · intro S hs
    have hN := Submodule.finrank_sup_add_finrank_inf_eq N T
    have hS := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [he,finrank_top,dis N hn,finrank_bot] at hN
    rw [dis S hs,finrank_bot] at hS
    have hl := (S ⊔ T).finrank_le
    omega

lemma nonpos_dot {J : Point d →L[ℝ] Point d} {v : Point d} {c : ℝ}
    (hc : c < 0) (e : J v = c • v) : dot (J v) v ≤ 0 := by
  by_cases h : v = 0
  · simp [h,dot]
  rw [e,dot_smul]
  exact (mul_neg_of_neg_of_pos hc (dot_pos h)).le

lemma neg_normal {J : Point d →L[ℝ] Point d} {a b : ℝ}
    (ha : a < 0) (hb : b < 0)
    (hr : J x = a • x) (hi : ∀ v ∈ inactive x, J v = b • v) :
    negative J (normal x) ∧ ∀ v ∈ normal x, J v ∈ normal x := by
  constructor
  · intro v hv hne
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have ec : J (c • x) = a • (c • x) := by rw [map_smul,hr,smul_comm]
    have eo : dot (c • x) w = 0 := by rw [dot_smul,perp hw (fun _ h => h),mul_zero]
    have oe : dot w (c • x) = 0 := by rw [dot_comm,eo]
    rw [map_add,dot_add,dot_add',dot_add',hi w hw,ec,dot_smul b,dot_smul b,dot_smul a,dot_smul a,
      eo,oe,mul_zero,mul_zero,add_zero,zero_add]
    by_cases h : w = 0
    · rw [h,zero_add] at hne
      have he : dot (0 : Point d) 0 = 0 := by simp [dot]
      rw [h,he,mul_zero,zero_add]
      exact mul_neg_of_neg_of_pos ha (dot_pos hne)
    · have hz := nonpos_dot ha ec
      rw [ec,dot_smul] at hz
      exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hb (dot_pos h)) hz
  · intro v hv
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add,hi w hw,map_smul,hr,smul_smul]
    exact Submodule.mem_sup.mpr ⟨_,(inactive x).smul_mem b hw,_,
      Submodule.mem_span_singleton.mpr ⟨c*a,rfl⟩,rfl⟩

end Cross

