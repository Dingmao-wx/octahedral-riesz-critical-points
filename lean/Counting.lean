import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Layers

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def dig (i : Fin 3) : ℕ := if i = 0 then 0 else 1
abbrev Code := Fin 3 × Fin 3 × Fin 3
def size (x : Code) := dig x.1 + dig x.2.1 + dig x.2.2
def codes (n : ℕ) := Finset.univ.filter fun c => size c = n
set_option maxRecDepth 8000
lemma twelve : (codes 2).card = 12 := by decide
lemma eight : (codes 3).card = 8 := by decide


def val (t : ℝ) (i : Fin 3) := if i = 0 then 0 else if i = 1 then t else -t
def decode (t : ℝ) (c : Code) : Pt := ![val t c.1, val t c.2.1, val t c.2.2]

lemma inj {t : ℝ} (ht : 0 < t) : Function.Injective (decode t) := by
  have h : Function.Injective (val t) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num [val] at e ⊢ <;> linarith
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
  have h0 : i = i' := h (congrFun e 0)
  have h1 : j = j' := h (congrFun e 1)
  have h2 : k = k' := h (congrFun e 2)
  rw [h0,h1,h2]

lemma decoded {t : ℝ} (ht : 0 < t) (c : Code) :
    pattern t (decode t c) ∧ count (decode t c) = size c := by
  have e (i : Fin 3) : nz (val t i) = dig i := by
    fin_cases i <;> norm_num [val,nz,dig,ht.ne']
  have h (i : Fin 3) : val t i = 0 ∨ |val t i| = t := by
    fin_cases i <;> norm_num [val,abs_of_pos ht]
  constructor
  · intro i
    fin_cases i
    · exact h c.1
    · exact h c.2.1
    · exact h c.2.2
  · simp [count,decode,e,size]

lemma image_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    layer n t = decode t '' (↑(codes n) : Set Code) := by
  ext x
  constructor
  · rintro ⟨h,e⟩
    have ex (i : Fin 3) : ∃ j, val t j = x i := by
      rcases h i with hz|ha
      · exact ⟨0,by simp [val,hz]⟩
      rw [abs_eq (by linarith : 0 ≤ t)] at ha
      rcases ha with h'|h'
      · exact ⟨1,by norm_num [val,h']⟩
      · exact ⟨2,by rw [h']; rfl⟩
    obtain ⟨i,hi⟩ := ex 0
    obtain ⟨j,hj⟩ := ex 1
    obtain ⟨k,hk⟩ := ex 2
    have eq : decode t (i,j,k) = x := by
      ext l
      fin_cases l
      · exact hi
      · exact hj
      · exact hk
    refine ⟨(i,j,k),?_,eq⟩
    have ec := (decoded ht (i,j,k)).2
    rw [eq,e] at ec
    simp [codes,show size (i,j,k) = n from Nat.cast_injective ec.symm]
  · rintro ⟨c,hc,rfl⟩
    have e : size c = n := by simpa [codes] using hc
    rw [← e]
    exact decoded ht c

lemma layer_card {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (layer n t).Finite ∧ (layer n t).ncard = (codes n).card := by
  rw [image_eq ht,Set.ncard_image_of_injective _ (inj ht)]
  exact ⟨(codes n).finite_toSet.image _,by simp⟩

lemma total_card {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (layer 2 a).ncard = 12 ∧ (layer 3 d).ncard = 8 ∧
    (insert (0 : Pt) (layer 2 a ∪ layer 3 d)).ncard = 21 := by
  obtain ⟨fa,ca⟩ : (layer 2 a).Finite ∧ (layer 2 a).ncard = 12 := by
    simpa only [Nat.cast_ofNat,twelve] using layer_card ha 2
  obtain ⟨fd,cd⟩ : (layer 3 d).Finite ∧ (layer 3 d).ncard = 8 := by
    simpa only [Nat.cast_ofNat,eight] using layer_card hd 3
  have dis : Disjoint (layer 2 a) (layer 3 d) := by
    exact Set.disjoint_left.mpr (fun x hx hy => by linarith [hx.2,hy.2])
  have hn : (0 : Pt) ∉ layer 2 a ∪ layer 3 d := by
    intro h
    have e := (zero_count 0).mpr rfl
    rcases h with h|h <;> linarith [h.2]
  refine ⟨ca,cd,?_⟩
  rw [Set.ncard_insert_of_not_mem hn (fa.union fd), Set.ncard_union_eq dis fa fd,ca,cd]

end Octa

