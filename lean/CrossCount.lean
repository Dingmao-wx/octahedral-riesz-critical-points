import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import CrossWords

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ}

def fill (s : Finset (Fin d)) (f : ↥s → Bool) : Word d :=
  fun i => if h : i ∈ s then some (f ⟨i,h⟩) else none

lemma active_fill (s : Finset (Fin d)) (f : ↥s → Bool) : active (fill s f) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [fill,h]

lemma fill_inj (s : Finset (Fin d)) : Function.Injective (fill s) := by
  intro f g e
  ext i
  simpa [fill,i.property] using congrFun e i.val

lemma fill_word (w : Word d) : ∃ f, fill (active w) f = w := by
  refine ⟨fun i => (w i.val).getD false, ?_⟩
  funext i
  unfold fill
  by_cases h : i ∈ active w
  · rw [dif_pos h]
    have hn := mem_active.mp h
    cases hw : w i with
    | none => exact (hn hw).elim
    | some b => simp [hw]
  · rw [dif_neg h]
    exact (of_not_not (fun hn => h (mem_active.mpr hn))).symm

def choices (s : Finset (Fin d)) := Finset.univ.image (fill s)

lemma mem_choices {s : Finset (Fin d)} {w : Word d} : w ∈ choices s ↔ active w = s := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact active_fill _ _
  · rintro rfl
    obtain ⟨f,e⟩ := fill_word w
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,e⟩

lemma weight_card (d k : ℕ) :
    {w : Word d | wt w = k}.ncard = d.choose k * 2^k := by
  let ss := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have he : {w : Word d | wt w = k} = ↑(ss.biUnion choices) := by
    ext w
    simp [ss,Finset.mem_biUnion,mem_choices,Finset.mem_powersetCard,wt]
  have hd : (↑ss : Set (Finset (Fin d))).PairwiseDisjoint choices := by
    intro s _ t _ h
    exact Finset.disjoint_left.mpr fun w hs ht => h ((mem_choices.mp hs).symm.trans
      (mem_choices.mp ht))
  rw [he]
  have aux (s : Finset (Word d)) : (↑s : Set (Word d)).ncard = s.card := by simp
  rw [aux,Finset.card_biUnion hd]
  calc
    _ = ∑ _s ∈ ss, 2^k := by
      apply Finset.sum_congr rfl
      intro s hs
      have e := (Finset.mem_powersetCard.mp hs).2
      simp [choices,Finset.card_image_of_injective _ (fill_inj s),Fintype.card_fun,e]
    _ = _ := by simp [ss,Finset.card_powersetCard]

lemma layer_card (d k : ℕ) {t : ℝ} (ht : 0 < t) :
    (layer d k t).ncard = d.choose k * 2^k := by
  have inj : Function.Injective (decode (d := d) t) :=
    Function.LeftInverse.injective (g := encode) (fun w => (decode_spec ht w).1)
  have he : layer d k t = decode t '' {w : Word d | wt w = k} := by
    ext x
    constructor
    · rintro ⟨h,e⟩
      obtain ⟨hx,hw⟩ := encode_spec ht h
      exact ⟨encode x,hw.trans e,hx⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(decode_spec ht w).2.1,(decode_spec ht w).2.2.trans hw⟩
  rw [he,Set.ncard_image_of_injective _ inj,weight_card]

lemma total {p : ℝ} (hd : 2 ≤ d) (hp : (d:ℝ)-2 < p) :
    (equilibria d p).Finite ∧ (equilibria d p).ncard = 3^d - 2*d := by
  obtain ⟨u,hu⟩ := radii_exist hp
  rw [classified_image hd hp hu,Set.ncard_image_of_injective _ (place_inj hu.1)]
  refine ⟨(Set.toFinite _).image _,?_⟩
  have e : {w : Word d | wt w ≠ 1} = Set.univ \ {w : Word d | wt w = 1} := by
    ext; simp
  rw [e,Set.ncard_diff (Set.subset_univ _),weight_card,Set.ncard_univ]
  simp [Word,Nat.card_eq_fintype_card,Fintype.card_fun,mul_comm]
end Cross

