import CrossClass

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

abbrev Word (d : ℕ) := Fin d → Option Bool
variable {d : ℕ} {p : ℝ} {u : ℕ → ℝ}

def digit (t : ℝ) : Option Bool → ℝ
  | none => 0
  | some false => -t
  | some true => t

def decode (t : ℝ) (w : Word d) : Point d := fun i => digit t (w i)
def encode (x : Point d) : Word d :=
  fun i => if x i = 0 then none else some (decide (0 < x i))
def active (w : Word d) := Finset.univ.filter fun i => w i ≠ none
def wt (w : Word d) := (active w).card

@[simp] lemma mem_active {w : Word d} {i : Fin d} : i ∈ active w ↔ w i ≠ none := by
  simp [active]

lemma decode_spec {t : ℝ} (ht : 0 < t) (w : Word d) :
    encode (decode t w) = w ∧ pattern t (decode t w) ∧ size (decode t w) = wt w := by
  have hn : ¬0 < -t := by linarith
  refine ⟨?_,?_,?_⟩
  · ext i
    unfold encode decode
    cases w i with
    | none => simp [digit]
    | some b => cases b <;> simp [digit,ht.ne',ht,hn]
  · intro i
    unfold decode
    cases w i with
    | none => simp [digit]
    | some b => cases b <;> simp [digit,abs_of_pos ht]
  · unfold size wt
    congr 1
    ext i
    rw [mem_supp,mem_active]
    unfold decode
    cases w i with
    | none => simp [digit]
    | some b => cases b <;> simp [digit,ht.ne']

lemma encode_spec {t : ℝ} (ht : 0 < t) {x : Point d} (h : pattern t x) :
    decode t (encode x) = x ∧ wt (encode x) = size x := by
  have e : decode t (encode x) = x := by
    ext i
    unfold decode encode
    by_cases hi : x i = 0
    · simp [hi,digit]
    rw [if_neg hi]
    rcases (abs_eq ht.le).mp ((h i).resolve_left hi) with h'|h'
    · simp [h',ht,digit]
    · simp [h',show ¬ 0 < -t by linarith,digit]
  exact ⟨e,by rw [← (decode_spec ht (encode x)).2.2,e]⟩

def place (u : ℕ → ℝ) (w : Word d) := decode (u (wt w)) w

lemma place_inj (hu : ∀ k, 0 < u k) : Function.Injective (place (d := d) u) := by
  intro v w e
  exact (decode_spec (hu (wt v)) v).1.symm.trans
    ((congrArg encode e).trans (decode_spec (hu (wt w)) w).1)

lemma classified_image (hd : 2 ≤ d) (hp : (d:ℝ)-2 < p) (hu : Radii d p u) :
    equilibria d p = place u '' {w : Word d | wt w ≠ 1} := by
  ext x
  rw [classify hd hp hu]
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨e,hw⟩ := encode_spec (hu.1 _) hx
    exact ⟨encode x,by change wt (encode x) ≠ 1; rwa [hw],by unfold place; rw [hw,e]⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨_,h,e⟩ := decode_spec (hu.1 (wt w)) w
    unfold place
    rw [e]
    exact ⟨hw,h⟩

lemma ray_iff (hd : 2 ≤ d) (hp : (d:ℝ)-2 < p) (hu : Radii d p u)
    {w : Word d} (hw : 0 < wt w) {t : ℝ} (ht : 0 < t) :
    decode t w ∈ equilibria d p ↔ wt w ≠ 1 ∧ t = u (wt w) := by
  obtain ⟨_,hx,e⟩ := decode_spec ht w
  rw [classify hd hp hu,e]
  constructor
  · rintro ⟨h,h'⟩
    have hn : decode t w ≠ 0 := fun he => by have := size_zero.mpr he; omega
    obtain ⟨i,hi⟩ : ∃ i, decode t w i ≠ 0 := by
      by_contra h0
      exact hn (funext fun i => of_not_not (fun h1 => h0 ⟨i,h1⟩))
    exact ⟨h,((hx i).resolve_left hi).symm.trans ((h' i).resolve_left hi)⟩
  · rintro ⟨h,he⟩
    exact ⟨h,by rw [← he]; exact hx⟩
end Cross

