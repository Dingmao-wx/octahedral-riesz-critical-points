import CrossRadial
import CrossModel

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ}

def supp (x : Point d) : Finset (Fin d) := Finset.univ.filter fun i => x i ≠ 0
def size (x : Point d) := (supp x).card
def pattern (t : ℝ) (x : Point d) := ∀ i, x i = 0 ∨ |x i| = t
def layer (d k : ℕ) (t : ℝ) := {x : Point d | pattern t x ∧ size x = k}

@[simp] lemma mem_supp {x : Point d} {i : Fin d} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

lemma size_le (x : Point d) : size x ≤ d := by
  simpa using (Finset.card_le_univ (supp x))

@[simp] lemma size_zero {x : Point d} : size x = 0 ↔ x = 0 := by
  simp [size, Finset.ext_iff, funext_iff]

lemma sum_pattern {x : Point d} {t : ℝ} (h : pattern t x) {f : ℝ → ℝ}
    (hf : f (-t) = f t) :
    ∑ i, f (x i) = size x * f t + ((d:ℝ) - size x)*f 0 := by
  have e (i : Fin d) : f (x i) = (if x i ≠ 0 then (1:ℝ) else 0)*(f t-f 0) + f 0 := by
    by_cases hi : x i = 0
    · simp [hi]
    rw [if_pos hi,one_mul,sub_add_cancel]
    have he := (h i).resolve_left hi
    rcases abs_eq (show 0 ≤ t by rw [← he]; exact abs_nonneg _ ) |>.mp he with h'|h'
    · rw [h']
    · rw [h',hf]
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_boole,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold size supp
  ring

lemma squarePattern {t : ℝ} {x : Point d} (h : pattern t x) :
    base x = 1+size x*t^2 := by
  unfold base
  rw [sum_pattern h (f := fun z => z^2) (by ring)]
  ring

lemma weightPattern {t : ℝ} {x : Point d} (h : pattern t x) (b : ℝ) :
    weight b x = size x * pair (base x) b t + 2*((d:ℝ)-size x)*(base x)^(-b) := by
  unfold weight
  rw [sum_pattern h (f := pair (base x) b) (by simp [pair,sub_eq_add_neg,add_comm])]
  simp [pair]
  ring

lemma absEq (a b w u : ℝ) :
    diff 2 a b u = u*w ↔ diff 2 a b |u| = |u| * w := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have e : diff 2 a b (-u) = -diff 2 a b u := by
      simp [diff,sub_eq_add_neg,add_comm]
    rw [e,neg_mul,neg_inj]

lemma get_pattern {p : ℝ} (hp : 0 < p) {x : Point d} (hc : x ∈ equilibria d p) (hx : x ≠ 0) :
    ∃ t, 0 < t ∧ pattern t x ∧ G d (size x) (p/2+1) t = 0 := by
  obtain ⟨ha,he⟩ := (mem_equilibria hp x).mp hc
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    ext i
    exact of_not_not (fun h' => h ⟨i,h'⟩)
  have eq (j : Fin d) := (absEq _ _ _ _).mp (he j)
  have hb : 0 < p/2+1 := by linarith
  have h : pattern |x i| x := by
    intro j
    by_cases hj : x j = 0
    · exact .inl hj
    right
    rcases lt_trichotomy |x j| |x i| with lt|e|gt
    · exact (secant hb (abs_pos.mpr hj) lt (ha i) (eq j) (eq i)).elim
    · exact e
    · exact (secant hb (abs_pos.mpr hi) gt (ha j) (eq i) (eq j)).elim
  refine ⟨_,abs_pos.mpr hi,h,?_⟩
  have en := eq i
  rw [weightPattern h,squarePattern h] at en
  exact sub_eq_zero.mpr en


lemma of_layer {p t : ℝ} {k : ℕ} {x : Point d} (hp : 0 < p) (hk : 2 ≤ k) (ht : 0 < t)
    (hz : G d k (p/2+1) t = 0) (hx : x ∈ layer d k t) : x ∈ equilibria d p := by
  obtain ⟨h,he⟩ := hx
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [mem_equilibria hp]
  constructor
  · intro i
    rw [squarePattern h,he]
    have hm : 2*t < 1+(k:ℝ)*t^2 := by nlinarith [sq_nonneg (t-1),sq_nonneg t]
    rcases h i with hi|hi
    · rw [hi,abs_zero]; linarith
    · rwa [hi]
  · intro i
    rw [absEq,weightPattern h,squarePattern h,he]
    rcases h i with hi|hi
    · simp [hi,diff]
    · rw [hi]
      exact sub_eq_zero.mp hz

end Cross

