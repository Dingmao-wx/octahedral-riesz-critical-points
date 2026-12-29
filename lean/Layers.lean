import Field

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def nz (u : ℝ) : ℝ := if u = 0 then 0 else 1
def count (x : Pt) := nz (x 0) + nz (x 1) + nz (x 2)
def pattern (t : ℝ) (x : Pt) := ∀ i, x i = 0 ∨ |x i| = t
def layer (k t : ℝ) : Set Pt := {x | pattern t x ∧ count x = k}

lemma zero_count (x : Pt) : count x = 0 ↔ x = 0 := by
  have e : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨a,b,c⟩
      ext i
      fin_cases i <;> assumption
  rw [e]
  unfold count nz
  split_ifs <;> simp_all
  norm_num

lemma count_cases (x : Pt) :
    count x = 0 ∨ count x = 1 ∨ count x = 2 ∨ count x = 3 := by
  unfold count nz
  split_ifs <;> norm_num

lemma squarePattern {t : ℝ} {x : Pt} (h : pattern t x) :
    base x = 1+count x*t^2 := by
  have e (i : Fin 3) : x i ^ 2 = nz (x i) * t^2 := by
    by_cases hi : x i = 0
    · simp [hi,nz]
    · rw [← (h i).resolve_left hi,sq_abs]
      simp [nz,hi]
  unfold base count
  rw [e 0,e 1,e 2]
  ring

lemma weightPattern {t : ℝ} {x : Pt} (h : pattern t x) (b : ℝ) :
    weight b x = count x * pair (base x) b t + 2*(3-count x)*(base x)^(-b) := by
  have e (i : Fin 3) : pair (base x) b (x i) = nz (x i)*pair (base x) b t +
      2*(1-nz (x i))*(base x)^(-b) := by
    by_cases hi : x i = 0
    · simp [hi,nz,pair]; ring
    · simp only [nz,if_neg hi,one_mul,sub_self,mul_zero,zero_mul,add_zero]
      rw [← (h i).resolve_left hi]
      rcases le_total 0 (x i) with h'|h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h']
        simp [pair,sub_eq_add_neg,add_comm]
  unfold weight count
  rw [e 0,e 1,e 2]
  ring

lemma absEq (a b w u : ℝ) :
    diff 2 a b u = u*w ↔ diff 2 a b |u| = |u| * w := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have e : diff 2 a b (-u) = -diff 2 a b u := by
      simp [diff,sub_eq_add_neg,add_comm]
    rw [e,neg_mul,neg_inj]

lemma get_pattern {p : ℝ} (hp : 1 < p) {x : Pt} (hc : critical p x) (hx : x ≠ 0) :
    ∃ t, 0 < t ∧ pattern t x ∧ rad (count x) (p/2+1) t = 0 := by
  obtain ⟨ha,he⟩ := (critical_iff hp x).mp hc
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    ext i
    exact of_not_not (fun h' => h ⟨i,h'⟩)
  have eq (j : Fin 3) := (absEq _ _ _ _).mp (he j)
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

lemma of_layer {p k t : ℝ} {x : Pt} (hp : 1 < p) (hk : 2 ≤ k) (ht : 0 < t)
    (hz : rad k (p/2+1) t = 0) (hx : x ∈ layer k t) : critical p x := by
  obtain ⟨h,he⟩ := hx
  rw [critical_iff hp]
  constructor
  · intro i
    rw [squarePattern h,he]
    have hm : 2*t < 1+k*t^2 := by nlinarith [sq_nonneg (t-1),sq_nonneg t]
    rcases h i with hi|hi
    · rw [hi,abs_zero]; linarith
    · rwa [hi]
  · intro i
    rw [absEq,weightPattern h,squarePattern h,he]
    rcases h i with hi|hi
    · simp [hi,diff]
    · rw [hi]
      exact sub_eq_zero.mp hz

lemma origin {p : ℝ} (hp : 1 < p) : critical p 0 := by
  rw [critical_iff hp]
  simp [away,base,diff]

end Octa

