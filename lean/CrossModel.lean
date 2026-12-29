import CrossField

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ}
def vertex (i : Fin d) (s : ℝ) : Point d := fun j => if j = i then s else 0
def sqdist (x z : Point d) := ∑ i, (x i-z i)^2
def riesz (p : ℝ) (x : Point d) := ∑ i : Fin d,
  ((√(sqdist x (vertex i 1)))^(-p) + (√(sqdist x (vertex i (-1))))^(-p))
def nonsource (x : Point d) := ∀ i, x ≠ vertex i 1 ∧ x ≠ vertex i (-1)
def equilibria (d : ℕ) (p : ℝ) :=
  {x : Point d | nonsource x ∧ HasFDerivAt (riesz p) (0 : Point d →L[ℝ] ℝ) x}

lemma dist_pos (x z : Point d) : 0 < sqdist x z ↔ x ≠ z := by
  have h : 0 ≤ sqdist x z := by unfold sqdist; positivity
  rw [lt_iff_le_and_ne, and_iff_right h, ne_comm]
  unfold sqdist
  simp [Ne,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i-z i)),
    sub_eq_zero,funext_iff]

lemma expanded (x : Point d) (i : Fin d) :
    sqdist x (vertex i 1) = base x - 2*x i ∧
    sqdist x (vertex i (-1)) = base x + 2*x i := by
  have e (s : ℝ) : sqdist x (vertex i s) =
      (∑ j, x j ^ 2) + (s^2-2*s*x i) := by
    have h (j : Fin d) : (x j-vertex i s j)^2 =
        x j^2 + if j = i then s^2-2*s*x i else 0 := by
      by_cases hj : j = i
      · subst j; simp [vertex]; ring
      · simp [vertex,hj]
    simp [sqdist,h,Finset.sum_add_distrib]
  rw [e,e]
  unfold base
  constructor <;> ring

lemma away_iff (x : Point d) : nonsource x ↔ away x := by
  unfold nonsource away
  apply forall_congr'
  intro i
  rw [← dist_pos,← dist_pos,(expanded x i).1,(expanded x i).2]
  rcases le_total 0 (x i) with h|h
  · rw [abs_of_nonneg h]; constructor <;> intro hx <;> first | linarith | constructor <;> linarith
  · rw [abs_of_nonpos h]; constructor <;> intro hx <;> first | linarith | constructor <;> linarith

lemma model_eq (p : ℝ) : (riesz p : Point d → ℝ) = potential p := by
  funext x
  have h (v : Point d) : (√(sqdist x v))^(-p) = (sqdist x v)^(-(p/2)) := by
    have hp : 0 ≤ sqdist x v := by unfold sqdist; positivity
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp,show (1:ℝ)/2 * -p = -(p/2) by ring]
  unfold riesz potential pair
  simp only [h]
  simp only [(expanded x _).1,(expanded x _).2]


lemma mem_equilibria {p : ℝ} (hp : 0 < p) (x : Point d) : x ∈ equilibria d p ↔
    away x ∧ ∀ i, diff 2 (base x) (p/2+1) (x i) = x i * weight (p/2+1) x := by
  simp only [equilibria,Set.mem_setOf_eq,away_iff,model_eq]
  exact and_congr_right fun hx => grad_zero hp hx

lemma origin {p : ℝ} (hp : 0 < p) : (0 : Point d) ∈ equilibria d p := by
  rw [mem_equilibria hp]
  simp [away,base,diff]
end Cross

