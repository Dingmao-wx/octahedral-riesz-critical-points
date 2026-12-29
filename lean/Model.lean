import Mathlib.Algebra.BigOperators.Fin
import Field

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def vertex (i : Fin 3) (s : ℝ) : Pt := fun j => if j = i then s else 0
def sqdist (x z : Pt) := (x 0-z 0)^2 + (x 1-z 1)^2 + (x 2-z 2)^2
def riesz (p : ℝ) (x : Pt) := ∑ i : Fin 3,
  ((√(sqdist x (vertex i 1)))^(-p) + (√(sqdist x (vertex i (-1))))^(-p))
def nonsource (x : Pt) := ∀ i, x ≠ vertex i 1 ∧ x ≠ vertex i (-1)
def equilibria (p : ℝ) := {x : Pt | nonsource x ∧ HasFDerivAt (riesz p) (0 : Pt →L[ℝ] ℝ) x}

lemma dist_pos (x z : Pt) : 0 < sqdist x z ↔ x ≠ z := by
  constructor
  · rintro h rfl
    simp [sqdist] at h
  · intro h
    by_contra hn
    have e : sqdist x z ≤ 0 := le_of_not_gt hn
    unfold sqdist at e
    apply h
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0-z 0),
      sq_nonneg (x 1-z 1),sq_nonneg (x 2-z 2)]

lemma expanded (x : Pt) (i : Fin 3) :
    sqdist x (vertex i 1) = base x - 2*x i ∧
    sqdist x (vertex i (-1)) = base x + 2*x i := by
  fin_cases i <;> constructor <;> simp +decide [sqdist,vertex,base] <;> ring!

lemma away_iff (x : Pt) : nonsource x ↔ away x := by
  unfold nonsource away
  apply forall_congr'
  intro i
  rw [← dist_pos,← dist_pos,(expanded x i).1,(expanded x i).2]
  rcases le_total 0 (x i) with h|h
  · rw [abs_of_nonneg h]; constructor <;> intro hx <;> first | linarith | constructor <;> linarith
  · rw [abs_of_nonpos h]; constructor <;> intro hx <;> first | linarith | constructor <;> linarith

lemma model_eq (p : ℝ) : riesz p = potential p := by
  funext x
  have h (v : Pt) : (√(sqdist x v))^(-p) = (sqdist x v)^(-(p/2)) := by
    have hp : 0 ≤ sqdist x v := by unfold sqdist; positivity
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp,show (1:ℝ)/2 * -p = -(p/2) by ring]
  unfold riesz potential pair
  simp only [Fin.sum_univ_three,h]
  simp only [(expanded x _).1,(expanded x _).2]

lemma mem_equilibria (p : ℝ) (x : Pt) : x ∈ equilibria p ↔ critical p x := by
  simp only [equilibria,Set.mem_setOf_eq,away_iff,model_eq,critical]

end Octa

