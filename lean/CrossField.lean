import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Secant

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def base (x : Point d) := 1 + ∑ i, x i ^ 2
def dot (x v : Point d) := ∑ i, x i * v i
def away (x : Point d) := ∀ i, 2*|x i| < base x
def potential (p : ℝ) (x : Point d) := ∑ i, pair (base x) (p/2) (x i)
def weight (b : ℝ) (x : Point d) := ∑ i, pair (base x) b (x i)
def field (b : ℝ) (x : Point d) (i : Fin d) := diff 2 (base x) b (x i) - x i * weight b x
def grad (p : ℝ) (x : Point d) : Point d := p • field (p/2+1) x

lemma baseD (x : Point d) : ∃ D : Point d →L[ℝ] ℝ,
    HasFDerivAt base D x ∧ ∀ v, D v = 2*dot x v := by
  have df (i : Fin d) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (df i).mul (df i))
  unfold base
  simp only [pow_two]
  refine ⟨_, h.const_add (1:ℝ), ?_⟩
  intro v
  simp [ContinuousLinearMap.sum_apply,dot,Finset.mul_sum,two_mul,Finset.sum_add_distrib]

lemma pairD (p : ℝ) (x : Point d) (hx : away x) (i : Fin d) :
    ∃ D : Point d →L[ℝ] ℝ, HasFDerivAt (fun z => pair (base z) (p/2) (z i)) D x ∧
    ∀ v, D v = p * (diff 2 (base x) (p/2+1) (x i) * v i -
      pair (base x) (p/2+1) (x i) * dot x v) := by
  obtain ⟨D,hD,eD⟩ := baseD x
  have di := (hasFDerivAt_apply (𝕜 := ℝ) i x).const_smul (2:ℝ)
  simp only [smul_eq_mul] at di
  have hm : 0 < base x - 2*x i := by linarith [hx i,le_abs_self (x i)]
  have hp : 0 < base x + 2*x i := by linarith [hx i,neg_le_abs (x i)]
  have h := ((hD.sub di).rpow_const (p := -(p/2)) (.inl hm.ne')).add
    ((hD.add di).rpow_const (p := -(p/2)) (.inl hp.ne'))
  refine ⟨_,h,?_⟩
  intro v
  simp [eD,diff,pair,show -(p/2+1) = -(p/2)-1 by ring]
  ring


lemma gradient_eq (p : ℝ) {x : Point d} (hx : away x) :
    ∃ D : Point d →L[ℝ] ℝ, HasFDerivAt (potential p) D x ∧ ∀ v, D v = dot (grad p x) v := by
  choose D hD eD using pairD p x hx
  refine ⟨∑ i, D i, HasFDerivAt.sum (fun i _ => hD i), ?_⟩
  intro v
  simp only [ContinuousLinearMap.sum_apply,eD,dot,grad,Pi.smul_apply,smul_eq_mul,field,weight]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum
     (s := Finset.univ) (a := ∑ j, pair (base x) (p/2+1) (x j)), ← Finset.sum_sub_distrib,
     Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma grad_zero {p : ℝ} (hp : 0 < p) {x : Point d} (hx : away x) :
    HasFDerivAt (potential p) (0 : Point d →L[ℝ] ℝ) x ↔
      ∀ i, diff 2 (base x) (p/2+1) (x i) = x i * weight (p/2+1) x := by
  obtain ⟨D,hD,eD⟩ := gradient_eq p hx
  constructor
  · intro h i
    have e := eD (fun j => if j = i then 1 else 0)
    rw [hD.unique h] at e
    simp [dot,grad,field,hp.ne',sub_eq_zero] at e
    exact e
  · intro he
    have e : D = 0 := by
      ext v
      rw [eD]
      simp [dot,grad,field,he]
    rw [e] at hD
    exact hD
end Cross

