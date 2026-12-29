import Secant

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

abbrev Pt := Fin 3 → ℝ
def base (x : Pt) := 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
def dot3 (x v : Pt) := x 0 * v 0 + x 1 * v 1 + x 2 * v 2
def away (x : Pt) := ∀ i, 2*|x i| < base x
def potential (p : ℝ) (x : Pt) :=
  pair (base x) (p/2) (x 0) + pair (base x) (p/2) (x 1) + pair (base x) (p/2) (x 2)
def critical (p : ℝ) (x : Pt) := away x ∧ HasFDerivAt (potential p) (0 : Pt →L[ℝ] ℝ) x

def weight (b : ℝ) (x : Pt) :=
  pair (base x) b (x 0) + pair (base x) b (x 1) + pair (base x) b (x 2)
def force (b : ℝ) (x : Pt) (i : Fin 3) := diff 2 (base x) b (x i) - x i * weight b x

lemma baseD (x : Pt) : ∃ D : Pt →L[ℝ] ℝ,
    HasFDerivAt base D x ∧ ∀ v, D v = 2*dot3 x v := by
  have d (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have f (i : Fin 3) := (d i).mul (d i)
  have h := (((f 0).add (f 1)).add (f 2)).const_add (1:ℝ)
  unfold base
  simp only [pow_two]
  refine ⟨_, h, ?_⟩
  intro v
  simp [dot3]
  ring

lemma pairD (p : ℝ) (x : Pt) (hx : away x) (i : Fin 3) :
    ∃ D : Pt →L[ℝ] ℝ, HasFDerivAt (fun z => pair (base z) (p/2) (z i)) D x ∧
    ∀ v, D v = p * (diff 2 (base x) (p/2+1) (x i) * v i -
      pair (base x) (p/2+1) (x i) * dot3 x v) := by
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

lemma critical_iff {p : ℝ} (hp : 1 < p) (x : Pt) :
    critical p x ↔ away x ∧ ∀ i, diff 2 (base x) (p/2+1) (x i) = x i * weight (p/2+1) x := by
  unfold critical
  apply and_congr_right
  intro hx
  obtain ⟨D,hD,eD⟩ := pairD p x hx 0
  obtain ⟨E,hE,eE⟩ := pairD p x hx 1
  obtain ⟨G,hG,eG⟩ := pairD p x hx 2
  have h : HasFDerivAt (potential p) (D+E+G) x := (hD.add hE).add hG
  have e (v : Pt) : (D+E+G) v = p * dot3 (force (p/2+1) x) v := by
    simp only [ContinuousLinearMap.add_apply,eD,eE,eG,dot3,force,weight]
    ring
  constructor
  · intro hd i
    have eq := e (fun j => if j = i then 1 else 0)
    rw [h.unique hd, ContinuousLinearMap.zero_apply] at eq
    have ep := (mul_eq_zero.mp eq.symm).resolve_left (by linarith)
    apply sub_eq_zero.mp
    change force (p/2+1) x i = 0
    fin_cases i <;> simpa [dot3] using ep
  · intro he
    have eq : D+E+G = 0 := by
      ext v
      rw [e]
      simp [dot3,force,he]
    rw [eq] at h
    exact h
end Octa

