import CrossLayers

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ}

def Hess (p : ℝ) (x : Point d) := fderiv ℝ (grad p) x

lemma field_eq {x : Point d} {t : ℝ} (ht : 0 < t) (h : pattern t x) (b : ℝ) :
    field b x = (G d (size x) b t/t) • x := by
  funext i
  simp only [field,Pi.smul_apply,smul_eq_mul,weightPattern h,squarePattern h]
  rcases h i with hi|hi
  · simp [hi,diff]
  rcases (abs_eq ht.le).mp hi with e|e
  · rw [e,div_mul_cancel₀ _ ht.ne']
    rfl
  · rw [e,mul_neg (G _ _ _ _ / t),div_mul_cancel₀ _ ht.ne']
    unfold G diff
    simp only [mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    ring

lemma dot_smul (a : ℝ) (x y : Point d) : dot (a • x) y = a * dot x y := by
  simp [dot,Finset.mul_sum,mul_assoc]
lemma dot_smul' (a : ℝ) (x y : Point d) : dot x (a • y) = a * dot x y := by
  simp [dot,Finset.mul_sum,mul_left_comm]
lemma dot_comm (x y : Point d) : dot x y = dot y x := by simp [dot,mul_comm]
lemma dot_add (x y z : Point d) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_add' (x y z : Point d) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]
lemma dot_pos {x : Point d} (hx : x ≠ 0) : 0 < dot x x := by
  have h := (dist_pos x 0).mpr hx
  simpa [dot,sqdist,pow_two] using h

lemma weightD {x : Point d} {t : ℝ} (ht : 0 < t) (h : pattern t x)
    (hx : away x) (b : ℝ) :
    ∃ W : Point d →L[ℝ] ℝ, HasFDerivAt (weight b) W x ∧
      ∀ v, dot x v = 0 → W v = 0 := by
  obtain ⟨W,hw,ew⟩ := gradient_eq (2*b) hx
  have e : (potential (2*b) : Point d → ℝ) = weight b := by
    funext z
    simp [potential,weight]
  rw [e] at hw
  refine ⟨W,hw,fun v hv => ?_⟩
  rw [ew,grad,field_eq ht h,dot_smul,dot_smul,hv,mul_zero,mul_zero]

def diag (p : ℝ) (x : Point d) (a : ℝ) :=
  p * (dd 2 (base x) (p/2+1) a - weight (p/2+1) x)

lemma hessian_spec {x : Point d} {t : ℝ} (ht : 0 < t) (h : pattern t x)
    (hx : away x) (p : ℝ) :
    HasFDerivAt (grad p) (Hess p x) x ∧
    ∀ v, dot x v = 0 → ∀ i, Hess p x v i = diag p x (x i) * v i := by
  obtain ⟨D,hD,eD⟩ := baseD x
  obtain ⟨W,hw,ew⟩ := weightD ht h hx (p/2+1)
  have aux (i : Fin d) : ∃ J : Point d →L[ℝ] ℝ,
      HasFDerivAt (fun z => grad p z i) J x ∧
      ∀ v, dot x v = 0 → J v = diag p x (x i) * v i := by
    have di := (hasFDerivAt_apply (𝕜 := ℝ) i x).const_smul (2:ℝ)
    simp only [smul_eq_mul] at di
    have hm : 0 < base x - 2*x i := by linarith [hx i,le_abs_self (x i)]
    have hp : 0 < base x + 2*x i := by linarith [hx i,neg_le_abs (x i)]
    have ds := ((hD.sub di).rpow_const (p := -(p/2+1)) (.inl hm.ne')).sub
      ((hD.add di).rpow_const (p := -(p/2+1)) (.inl hp.ne'))
    have dj := (ds.sub ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul hw)).const_smul p
    refine ⟨_,dj,?_⟩
    intro v hv
    simp [eD,hv,ew v hv,diag,dd]
    ring
  choose J hJ eJ using aux
  have hh : HasFDerivAt (grad p) (ContinuousLinearMap.pi J) x :=
    hasFDerivAt_pi.mpr hJ
  unfold Hess
  rw [hh.fderiv]
  exact ⟨hh,fun v hv i => eJ i v hv⟩
end Cross

