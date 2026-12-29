import CrossSignature
import CrossEigen
import CrossClass

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

open Module
variable {d : ℕ} {x : Point d} {p : ℝ}

lemma center_morse (hd : 2 ≤ d) (hp : (d:ℝ)-2 < p) :
    Morse p (0 : Point d) 0 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have he := (hessian_spec (x := (0 : Point d)) one_pos (by simp [pattern])
    (by simp [away,base]) p).1
  have en : negative (Hess p (0 : Point d)) ⊥ := by
    intro v hv hn
    exact (hn ((show v = 0 by simpa using hv))).elim
  have ep (v : Point d) (_ : v ∈ (⊤ : Submodule ℝ (Point d))) (hv : v ≠ 0) :
      0 < dot (Hess p (0 : Point d) v) v := by
    rw [center_eigen,dot_smul]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (dot_pos hv)
  simpa only [finrank_bot] using signature_of he ⊥ ⊤ (by simp) en ep
    (by intro v hv; rw [(show v = 0 by simpa using hv),map_zero]; exact Submodule.zero_mem _)
    (by intro v _; trivial)

lemma noncentral_morse (hd : 2 ≤ d) (hp : (d:ℝ)-2 < p)
    (hc : x ∈ equilibria d p) (hx : x ≠ 0) :
    Morse p x (d - size x + 1) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  obtain ⟨t,ht,h,hz⟩ := get_pattern hp0 hc hx
  have ha := ((mem_equilibria hp0 x).mp hc).1
  obtain ⟨u,hu⟩ := radii_exist hp
  have h1 := ((classify hd hp hu x).mp hc).1
  have h0 := mt size_zero.mp hx
  have hk : 2 ≤ size x := by omega
  obtain ⟨a,han,har⟩ := radial_eigen ht h ha hp0 hk hp hz
  obtain ⟨hin,hac⟩ := sign_diag hp0 ht h hx hz ha
  obtain ⟨hj,htan⟩ := hessian_spec ht h ha p
  have ei (v : Point d) (hv : v ∈ inactive x) : Hess p x v = diag p x 0 • v := by
    funext i
    rw [htan v (perp hv (fun _ e => e)) i,Pi.smul_apply,smul_eq_mul]
    by_cases hi : x i = 0
    · rw [hi]
    · rw [mem_inactive.mp hv i hi,mul_zero,mul_zero]
  have et (v : Point d) (hv : v ∈ tangent x) : Hess p x v = diag p x t • v := by
    funext i
    rw [htan v hv.1 i,Pi.smul_apply,smul_eq_mul]
    rcases h i with hi|hi
    · rw [hv.2 i hi,mul_zero,mul_zero]
    rcases (abs_eq ht.le).mp hi with hi'|hi'
    · rw [hi']
    · rw [hi']
      have e : diag p x (-t) = diag p x t := by
        simp [diag,dd,sub_eq_add_neg,add_comm]
      rw [e]
  obtain ⟨neg,inv⟩ := neg_normal han hin har ei
  rw [← normal_rank hx]
  refine signature_of hj _ _ (span_all hx) neg ?_ inv ?_
  · intro v hv hn
    rw [et v hv,dot_smul]
    exact mul_pos hac (dot_pos hn)
  · intro v hv
    rw [et v hv]
    exact (tangent x).smul_mem _ hv

lemma hessian_at_threshold (d : ℕ) :
    Hess ((d:ℝ)-2) (0 : Point d) = 0 := by
  ext v i
  rw [center_eigen]
  simp [show ((d:ℝ)-2) * (4*(((d:ℝ)-2)/2+1)-2*d) = 0 by ring]

end Cross

