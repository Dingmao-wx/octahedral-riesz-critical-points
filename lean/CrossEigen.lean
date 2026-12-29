import CrossSlope
import CrossHessian

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ} {x : Point d} {t p : ℝ}

lemma radial_eigen (ht : 0 < t) (h : pattern t x) (ha : away x) (hp : 0 < p)
    (hk : 2 ≤ size x) (hb : (d:ℝ)-2 < p) (hz : G d (size x) (p/2+1) t = 0) :
    ∃ a : ℝ, a < 0 ∧ Hess p x x = a • x := by
  have hk' : (2:ℝ) ≤ size x := by exact_mod_cast hk
  have hn : (size x:ℝ) ≤ d := by exact_mod_cast size_le x
  obtain ⟨c,hc,dc⟩ := negative_slope hk' hn (by linarith) ht hz
  refine ⟨p*c,mul_neg_of_pos_of_neg hp hc,?_⟩
  have di := hasDerivAt_id' (1:ℝ)
  have ds : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using di.smul_const x
  have hj : HasFDerivAt (grad p) (Hess p x) ((1:ℝ) • x) := by
    rw [one_smul]
    exact (hessian_spec ht h ha p).1
  have dl := hj.comp_hasDerivAt 1 ds
  have dt := di.mul_const t
  have dg : HasDerivAt (G d (size x) (p/2+1)) c ((1:ℝ)*t) := by simpa using dc
  have dr := (((dg.comp 1 dt).div_const t).const_mul p).smul_const x
  have he : (fun s => (p * (G d (size x) (p/2+1) (s*t) / t)) • x) =ᶠ[𝓝 (1:ℝ)]
      (grad p ∘ fun s : ℝ => s • x) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with s hs
    have h' : pattern (s*t) (s • x) := by
      intro i
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs]
      rcases h i with hi|hi
      · exact .inl (by rw [hi,mul_zero])
      · exact .inr (by rw [hi])
    have e : size (s • x) = size x := by simp [size,supp,hs.ne']
    simp only [Function.comp_apply,grad,field_eq (mul_pos hs ht) h',e,smul_smul]
    congr 1
    field_simp
    ring
  have de := (dl.congr_of_eventuallyEq he).unique dr
  simpa [mul_div_cancel_right₀ _ ht.ne'] using de

lemma sign_diag (hp : 0 < p) (ht : 0 < t) (h : pattern t x) (hx : x ≠ 0)
    (he : G d (size x) (p/2+1) t = 0) (ha : away x) :
    diag p x 0 < 0 ∧ 0 < diag p x t := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h0
    exact hx (funext fun i => of_not_not (fun hi => h0 ⟨i,hi⟩))
  have hl := ha i
  rw [(h i).resolve_left hi] at hl
  have hb : 0 < p/2+1 := by linarith
  have hz : diff 2 (base x) (p/2+1) t = t * weight (p/2+1) x := by
    rw [weightPattern h,squarePattern h]
    exact sub_eq_zero.mp he
  obtain ⟨s,hs,es⟩ := diff_mvt (b := p/2+1) (by norm_num) le_rfl ht hl
  rw [hz,show diff 2 (base x) (p/2+1) 0 = 0 by simp [diff],sub_zero,sub_zero,
      mul_div_cancel_left₀ _ ht.ne'] at es
  have left := dd_lt (s := 2) (a := base x) (by norm_num) hb le_rfl hs.1
    (by linarith [hs.2])
  have right := dd_lt (by norm_num) hb hs.1.le hs.2 hl
  rw [es] at left right
  exact ⟨mul_neg_of_pos_of_neg hp (sub_neg.mpr left),mul_pos hp (sub_pos.mpr right)⟩

lemma center_eigen (p : ℝ) (v : Point d) :
    Hess p (0 : Point d) v = (p * (4*(p/2+1)-2*d)) • v := by
  have h : pattern 1 (0 : Point d) := by simp [pattern]
  have ha : away (0 : Point d) := by simp [away,base]
  funext i
  rw [(hessian_spec one_pos h ha p).2 v (by simp [dot])]
  simp [diag,base,dd,weight,pair]
  ring_nf
  simp
end Cross

