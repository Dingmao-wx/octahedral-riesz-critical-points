import Shape

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def diff (s a b t : ℝ) := (a-s*t)^(-b) - (a+s*t)^(-b)
def pair (a b t : ℝ) := (a-2*t)^(-b) + (a+2*t)^(-b)
def rad (k b t : ℝ) :=
  let a := 1+k*t^2
  diff 2 a b t - t*(k*pair a b t + 2*(3-k)*a^(-b))

lemma rad_neg {k b t : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 3) (h : 1 ≤ k*t)
    (ht : 0 < t) : rad k b t < 0 := by
  let a := 1+k*t^2
  have ha : 0 < a := by unfold a; nlinarith [sq_nonneg t]
  have hm : 0 ≤ a-2*t := by unfold a; nlinarith [sq_nonneg (t-1),sq_nonneg t]
  have hp : 0 < a+2*t := by linarith
  have e : rad k b t = (1-k*t)*(a-2*t)^(-b) -
      (1+k*t)*(a+2*t)^(-b) - 2*(3-k)*t*a^(-b) := by
    unfold rad diff pair a
    ring
  rw [e]
  have q := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.rpow_nonneg hm (-b))
  have w := mul_pos (show 0 < 1+k*t by linarith) (Real.rpow_pos_of_pos hp (-b))
  have g : 0 ≤ 3-k := by linarith
  exact sub_neg.mpr ((sub_neg.mpr (q.trans_lt w)).trans_le (by positivity))

lemma rescale {k b t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) :
    F k b (k*t) = rad k b t / (1+k*t^2)^(-b) := by
  have hk0 : 0 < k := by linarith
  have ha : 0 < 1+k*t^2 := by positivity
  have hm : 0 < 1+k*t^2-2*t := by nlinarith [sq_nonneg (t-1),sq_nonneg t]
  have hp : 0 < 1+k*t^2+2*t := by positivity
  have lm : M k (k*t) / A k (k*t) = (1+k*t^2-2*t)/(1+k*t^2) := by
    have h : 0 < A k (k*t) := by unfold A; positivity
    apply (div_eq_div_iff h.ne' ha.ne').mpr
    unfold M A
    ring
  have lp : P k (k*t) / A k (k*t) = (1+k*t^2+2*t)/(1+k*t^2) := by
    have h : 0 < A k (k*t) := by unfold A; positivity
    apply (div_eq_div_iff h.ne' ha.ne').mpr
    unfold P A
    ring
  have hw := Real.rpow_pos_of_pos ha (-b)
  unfold F L B rad diff pair
  rw [lm,lp,Real.div_rpow hm.le ha.le,Real.div_rpow hp.le ha.le]
  field_simp
  ring

lemma rad_root {k b : ℝ} (hk : 2 ≤ k) (hk' : k ≤ 3) (hb : 3/2 < b) :
    ∃ t : ℝ, 0 < t ∧ k*t < 1 ∧ ∀ u : ℝ, 0 < u → (rad k b u = 0 ↔ u = t) := by
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨z,hz,hz'⟩ := force_start hk hb 1 (by norm_num)
  have f1 : F k b 1 < 0 := by
    have he : k*(1/k) = 1 := by field_simp
    have h := rescale (b := b) hk (one_div_pos.mpr hk0)
    rw [he] at h
    rw [h]
    exact div_neg_of_neg_of_pos (rad_neg (by linarith) hk' he.ge (one_div_pos.mpr hk0))
      (by positivity)
  have hc : ContinuousOn (F k b) (Icc z 1) :=
    fun y hy => (forceD hk hb0 ⟨hz.1.le.trans hy.1, hy.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' hz.2.le hc (show (0:ℝ) ∈ Icc _ _ from ⟨f1.le,hz'.le⟩)
  have xp := hz.1.trans_le hx.1
  have xl : x < 1 := hx.2.lt_of_ne (by intro he; rw [he] at ex; linarith)
  have xt : k*(x/k) = x := by field_simp
  refine ⟨x/k, div_pos xp hk0, xt.symm ▸ xl, ?_⟩
  intro u hu
  rw [show u = x/k ↔ k*u = x by exact (mul_right_inj' hk0.ne').symm.trans (by rw [xt])]
  have eh : F k b (k*u) = 0 ↔ rad k b u = 0 := by
    rw [rescale hk hu, div_eq_zero_iff]
    exact or_iff_left (by positivity)
  constructor
  · intro h
    have hu1 : k*u < 1 := lt_of_not_ge (fun h' =>
      (rad_neg (b := b) (by linarith) hk' h' hu).ne h)
    rcases lt_trichotomy (k*u) x with lt|eq|gt
    · exact (uniqueF hk hb (mul_pos hk0 hu) lt xl (eh.mpr h) ex).elim
    · exact eq
    · exact (uniqueF hk hb xp gt hu1 ex (eh.mpr h)).elim
  · intro e
    exact eh.mp (e.symm ▸ ex)

end Octa

