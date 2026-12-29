import CrossShape

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000
def G (n k b t : ℝ) :=
  let a := 1+k*t^2
  diff 2 a b t - t*(k*pair a b t + 2*(n-k)*a^(-b))

lemma rad_neg {n k b t : ℝ} (hk : 1 ≤ k) (hk' : k ≤ n) (h : 1 ≤ k*t)
    (ht : 0 < t) : G n k b t < 0 := by
  let a := 1+k*t^2
  have ha : 0 < a := by unfold a; nlinarith [sq_nonneg t]
  have hm : 0 ≤ a-2*t := by unfold a; nlinarith [sq_nonneg (t-1),sq_nonneg t]
  have hp : 0 < a+2*t := by linarith
  have e : G n k b t = (1-k*t)*(a-2*t)^(-b) -
      (1+k*t)*(a+2*t)^(-b) - 2*(n-k)*t*a^(-b) := by
    unfold G diff pair a
    ring
  rw [e]
  have q := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.rpow_nonneg hm (-b))
  have w := mul_pos (show 0 < 1+k*t by linarith) (Real.rpow_pos_of_pos hp (-b))
  have g : 0 ≤ n-k := by linarith
  exact sub_neg.mpr ((sub_neg.mpr (q.trans_lt w)).trans_le (by positivity))

lemma rescale {n k b t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) :
    Fn n k b (k*t) = G n k b t / (1+k*t^2)^(-b) := by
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
  unfold Fn F L B G diff pair
  rw [lm,lp,Real.div_rpow hm.le ha.le,Real.div_rpow hp.le ha.le]
  field_simp
  ring

lemma rad_root {n k b : ℝ} (hk : 2 ≤ k) (hk' : k ≤ n) (hb : n/2 < b) :
    ∃ t : ℝ, 0 < t ∧ k*t < 1 ∧ ∀ u : ℝ, 0 < u → (G n k b u = 0 ↔ u = t) := by
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨z,hz,hz'⟩ := force_start hk' hk hb 1 (by norm_num)
  have f1 : Fn n k b 1 < 0 := by
    have he : k*(1/k) = 1 := by field_simp
    have h := rescale (n := n) (b := b) hk (one_div_pos.mpr hk0)
    rw [he] at h
    rw [h]
    exact div_neg_of_neg_of_pos (rad_neg (by linarith) hk' he.ge (one_div_pos.mpr hk0))
      (by positivity)
  have hc : ContinuousOn (Fn n k b) (Icc z 1) :=
    fun y hy => ((forceD hk hb0 ⟨hz.1.le.trans hy.1, hy.2⟩).sub ((hasDerivAt_id' y).const_mul (2*(n-3)/k))).continuousAt.continuousWithinAt
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' hz.2.le hc (show (0:ℝ) ∈ Icc _ _ from ⟨f1.le,hz'.le⟩)
  have xp := hz.1.trans_le hx.1
  have xl : x < 1 := hx.2.lt_of_ne (by intro he; rw [he] at ex; linarith)
  have xt : k*(x/k) = x := by field_simp
  refine ⟨x/k, div_pos xp hk0, xt.symm ▸ xl, ?_⟩
  intro u hu
  rw [show u = x/k ↔ k*u = x by exact (mul_right_inj' hk0.ne').symm.trans (by rw [xt])]
  have eh : Fn n k b (k*u) = 0 ↔ G n k b u = 0 := by
    rw [rescale hk hu, div_eq_zero_iff]
    exact or_iff_left (by positivity)
  constructor
  · intro h
    have hu1 : k*u < 1 := lt_of_not_ge (fun h' =>
      (rad_neg (b := b) (by linarith) hk' h' hu).ne h)
    rcases lt_trichotomy (k*u) x with lt|eq|gt
    · exact (uniqueFn hk hk' hb (mul_pos hk0 hu) lt xl (eh.mpr h) ex).elim
    · exact eq
    · exact (uniqueFn hk hk' hb xp gt hu1 ex (eh.mpr h)).elim
  · intro e
    exact eh.mp (e.symm ▸ ex)

lemma axis {n b t : ℝ} (hn : 2 ≤ n) (hb : n/2 < b) (ht : 0 < t) : G n 1 b t ≠ 0 := by
  intro h
  have hl : t < 1 := by
    by_contra hn
    exact (rad_neg (k := 1) (b := b) le_rfl (by linarith : (1:ℝ) ≤ n)
      (by rw [one_mul]; exact le_of_not_gt hn) ht).ne h
  have hm : 0 < 1-t := sub_pos.mpr hl
  have hp : 0 < 1+t := by positivity
  have ep : ∀ z : ℝ, 0 < z → z*(z^2)^(-b) = z^(-(2*b-1)) := by
    intro z hz
    rw [← Real.rpow_natCast_mul hz.le]
    rw [show -(2*b-1) = 1 + (↑(2:ℕ):ℝ)*(-b) by norm_num; ring,
      Real.rpow_add hz, Real.rpow_one]
  have er : G n 1 b t = diff 1 1 (2*b-1) t - 2*(n-1)*t*(1+t^2)^(-b) := by
    unfold G diff pair
    simp only [one_mul]
    rw [show 1+t^2-2*t = (1-t)^2 by ring, show 1+t^2+2*t = (1+t)^2 by ring,
      ← ep _ hm, ← ep _ hp]
    ring
  obtain ⟨u,hu,eu⟩ := diff_mvt (s := 1) (a := 1) (b := 2*b-1)
    (by norm_num) le_rfl ht (by simpa using hl)
  have d := dd_lt (s := 1) (a := 1) (b := 2*b-1) (by norm_num) (by linarith)
    le_rfl hu.1 (by linarith [hu.2])
  rw [eu,show diff 1 1 (2*b-1) 0 = 0 by simp [diff],sub_zero,sub_zero] at d
  have d0 : dd 1 1 (2*b-1) 0 = 2*(2*b-1) := by simp [dd]; ring
  rw [d0,lt_div_iff₀ ht] at d
  have e : (1+t^2)^(-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left e (show 0 ≤ (n-1)*t by exact mul_nonneg (by linarith) ht.le), mul_pos (sub_pos.mpr hb) ht]

end Cross

