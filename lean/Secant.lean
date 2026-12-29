import Radial

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def dd (s a b t : ℝ) := s*b*((a-s*t)^(-b-1) + (a+s*t)^(-b-1))

lemma derivDiff {s a b t : ℝ} (hm : 0 < a-s*t) (hp : 0 < a+s*t) :
    HasDerivAt (diff s a b) (dd s a b t) t := by
  have h := (hasDerivAt_id' t).const_mul s
  convert ((h.const_sub a).rpow_const (p := -b) (.inl hm.ne')).sub
    ((h.const_add a).rpow_const (p := -b) (.inl hp.ne')) using 1
  unfold dd
  ring

lemma dd_lt {s a b x y : ℝ} (hs : 0 < s) (hb : 0 < b) (hx : 0 ≤ x)
    (hxy : x < y) (hy : s*y < a) : dd s a b x < dd s a b y := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt (dd s a b)
      (s^2*b*(b+1)*((a-s*t)^(-b-1-1) - (a+s*t)^(-b-1-1))) t := by
    intro t ht
    have hm : 0 < a-s*t := sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hs.le).trans_lt hy)
    have hp : 0 < a+s*t := by linarith [mul_nonneg hs.le (hx.trans ht.1)]
    have h := (hasDerivAt_id' t).const_mul s
    convert (((h.const_sub a).rpow_const (p := -b-1) (.inl hm.ne')).add
      ((h.const_add a).rpow_const (p := -b-1) (.inl hp.ne'))).const_mul (s*b) using 1
    ring
  obtain ⟨t,ht,he⟩ := mvt (f := dd s a b) hxy (fun z hz => (hd z hz).differentiableAt)
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv] at he
  have hm := sub_pos.mpr ((mul_lt_mul_of_pos_left ht.2 hs).trans hy)
  have hl : a-s*t < a+s*t := by linarith [mul_pos hs (hx.trans_lt ht.1)]
  have hpow : (a+s*t)^(-b-1-1) < (a-s*t)^(-b-1-1) :=
    Real.rpow_lt_rpow_of_neg hm hl (by linarith)
  apply sub_pos.mp
  apply (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp
  rw [← he]
  exact mul_pos (by positivity) (sub_pos.mpr hpow)

lemma diff_mvt {s a b x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hxy : x < y) (hy : s*y < a) :
    ∃ t ∈ Ioo x y, dd s a b t = (diff s a b y - diff s a b x)/(y-x) := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt (diff s a b) (dd s a b t) t := by
    intro t ht
    have hm := sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hs.le).trans_lt hy)
    exact derivDiff hm (by linarith [mul_nonneg hs.le (hx.trans ht.1)])
  exact exists_hasDerivAt_eq_slope _ _ hxy
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))

lemma secant {a b x y w : ℝ} (hb : 0 < b) (hx : 0 < x) (hxy : x < y)
    (hy : 2*y < a) (ex : diff 2 a b x = x*w) (ey : diff 2 a b y = y*w) : False := by
  obtain ⟨t,ht,et⟩ := diff_mvt (b := b) (s := 2) (a := a) (by norm_num) le_rfl hx (by linarith)
  obtain ⟨u,hu,eu⟩ := diff_mvt (b := b) (by norm_num) hx.le hxy hy
  have h := dd_lt (s := 2) (a := a) (by norm_num) hb ht.1.le (ht.2.trans hu.1) (by linarith [hu.2])
  rw [et,eu,ex,ey,show diff 2 a b 0 = 0 by simp [diff],sub_zero,sub_zero,
    ← sub_mul,mul_div_cancel_left₀ _ hx.ne',mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy.ne')] at h
  exact lt_irrefl _ h

lemma axis {b t : ℝ} (hb : 3/2 < b) (ht : 0 < t) : rad 1 b t ≠ 0 := by
  intro h
  have hl : t < 1 := by
    by_contra hn
    exact (rad_neg (k := 1) (b := b) le_rfl (by norm_num)
      (by rw [one_mul]; exact le_of_not_gt hn) ht).ne h
  have hm : 0 < 1-t := sub_pos.mpr hl
  have hp : 0 < 1+t := by positivity
  have ep : ∀ z : ℝ, 0 < z → z*(z^2)^(-b) = z^(-(2*b-1)) := by
    intro z hz
    rw [← Real.rpow_natCast_mul hz.le]
    rw [show -(2*b-1) = 1 + (↑(2:ℕ):ℝ)*(-b) by norm_num; ring,
      Real.rpow_add hz, Real.rpow_one]
  have er : rad 1 b t = diff 1 1 (2*b-1) t - 4*t*(1+t^2)^(-b) := by
    unfold rad diff pair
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
  nlinarith [mul_le_mul_of_nonneg_left e ht.le, mul_pos (sub_pos.mpr hb) ht]

end Octa

