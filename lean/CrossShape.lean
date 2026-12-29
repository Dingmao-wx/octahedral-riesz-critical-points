import Secant

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

lemma falling {h r q : ℝ → ℝ}
    (early : ∀ a : ℝ, 0 < a → ∃ t ∈ Ioo 0 a, 0 < h t)
    (dh : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ h x ∧
      ∃ w : ℝ, 0 < w ∧ deriv h x = w * (1 - r x))
    (r0 : r 0 = 1)
    (dr : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ r x ∧
      ∃ w : ℝ, 0 ≤ w ∧ deriv r x = w * q x)
    (mq : StrictMonoOn q (Ioo 0 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (za : h a = 0)  : deriv h b < 0 := by
  obtain ⟨t, ⟨ht, hta⟩, pt⟩ := early a ha
  obtain ⟨x, ⟨hx, hxa⟩, dx⟩ := mvt (f := h) hta
    (fun z hz => (dh z ⟨ht.trans_le hz.1, hz.2.trans_lt (hab.trans_lt hb)⟩).1)
  have xp := ht.trans hx
  have xy := hxa.trans_le hab
  have yl := hb
  obtain ⟨u, up, ux⟩ := (dh x ⟨xp, xy.trans yl⟩).2
  obtain ⟨v, vp, vy⟩ := (dh b ⟨ha.trans_le hab, yl⟩).2
  have rx : 1 < r x := by
    rw [za] at dx
    have hn := div_neg_of_neg_of_pos (sub_neg.mpr pt) (sub_pos.mpr hta)
    by_contra hr
    have hr := le_of_not_gt hr
    exact (not_le_of_gt hn) (by rw [← dx, ux]; exact mul_nonneg up.le (sub_nonneg.mpr hr))
  rw [vy]
  apply mul_neg_of_pos_of_neg vp
  apply sub_neg.mpr
  by_contra hle
  have ry := le_of_not_gt hle
  obtain ⟨s, ⟨hs, hsx⟩, ds⟩ := mvt (f := r) xp
    (fun z hz => (dr z ⟨hz.1, hz.2.trans (xy.trans yl).le⟩).1)
  obtain ⟨w, ⟨hw, hwy⟩, dw⟩ := mvt (f := r) xy
    (fun z hz => (dr z ⟨xp.le.trans hz.1, hz.2.trans yl.le⟩).1)
  have sl := hsx.trans (xy.trans yl)
  have wl := hwy.trans yl
  obtain ⟨i, ip, is⟩ := (dr s ⟨hs.le, sl.le⟩).2
  obtain ⟨j, jp, jw⟩ := (dr w ⟨(xp.trans hw).le, wl.le⟩).2
  rw [r0, is] at ds
  rw [jw] at dw
  have qs : 0 < q s := by
    by_contra hn
    have hn := le_of_not_gt hn
    exact (not_le_of_gt (div_pos (sub_pos.mpr rx) (sub_pos.mpr xp)))
      (ds ▸ mul_nonpos_of_nonneg_of_nonpos ip hn)
  have qw := qs.trans (mq ⟨hs,sl⟩ ⟨xp.trans hw,wl⟩ (hsx.trans hw))
  exact (not_le_of_gt (div_neg_of_neg_of_pos (sub_neg.mpr (ry.trans_lt rx)) (sub_pos.mpr xy)))
    (dw ▸ mul_nonneg jp qw.le)


def Fn (n k b y : ℝ) := F k b y - (2*(n-3)/k)*y
def Hn (n k b y : ℝ) := H k b y - 2*(n-3)/k

lemma Fn_eq {y : ℝ} (n k b : ℝ) (hy : y ≠ 0) : Fn n k b y = y * Hn n k b y := by
  unfold Fn Hn H
  field_simp
  ring

lemma force_start {k b n : ℝ} (hn : k ≤ n) (hk : 2 ≤ k) (hb : n/2 < b) (a : ℝ) (ha : 0 < a) :
    ∃ t ∈ Ioo 0 a, 0 < Fn n k b t := by
  have hk0 : 0 < k := by linarith
  have hf : Fn n k b 0 = 0 := by simp [Fn,F,L,B,M,P,A]
  have hd : 0 < (dF k b 0 - 2*(n-3)/k) := by
    have h : (dF k b 0 - 2*(n-3)/k) = (4*b-2*n)/k := by
      simp [dF,L,B,M,P,A,hk0.ne']
      field_simp
      ring
    rw [h]
    exact div_pos (by linarith) hk0
  have d := (forceD hk (by linarith : 0 < b) (y := 0) (by simp)).sub
    ((hasDerivAt_id' (0:ℝ)).const_mul (2*(n-3)/k))
  rw [mul_one] at d
  exact start_pos hf d hd ha


lemma downward {n k b a z : ℝ} (hk : 2 ≤ k) (hn : k ≤ n) (hb : n/2 < b)
    (ha : 0 < a) (haz : a ≤ z) (hz : z < 1) (za : Fn n k b a = 0) :
    deriv (Hn n k b) z < 0 := by
  have hb0 : 0 < b := by linarith
  have hk0 : 0 < k := by linarith
  refine falling (h := Hn n k b) (r := R k b) (q := fun y => Q k b (y^2))
    ?_ ?_ ?_ (fun _ hy => ratioD hk hb0 hy) (qmono hk hb0) ha haz hz ?_
  · intro x hx
    obtain ⟨t, ht, h⟩ := force_start hn hk hb x hx
    rw [Fn_eq _ _ _ ht.1.ne'] at h
    exact ⟨t,ht,pos_of_mul_pos_right h ht.1.le⟩
  · intro y hy
    obtain ⟨d,w,hw,e⟩ := shapeD hk hb0 hy
    have de := d.hasDerivAt.sub_const (2*(n-3)/k)
    exact ⟨de.differentiableAt,w,hw,de.deriv.trans e⟩
  · simp [R,U,V,C,M,P,A,hk0.ne']
  · rw [Fn_eq _ _ _ ha.ne'] at za
    exact (mul_eq_zero.mp za).resolve_left ha.ne'

lemma uniqueFn {n k b a d : ℝ} (hk : 2 ≤ k) (hn : k ≤ n) (hb : n/2 < b)
    (ha : 0 < a) (had : a < d) (hd : d < 1) (za : Fn n k b a = 0)
    (zd : Fn n k b d = 0) : False := by
  have df (z : ℝ) (hz : z ∈ Icc a d) : DifferentiableAt ℝ (Hn n k b) z :=
    (shapeD hk (show 0 < b by linarith) ⟨ha.trans_le hz.1,hz.2.trans_lt hd⟩).1.sub_const _
  obtain ⟨z,hz,e⟩ := mvt had df
  have h := downward hk hn hb ha hz.1.le (hz.2.trans hd) za
  rw [Fn_eq _ _ _ ha.ne'] at za
  rw [Fn_eq _ _ _ (ha.trans had).ne'] at zd
  rw [e,(mul_eq_zero.mp za).resolve_left ha.ne',
    (mul_eq_zero.mp zd).resolve_left (ha.trans had).ne',sub_zero,zero_div] at h
  exact lt_irrefl _ h
end Cross

