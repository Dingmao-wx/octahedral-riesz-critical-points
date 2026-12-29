import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

lemma mvt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) :
    ∃ x ∈ Ioo a b, deriv f x = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)

lemma start_pos {f : ℝ → ℝ} {d a : ℝ} (hz : f 0 = 0)
    (hd : HasDerivAt f d 0) (hp : 0 < d) (ha : 0 < a) :
    ∃ t ∈ Ioo 0 a, 0 < f t := by
  have h := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < a := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  obtain ⟨t, ht, ht0, hta⟩ := (h.and (h₁.and h₂)).exists
  change 0 < t at ht0
  change 0 < t⁻¹ • (f (0+t) - f 0) at ht
  rw [zero_add, hz, sub_zero, smul_eq_mul, inv_mul_eq_div] at ht
  exact ⟨t, ⟨ht0, hta⟩, (div_pos_iff_of_pos_right ht0).mp ht⟩

/-- An obstruction to two crossings, obtained by applying the mean value
theorem twice to each of two functions. -/
lemma one_crossing {h r q : ℝ → ℝ}
    (early : ∀ a : ℝ, 0 < a → ∃ t ∈ Ioo 0 a, 0 < h t)
    (dh : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ h x ∧
      ∃ w : ℝ, 0 < w ∧ deriv h x = w * (1 - r x))
    (r0 : r 0 = 1)
    (dr : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ r x ∧
      ∃ w : ℝ, 0 ≤ w ∧ deriv r x = w * q x)
    (mq : StrictMonoOn q (Ioo 0 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (za : h a = 0) (zb : h b = 0) : False := by
  obtain ⟨t, ⟨ht, hta⟩, pt⟩ := early a ha
  obtain ⟨x, ⟨hx, hxa⟩, dx⟩ := mvt (f := h) hta
    (fun z hz => (dh z ⟨ht.trans_le hz.1, hz.2.trans_lt (hab.trans hb)⟩).1)
  obtain ⟨y, ⟨hy, hyb⟩, dy⟩ := mvt (f := h) hab
    (fun z hz => (dh z ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩).1)
  have xp := ht.trans hx
  have xy := hxa.trans hy
  have yl := hyb.trans hb
  obtain ⟨u, up, ux⟩ := (dh x ⟨xp, xy.trans yl⟩).2
  obtain ⟨v, vp, vy⟩ := (dh y ⟨ha.trans hy, yl⟩).2
  have rx : 1 < r x := by
    rw [za] at dx
    have hn := div_neg_of_neg_of_pos (sub_neg.mpr pt) (sub_pos.mpr hta)
    by_contra hr
    have hr := le_of_not_gt hr
    exact (not_le_of_gt hn) (by rw [← dx, ux]; exact mul_nonneg up.le (sub_nonneg.mpr hr))
  have ry : r y = 1 := by
    rw [za, zb, sub_zero, zero_div, vy] at dy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_left vp.ne')).symm
  obtain ⟨s, ⟨hs, hsx⟩, ds⟩ := mvt (f := r) xp
    (fun z hz => (dr z ⟨hz.1, hz.2.trans (xy.trans yl).le⟩).1)
  obtain ⟨w, ⟨hw, hwy⟩, dw⟩ := mvt (f := r) xy
    (fun z hz => (dr z ⟨xp.le.trans hz.1, hz.2.trans yl.le⟩).1)
  have sl := hsx.trans (xy.trans yl)
  have wl := hwy.trans yl
  obtain ⟨i, ip, is⟩ := (dr s ⟨hs.le, sl.le⟩).2
  obtain ⟨j, jp, jw⟩ := (dr w ⟨(xp.trans hw).le, wl.le⟩).2
  rw [r0, is] at ds
  rw [ry, jw] at dw
  have qs : 0 < q s := by
    by_contra hn
    have hn := le_of_not_gt hn
    exact (not_le_of_gt (div_pos (sub_pos.mpr rx) (sub_pos.mpr xp)))
      (ds ▸ mul_nonpos_of_nonneg_of_nonpos ip hn)
  have qw := qs.trans (mq ⟨hs,sl⟩ ⟨xp.trans hw,wl⟩ (hsx.trans hw))
  exact (not_le_of_gt (div_neg_of_neg_of_pos (sub_neg.mpr rx) (sub_pos.mpr xy)))
    (dw ▸ mul_nonneg jp qw.le)

end Octa

