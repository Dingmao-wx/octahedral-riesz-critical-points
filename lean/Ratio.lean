import Mathlib.Tactic.LinearCombination
import Polynomial

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def R (k b y : ℝ) := (P k y / M k y) ^ (b+1) * (U k b y / V k b y)

lemma basicD (k y : ℝ) :
    HasDerivAt (A k) (2*y) y ∧ HasDerivAt (M k) (2*y-2) y ∧
    HasDerivAt (P k) (2*y+2) y := by
  have ha : HasDerivAt (A k) (2*y) y := by
    unfold A
    convert ((hasDerivAt_id' y).pow 2).const_add k using 1
    norm_num
  have h := (hasDerivAt_id' y).const_mul (2:ℝ)
  rw [mul_one] at h
  exact ⟨ha,ha.sub h,ha.add h⟩

lemma polyD (k b y : ℝ) :
    HasDerivAt (U k b) (dU k b y) y ∧ HasDerivAt (V k b) (dV k b y) y := by
  obtain ⟨ha,hm,hp⟩ := basicD k y
  have hi := hasDerivAt_id' y
  have hc : HasDerivAt (C k b) (2*b*(k-3*y^2)) y := by
    convert (hi.const_mul (2*b)).mul ((hi.pow 2).const_sub k) using 1
    norm_num
    ring
  constructor
  · convert (ha.mul hm).sub (hc.mul (hi.const_sub 1)) using 1
    unfold dU
    ring
  · convert (ha.mul hp).add (hc.mul (hi.const_add 1)) using 1
    unfold dV
    ring

lemma ratioD {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (R k b) y ∧ ∃ w : ℝ, 0 ≤ w ∧
    deriv (R k b) y = w * Q k b (y^2) := by
  obtain ⟨_,hm,hp,ht,hv⟩ := bounds hk hb hy
  obtain ⟨_,dm,dp⟩ := basicD k y
  obtain ⟨du,dv⟩ := polyD k b y
  have hpm := div_pos hp hm
  have h : HasDerivAt (fun z => (P k z / M k z) ^ (b+1))
      ((P k y / M k y) ^ (b+1) * (4*(k-y^2)*(b+1)) / (M k y * P k y)) y := by
    convert (dp.div dm hm.ne').rpow_const (p := b+1) (.inl hpm.ne') using 1
    rw [Real.rpow_sub_one hpm.ne']
    field_simp
    unfold M P A
    ring
  have d := h.mul (du.div dv hv.ne')
  refine ⟨d.differentiableAt,
    (P k y / M k y) ^ (b+1) * (8*b*y^2*(k-y^2)) / (M k y * P k y * V k b y ^ 2),
    by positivity, ?_⟩
  unfold R
  rw [d.deriv]
  have eq := certificate k b y
  field_simp
  linear_combination ((P k y / M k y) ^ (b+1)) * V k b y ^ 3 * M k y * P k y * eq

end Octa

