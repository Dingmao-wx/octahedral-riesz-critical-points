import CrossRadial

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

def testRatio (n b y : ℝ) := (1-y)/(1+y)*(P n y / M n y)^b

lemma testD {n b y : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (testRatio n b) (((P n y / M n y)^b * 2) /
      ((1+y)^2*M n y*P n y) * (2*b*(n-y^2)*(1-y^2)-M n y*P n y)) y := by
  obtain ⟨_,hm,hp,_,_⟩ := bounds hn hb hy
  obtain ⟨_,dm,dp⟩ := basicD n y
  have hpm := div_pos hp hm
  have hd : HasDerivAt (fun z => (P n z / M n z) ^ b)
      ((P n y / M n y) ^ b * (4*(n-y^2)*b) / (M n y * P n y)) y := by
    convert (dp.div dm hm.ne').rpow_const (p := b) (.inl hpm.ne') using 1
    rw [Real.rpow_sub_one hpm.ne']
    field_simp
    unfold M P A
    ring
  have hi := hasDerivAt_id' y
  have h : 0 < 1+y := by linarith [hy.1]
  convert (((hi.const_sub 1).div (hi.const_add 1) h.ne').mul hd) using 1
  field_simp
  ring

lemma no_full {n b u : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hb' : b ≤ n/2)
    (hu : 0 < u) : G n n b u ≠ 0 := by
  intro h
  have hn0 : 0 < n := by linarith
  let y := n*u
  have hy : 0 < y := mul_pos hn0 hu
  have h1 : y < 1 := lt_of_not_ge (fun h' =>
    (rad_neg (b := b) (by linarith) (le_refl n) h' hu).ne h)
  have e : Fn n n b y = 0 := by unfold y; rw [rescale hn hu,h,zero_div]
  have e' : (1-y)*L n b y = (1+y)*B n b y := by
    unfold Fn F at e
    field_simp at e
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show n*((1-y)*L n b y-(1+y)*B n b y) = 0 by
      linarith)).resolve_left hn0.ne'
  obtain ⟨ha,hm,hp,_,_⟩ := bounds hn hb (show y ∈ Icc (0:ℝ) 1 from ⟨hy.le,h1.le⟩)
  have q : (P n y / M n y) ^ b = L n b y / B n b y := by
    unfold L B
    rw [Real.rpow_neg (div_pos hm ha).le, Real.rpow_neg (div_pos hp ha).le,
      inv_div_inv, ← Real.div_rpow (div_pos hp ha).le (div_pos hm ha).le,
      div_div_div_cancel_right₀ ha.ne']
  have ey : testRatio n b y = 1 := by
    have hp' : 0 < B n b y := Real.rpow_pos_of_pos (div_pos hp ha) _
    unfold testRatio
    rw [q,div_mul_div_comm,div_eq_one_iff_eq (by positivity)]
    exact e'
  have e0 : testRatio n b 0 = 1 := by simp [testRatio,P,M,A,hn0.ne']
  obtain ⟨t,ht,et⟩ := mvt (f := testRatio n b) hy
    (fun t ht => (testD hn hb ⟨ht.1,ht.2.trans h1.le⟩).differentiableAt)
  have hti : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,(ht.2.trans h1).le⟩
  rw [(testD hn hb hti).deriv,ey,e0,sub_self,zero_div] at et
  obtain ⟨_,mt,pt,nt,_⟩ := bounds hn hb hti
  have he : n^2 ≤ M n t * P n t := by
    unfold M P A
    nlinarith [mul_nonneg (show 0 ≤ 2*n-4 by linarith) (sq_nonneg t),sq_nonneg (t^2)]
  have ht0 := ht.1
  have hlt : 2*b*(n-t^2)*(1-t^2) < M n t * P n t := by
    apply lt_of_lt_of_le _ he
    have h2 : 2*b*(n-t^2) < n^2 := by
      nlinarith [mul_pos hb (pow_pos ht0 2), mul_le_mul_of_nonneg_right hb' hn0.le]
    nlinarith [mul_pos (mul_pos (by positivity : 0 < 2*b) nt) (pow_pos ht0 2)]
  exact (mul_neg_of_pos_of_neg (show 0 < (P n t / M n t)^b * 2 /
    ((1+t)^2*M n t*P n t) by positivity) (sub_neg.mpr hlt)).ne et

end Cross

