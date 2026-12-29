import Ratio

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def L (k b y : ℝ) := (M k y / A k y)^(-b)
def B (k b y : ℝ) := (P k y / A k y)^(-b)
def F (k b y : ℝ) := (1-y)*L k b y - (1+y)*B k b y - (2*(3-k)/k)*y
def H (k b y : ℝ) := F k b y / y
def dF (k b y : ℝ) :=
    -L k b y + (1-y)*(L k b y*(2*b*(k-y^2))/(A k y*M k y)) -
    (B k b y - (1+y)*(B k b y*(2*b*(k-y^2))/(A k y*P k y))) - 2*(3-k)/k

lemma forceD {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (F k b) (dF k b y) y := by
  obtain ⟨ha,hm,hp,_,_⟩ := bounds hk hb hy
  obtain ⟨da,dm,dp⟩ := basicD k y
  have dl : HasDerivAt (L k b) (L k b y*(2*b*(k-y^2))/(A k y*M k y)) y := by
    have hm' := (div_pos hm ha).ne'
    convert (dm.div da ha.ne').rpow_const (p := -b) (.inl hm') using 1
    rw [Real.rpow_sub_one hm']
    unfold L
    field_simp
    unfold M A
    ring
  have db : HasDerivAt (B k b) (-(B k b y*(2*b*(k-y^2))/(A k y*P k y))) y := by
    have hp' := (div_pos hp ha).ne'
    convert (dp.div da ha.ne').rpow_const (p := -b) (.inl hp') using 1
    rw [Real.rpow_sub_one hp']
    unfold B
    field_simp
    unfold P A
    ring
  have hi := hasDerivAt_id' y
  convert (((hi.const_sub 1).mul dl).sub ((hi.const_add 1).mul db)).sub
    (hi.const_mul (2*(3-k)/k)) using 1
  unfold dF
  ring

lemma shapeD {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (H k b) y ∧ ∃ w : ℝ, 0 < w ∧
      deriv (H k b) y = w * (1 - R k b y) := by
  have hy' := Ioo_subset_Icc_self hy
  obtain ⟨ha,hm,hp,_,hv⟩ := bounds hk hb hy'
  have d := (forceD hk hb hy').div (hasDerivAt_id' y) hy.1.ne'
  have hB : 0 < B k b y := Real.rpow_pos_of_pos (div_pos hp ha) _
  have hy0 := hy.1
  have hk0 : 0 < k := by linarith
  have eq : (P k y / M k y) ^ (b+1) = L k b y / B k b y * (P k y / M k y) := by
    rw [Real.rpow_add (div_pos hp hm), Real.rpow_one]
    unfold L B
    rw [Real.rpow_neg (div_pos hm ha).le, Real.rpow_neg (div_pos hp ha).le,
      inv_div_inv, ← Real.div_rpow (div_pos hp ha).le (div_pos hm ha).le,
      div_div_div_cancel_right₀ ha.ne']
  refine ⟨d.differentiableAt, B k b y * V k b y / (y^2*A k y*P k y),
    by positivity, ?_⟩
  unfold H R
  rw [d.deriv, eq]
  unfold dF F
  field_simp
  unfold U V C
  ring

lemma force_start {k b : ℝ} (hk : 2 ≤ k) (hb : 3/2 < b) (a : ℝ) (ha : 0 < a) :
    ∃ t ∈ Ioo 0 a, 0 < F k b t := by
  have hk0 : 0 < k := by linarith
  have hf : F k b 0 = 0 := by simp [F,L,B,M,P,A]
  have hd : 0 < dF k b 0 := by
    have h : dF k b 0 = (4*b-6)/k := by
      simp [dF,L,B,M,P,A,hk0.ne']
      field_simp
      ring
    rw [h]
    exact div_pos (by linarith) hk0
  exact start_pos hf (forceD hk (by linarith : 0 < b) (by simp)) hd ha

lemma uniqueF {k b a d : ℝ} (hk : 2 ≤ k) (hb : 3/2 < b)
    (ha : 0 < a) (had : a < d) (hd : d < 1) (za : F k b a = 0) (zd : F k b d = 0) :
    False := by
  have hb0 : 0 < b := by linarith
  have hk0 : 0 < k := by linarith
  refine one_crossing (h := H k b) (r := R k b) (q := fun y => Q k b (y^2))
    ?_ (fun _ hy => shapeD hk hb0 hy) ?_ (fun _ hy => ratioD hk hb0 hy)
    (qmono hk hb0) ha had hd ?_ ?_
  · intro x hx
    obtain ⟨t, ht, h⟩ := force_start hk hb x hx
    exact ⟨t,ht,div_pos h ht.1⟩
  · simp [R,U,V,C,M,P,A,hk0.ne']
  · simp [H,za]
  · simp [H,zd]

end Octa

