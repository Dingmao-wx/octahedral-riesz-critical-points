import Calculus

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

def Q (k b t : ℝ) := -2*b^2*(k-t)^2*(1-t) +
  b*(3*k^3-6*k^2+5*k^2*t+(6-7*k)*t^2-t^3) +
  (6*k^3-4*k^2+(12*k^2-16*k)*t+(6*k-4)*t^2)

lemma qmono {k b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) :
    StrictMonoOn (fun y => Q k b (y^2)) (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hs : 0 < x^2 := pow_pos hx.1 2
  have ht : 0 < y^2 := pow_pos hy.1 2
  have hst : x^2 < y^2 := by nlinarith [hx.1]
  have ht1 : y^2 < 1 := by nlinarith [hy.1, hy.2]
  change Q k b (x^2) < Q k b (y^2)
  generalize x^2 = s, y^2 = t at *
  have hs1 := hst.trans ht1
  have H : 0 < 5*k^2-(7*k-6)*(s+t)-(s^2+s*t+t^2) := by
    nlinarith [mul_nonneg (show 0 ≤ 7*k-6 by linarith)
      (show 0 ≤ 2-(s+t) by linarith), mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr ht1.le),
      mul_nonneg hs.le (sub_nonneg.mpr ht1.le), sq_nonneg (k-2)]
  have K : 0 < 12*k^2-16*k+(6*k-4)*(s+t) := by
    nlinarith [mul_pos (show 0 < 6*k-4 by linarith) (add_pos hs ht)]
  have J : 0 < (k-t)^2+(2*k-s-t)*(1-s) := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) (by linarith))
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr hst)
    (add_pos (add_pos (mul_pos (show 0 < 2*b^2 by positivity) J) (mul_pos hb H)) K)
    using 1
  unfold Q
  ring

def A (k y : ℝ) := k+y^2
def M (k y : ℝ) := A k y - 2*y
def P (k y : ℝ) := A k y + 2*y
def C (k b y : ℝ) := 2*b*y*(k-y^2)
def U (k b y : ℝ) := A k y*M k y - C k b y*(1-y)
def V (k b y : ℝ) := A k y*P k y + C k b y*(1+y)
def dU (k b y : ℝ) := 2*y*M k y + A k y*(2*y-2) -
    (2*b*(k-3*y^2)*(1-y)-C k b y)
def dV (k b y : ℝ) := 2*y*P k y + A k y*(2*y+2) +
    (2*b*(k-3*y^2)*(1+y)+C k b y)

lemma certificate (k b y : ℝ) :
    (dU k b y * V k b y - U k b y * dV k b y) * (M k y * P k y) +
      4*(k-y^2)*(b+1)*U k b y*V k b y =
    8*b*y^2*(k-y^2)*Q k b (y^2) := by
  unfold dU dV U V C M P A Q
  ring

lemma bounds {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Icc (0:ℝ) 1) :
    0 < A k y ∧ 0 < M k y ∧ 0 < P k y ∧ 0 < k-y^2 ∧ 0 < V k b y := by
  have ha : 0 < A k y := by unfold A; nlinarith
  have hm : 0 < M k y := by unfold M A; nlinarith [sq_nonneg (y-1)]
  have hp : 0 < P k y := by unfold P; linarith [hy.1]
  have ht : 0 < k-y^2 := by nlinarith [hy.1,hy.2]
  refine ⟨ha,hm,hp,ht,?_⟩
  have hy0 := hy.1
  unfold V C
  positivity

end Octa

