import CrossRadial

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

lemma negative_slope {n k b t : ℝ} (hk : 2 ≤ k) (hn : k ≤ n) (hb : n/2 < b)
    (ht : 0 < t) (hz : G n k b t = 0) :
    ∃ c : ℝ, c < 0 ∧ HasDerivAt (G n k b) c t := by
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < b := by linarith
  have hkt := mul_pos hk0 ht
  have hu : k*t < 1 := lt_of_not_ge (fun h =>
    (rad_neg (b := b) (by linarith) hn h ht).ne hz)
  have he : Fn n k b (k*t) = 0 := by rw [rescale hk ht,hz,zero_div]
  have hd := downward hk hn hb hkt le_rfl hu he
  rw [Fn_eq n k b hkt.ne'] at he
  have hh := (mul_eq_zero.mp he).resolve_left hkt.ne'
  have d : DifferentiableAt ℝ (Hn n k b) (k*t) :=
    (shapeD hk hb0 ⟨hkt,hu⟩).1.sub_const _
  have di := hasDerivAt_id' t
  have dk := di.const_mul k
  have dw := (((di.pow 2).const_mul k).const_add (1:ℝ)).rpow_const (p := -b)
    (.inl (by dsimp; positivity))
  have e := (dk.mul (d.hasDerivAt.comp t dk)).mul dw
  refine ⟨_, ?_, e.congr_of_eventuallyEq ?_⟩
  · simp only [Function.comp_apply,hh,mul_zero,zero_mul,zero_add,add_zero,mul_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hkt (mul_neg_of_neg_of_pos hd hk0))
      (by positivity)
  · filter_upwards [lt_mem_nhds ht] with u hu'
    change G n k b u = k*u * Hn n k b (k*u) * (1+k*u^2)^(-b)
    rw [← Fn_eq _ _ _ (mul_pos hk0 hu').ne', rescale hk hu',div_mul_cancel₀ _ (by positivity)]
end Cross

