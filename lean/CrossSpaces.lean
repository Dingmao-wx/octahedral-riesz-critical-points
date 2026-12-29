import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Dimension.Constructions
import CrossHessian

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

open Module
variable {d : ℕ} {x : Point d}
def restrict (x : Point d) : Point d →ₗ[ℝ] (↥(supp x) → ℝ) where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inactive (x : Point d) := LinearMap.ker (restrict x)
def normal (x : Point d) := inactive x ⊔ Submodule.span ℝ {x}
def tangent (x : Point d) : Submodule ℝ (Point d) where
  carrier := {v | dot x v = 0 ∧ ∀ i, x i = 0 → v i = 0}
  zero_mem' := by simp [dot]
  add_mem' := by
    intro v w hv hw
    exact ⟨by rw [dot_add',hv.1,hw.1,add_zero],fun i hi =>
      by rw [Pi.add_apply,hv.2 i hi,hw.2 i hi,add_zero]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨by rw [dot_smul',hv.1,mul_zero],fun i hi =>
      by rw [Pi.smul_apply,hv.2 i hi,smul_zero]⟩

lemma mem_inactive {v : Point d} :
    v ∈ inactive x ↔ ∀ i, x i ≠ 0 → v i = 0 := by
  rw [inactive,LinearMap.mem_ker]
  constructor
  · intro h i hi
    exact congrFun h ⟨i,mem_supp.mpr hi⟩
  · intro h
    funext i
    exact h i (mem_supp.mp i.property)

lemma perp {v w : Point d} (hv : v ∈ inactive x) (hw : ∀ i, x i = 0 → w i = 0) :
    dot w v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x i = 0
  · exact mul_eq_zero_of_left (hw i hi) _
  · exact mul_eq_zero_of_right _ (mem_inactive.mp hv i hi)

lemma inactive_rank (x : Point d) : finrank ℝ (inactive x) = d - size x := by
  have h : Function.Surjective (restrict x) := by
    intro f
    refine ⟨fun i => if hi : i ∈ supp x then f ⟨i,hi⟩ else 0,?_⟩
    funext i
    change (if hi : i.val ∈ supp x then f ⟨i.val,hi⟩ else 0) = f i
    rw [dif_pos i.property]
  have e := (restrict x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,
    Fintype.card_coe] at e
  unfold inactive size
  omega

lemma normal_rank (hx : x ≠ 0) : finrank ℝ (normal x) = d - size x + 1 := by
  have hd : Disjoint (inactive x) (Submodule.span ℝ {x}) := by
    apply Submodule.disjoint_def.mpr
    intro v hv hw
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have e := perp (w := x) hv (fun _ h => h)
    rw [dot_smul'] at e
    rw [(mul_eq_zero.mp e).resolve_right (dot_pos hx).ne',zero_smul]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (inactive x) (Submodule.span ℝ {x})
  rw [disjoint_iff.mp hd,finrank_bot,add_zero,inactive_rank,finrank_span_singleton hx] at e
  exact e

lemma span_all (hx : x ≠ 0) : normal x ⊔ tangent x = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro v
  let w : Point d := fun i => if x i = 0 then v i else 0
  have hw : w ∈ inactive x := mem_inactive.mpr (fun i hi => if_neg hi)
  let c := dot x v / dot x x
  have h : w + c • x ∈ normal x :=
    Submodule.mem_sup.mpr ⟨w,hw,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,h,v - (w + c • x),?_,by abel⟩
  constructor
  · rw [sub_eq_add_neg,dot_add',← neg_one_smul ℝ (w + c • x),dot_smul',dot_add',
      perp hw (fun _ h => h),dot_smul']
    unfold c
    rw [div_mul_cancel₀ _ (dot_pos hx).ne']
    ring
  · intro i hi
    simp [w,hi]

end Cross

