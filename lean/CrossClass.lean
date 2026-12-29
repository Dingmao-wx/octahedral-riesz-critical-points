import CrossThreshold
import CrossLayers

noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

variable {d : ℕ} {p : ℝ}
def Radii (d : ℕ) (p : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ k, 0 < u k) ∧ ∀ k, 2 ≤ k → k ≤ d →
    (k:ℝ) * u k < 1 ∧ ∀ t : ℝ, 0 < t → (G d k (p/2+1) t = 0 ↔ t = u k)

lemma radii_exist (hp : (d:ℝ)-2 < p) : ∃ u, Radii d p u := by
  have e (k : ℕ) : ∃ a : ℝ, 0 < a ∧ (2 ≤ k → k ≤ d →
      (k:ℝ)*a < 1 ∧ ∀ t : ℝ, 0 < t → (G d k (p/2+1) t = 0 ↔ t = a)) := by
    by_cases h : 2 ≤ k ∧ k ≤ d
    · have hk : (2:ℝ) ≤ k := by exact_mod_cast h.1
      have hd : (k:ℝ) ≤ d := by exact_mod_cast h.2
      obtain ⟨a,ha,he⟩ := rad_root hk hd (by linarith : (d:ℝ)/2 < p/2+1)
      exact ⟨a,ha,fun _ _ => he⟩
    · exact ⟨1,one_pos,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose u hu he using e
  exact ⟨u,hu,he⟩

lemma classify (hd : 2 ≤ d) (hp : (d:ℝ)-2 < p) {u : ℕ → ℝ} (hu : Radii d p u)
    (x : Point d) : x ∈ equilibria d p ↔ size x ≠ 1 ∧ pattern (u (size x)) x := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  have hl := size_le x
  constructor
  · intro hc
    by_cases hx : x = 0
    · subst x
      simp [pattern,size,supp]
    obtain ⟨t,ht,h,e⟩ := get_pattern hp0 hc hx
    have h1 : size x ≠ 1 := by
      intro h1
      rw [h1,Nat.cast_one] at e
      exact axis hd' (by linarith : (d:ℝ)/2 < p/2+1) ht e
    have h0 := mt size_zero.mp hx
    rw [( (hu.2 _ (by omega : 2 ≤ size x) hl).2 t ht).mp e] at h
    exact ⟨h1,h⟩
  · rintro ⟨h1,h⟩
    by_cases h0 : size x = 0
    · rw [size_zero.mp h0]; exact origin hp0
    have hk : 2 ≤ size x := by omega
    exact of_layer hp0 hk (hu.1 _) (((hu.2 _ hk hl).2 _ (hu.1 _)).mpr rfl) ⟨h,rfl⟩

lemma below_threshold (hd : 2 ≤ d) (hp : 0 < p) (hle : p ≤ (d:ℝ)-2)
    {x : Point d} (hc : x ∈ equilibria d p) : size x < d := by
  apply lt_of_le_of_ne (size_le x)
  intro h
  have hx : x ≠ 0 := fun e => by have := size_zero.mpr e; omega
  obtain ⟨t,ht,_,he⟩ := get_pattern hp hc hx
  rw [h] at he
  exact no_full (by exact_mod_cast hd) (by linarith : 0 < p/2+1) (by linarith) ht he

end Cross

