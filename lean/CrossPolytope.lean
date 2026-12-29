import CrossCount
import CrossOrbit
import CrossMorse

noncomputable section
open Set
namespace Cross

/-- Every finite non-source critical point, with the orbit counts and Morse indices. -/
theorem classification {d : ℕ} {p : ℝ} (hd : 2 ≤ d) (hp : (d:ℝ) - 2 < p) :
    ∃ u : ℕ → ℝ, Radii d p u ∧
      (∀ x : Point d, x ∈ equilibria d p ↔ size x ≠ 1 ∧ pattern (u (size x)) x) ∧
      (∀ w : Word d, 0 < wt w → ∀ t : ℝ, 0 < t →
        (decode t w ∈ equilibria d p ↔ wt w ≠ 1 ∧ t = u (wt w))) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ d →
        (layer d k (u k)).ncard = d.choose k * 2^k ∧
        ∀ v ∈ layer d k (u k), layer d k (u k) = orbit v) ∧
      (equilibria d p).Finite ∧ (equilibria d p).ncard = 3^d - 2*d ∧
      (0 : Point d) ∈ equilibria d p ∧ Morse p (0 : Point d) 0 ∧
      (∀ x ∈ equilibria d p, x ≠ 0 → Morse p x (d - size x + 1)) := by
  obtain ⟨u,hu⟩ := radii_exist hp
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨u,hu,classify hd hp hu,fun _ h _ h' => ray_iff hd hp hu h h',
    fun k _ _ => ⟨layer_card d k (hu.1 k),fun _ hv => layer_orbit hv⟩,
    (total hd hp).1,(total hd hp).2,origin (by linarith),center_morse hd hp,
    fun _ hc hx => noncentral_morse hd hp hc hx⟩

theorem sharp {d : ℕ} {p : ℝ} (hd : 2 ≤ d) (hp : 0 < p) :
    (∃ x ∈ equilibria d p, size x = d) ↔ (d:ℝ)-2 < p := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact lt_of_not_ge fun hle => (below_threshold hd hp hle hx).ne h
  · intro h
    obtain ⟨u,hu⟩ := radii_exist h
    let w : Word d := fun _ => some true
    have hw : wt w = d := by simp [wt,active,w]
    refine ⟨decode (u d) w,?_,(decode_spec (hu.1 d) w).2.2.trans hw⟩
    rw [ray_iff hd h hu (by omega : 0 < wt w) (hu.1 d),hw]
    exact ⟨by omega,rfl⟩

theorem zero_power (d : ℕ) (x : Point d) : riesz 0 x = 2*d := by
  simp [riesz,mul_comm]
  ring

theorem gradient (p : ℝ) {d : ℕ} {x : Point d} (hx : nonsource x) :
    ∃ D : Point d →L[ℝ] ℝ, HasFDerivAt (riesz p) D x ∧ ∀ v, D v = dot (grad p x) v := by
  rw [model_eq]
  exact gradient_eq p ((away_iff x).mp hx)

theorem octahedron {p : ℝ} (hp : 1 < p) : (equilibria 3 p).ncard = 21 := by
  have h : ((3:ℕ):ℝ)-2 < p := by norm_num; linarith
  exact (total (by norm_num : 2 ≤ (3:ℕ)) h).2

end Cross

#print axioms Cross.classification
#print axioms Cross.sharp
#print axioms Cross.hessian_at_threshold
#print axioms Cross.zero_power
#print axioms Cross.gradient

#print axioms Cross.octahedron

