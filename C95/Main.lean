module

public import C95.TurnFinal
public import C95.Routing

/-! Adapted from Jing Qian's C95/Main.lean, revision 0e56915 (MIT).
The winding argument replaces the last part of the proof. -/
@[expose] public section

namespace C95

theorem ring_loading_upper_bound : RingLoadingGoal := by
  by_contra h
  obtain ⟨rs, hnorm⟩ := reduce_to_normalized h
  obtain ⟨C, _⟩ := exists_two_references hnorm
  exact no_two_ref_context C

theorem ring_loading_229_184
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 229 / 184 :=
  ring_loading_upper_bound m u v hu hv hd

/-- Edgewise bound on the physical ring, with arbitrary fractional
routing and no optimality hypothesis. Demand sizes are real. -/
theorem ring_loads_229_184
    {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e, Ring.load s t a b e ≤ Ring.load s t u v e + (229 / 184) * D :=
  Ring.roundRouting (c:=229/184) (by norm_num) ring_loading_229_184 s t u v D hD hst hu hv hcap

end C95
