module

public import C95.TurnAlgebra
public import C95.TurnSuffix

/-! Comparing the two endpoints of a half turn. Applies equally to
the last vertex and to a block ending at a marked row. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

private theorem equal_ends {f : ℤ → ℝ} {i j : ℤ} (hij : i ≤ j)
    (h : ∀ m : ℤ, i ≤ m → m < j → f (m+1) = f m) :
    f j = f i := by
  suffices ∀ a : ℕ, i+(a:ℤ) ≤ j → f (i+(a:ℤ)) = f i by
    have e := this (j-i).toNat (by omega)
    rwa [show i + ((j-i).toNat : ℤ) = j by omega] at e
  intro a
  induction a with
  | zero => simp
  | succ n ih =>
    intro h'
    rw [Nat.cast_succ, ← add_assoc, h _ (by omega) (by omega)]
    exact ih (by omega)

/-- On a nonjump half turn the entrance order increases. The forward
count changes by the exit indicator minus one. A pair of transported
tests would double this change, which the endpoint geometry forbids. -/
theorem turn_half_contradiction (hmarks : @GoodMarks C) {i : ℤ}
    {k d P : ℝ} {ℓ L : ℤ → ℝ}
    (hb : Bounds k d P)
    (hr : ∀ m, Rep k P (ℓ m) (L m))
    (hf : ∀ m, OwnFar (B.Z m) (ℓ m) d P k)
    (hL : 38 ≤ L i - L (i+22))
    (hg : ∀ j ≤ B.blockRows.length,
      40 < |B.trackPath (lab (i+22)) j - B.trackPath (lab i) j|)
    (hn : ∀ m, i ≤ m → m < i+22 → B.sheet (m+1) = B.sheet m)
    (he : ∀ m, i ≤ m → m < i+22 →
      Turn.J (B.Z (m+1)) (ℓ (m+1)) (L (m+1)) k d - 2 * B.Kt (m+1) =
      Turn.J (B.Z m) (ℓ m) (L m) k d - 2 * B.Kt m) : False := by
  obtain ⟨hu,h⟩ := B.forward_compare (lab_mesh (i+22)) (lab_mesh i) (fun j hj => by linarith only [hg j hj])
  have hx := B.X_grows hmarks (B.sheet_constant (by omega) hn)
  change above (B.Z (i+22)) (B.Z i) - above (B.X (i+22)) (B.X i) =
    B.Kt (i+22) - B.Kt i at h
  have ho : above (B.X (i+22)) (B.X i) = 1 := ite_eq_left hx
  rw [ho] at h
  have ht := equal_ends (f := fun m => Turn.J (B.Z m) (ℓ m) (L m) k d - 2 * B.Kt m)
    (i := i) (j := i+22) (by omega) he
  refine Turn.half_lower hb (hr i) (hr (i+22)) (B.Z_in i) (B.Z_in (i+22))
    (hf i) (hf (i+22)) hL (hg _ le_rfl) (hu _ le_rfl) ?_
  show _ = 2 * (above (B.Z (i+22)) (B.Z i) - 1)
  linarith only [h, ht]

end C95.TwoRefContext.BlockContext
