module

public import C95.TurnEntrance
public import C95.TurnGap

/-! Comparisons at a block vertex, with no extra condition on the suffix
except membership in the strip and the stated endpoint. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

theorem track_end_prefix {t : ℝ} (ht : Mesh t) :
    C.Prefix B.exitVertex t (B.trackPath t).z := by
  have a := ((B.trackPath t).path (B.track_spec ht).1).take B.blockRows.length le_rfl
  rw [List.take_length] at a
  have b := (B.track_prefix ht).append a
  have e : C.body.take B.entVertex ++ B.blockRows = C.body.take B.exitVertex := by
    have m := List.take_append_drop B.entVertex (C.body.take B.exitVertex)
    rw [List.take_take, min_eq_left (show B.entVertex ≤ B.exitVertex from B.ordered)] at m
    exact m
  rw [e] at b
  exact b

theorem suffix_gap {t s Y : ℝ} (ht : Mesh t) (hs : Mesh s)
    (hy : C.Suffix B.exitVertex (B.trackPath s).z Y)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    C.Phi (t+Y) < |B.trackPath t j - B.trackPath s j| := by
  have p := (B.track_prefix ht).append (((B.trackPath t).path (B.track_spec ht).1).take j hj)
  have q := (((B.trackPath s).path (B.track_spec hs).1).drop j hj).append hy
  have e : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      (B.blockRows.drop j ++ C.body.drop B.exitVertex) := by
    rw [← List.append_assoc, List.append_assoc (C.body.take _) (B.blockRows.take _),
      List.take_append_drop]
    exact B.split_body
  exact C.splice_one e p.bridge q

theorem turn_far {t y : ℝ} (g : B.TurnGap t y) :
    C.testGap < |(B.trackPath t).z - y| := by
  have e := g.2 B.blockRows.length le_rfl
  change Qval-19 < |(B.trackPath t).z - (B.runBlockBackward y).z| at e
  rw [B.backward_end] at e
  linarith [C.gap_le]

theorem turn_order {i j : ℤ} {y P : ℝ} (gi : B.TurnGap (lab i) y P) (gj : B.TurnGap (lab j) y P) (hp : P ≤ C.trialBudget) :
    above (B.Z j) y - above (B.Z i) y = B.Kt j - B.Kt i +
      (above (B.X j) (B.runBlockBackward y 0) - above (B.X i) (B.runBlockBackward y 0)) := by
  have lo : C.testGap ≤ Qval-P := by unfold trialBudget at hp;unfold testGap;linarith
  have a := B.count_greedy (B.track_spec (lab_mesh i)) (B.backward_spec gi.1) (fun j hj => lo.trans_lt (gi.2 j hj))
  have b := B.count_greedy (B.track_spec (lab_mesh j)) (B.backward_spec gj.1) (fun j hj => lo.trans_lt (gj.2 j hj))
  rw [B.track_start, B.backward_end] at a b
  unfold Z X Kt
  linarith only [a, b]

theorem turn_nojump {i : ℤ} (hmarks : @GoodMarks C) (hn : B.sheet (i+1) = B.sheet i)
    {y P : ℝ} (g : B.TurnGap (lab i) y P) (g' : B.TurnGap (lab (i+1)) y P) (hp : P ≤ C.edgeBudget (lab i) (lab (i+1))) :
    above (B.Z (i+1)) y - above (B.Z i) y = B.Kt (i+1) - B.Kt i := by
  have a := g.2 0 (Nat.zero_le _)
  have b := g'.2 0 (Nat.zero_le _)
  rw [B.track_start] at a b
  change Qval-P < |B.X i - _| at a
  change Qval-P < |B.X (i+1) - _| at b
  have l := hp.trans (C.edgeBudget_bounds _ _).2
  rw [B.turn_order g g' l]
  have dist : |B.X (i+1)-B.X i| ≤ 2*(Qval-P) := by
    unfold edgeBudget at hp
    split at hp
    · rename_i short
      linarith [B.X_smooth hn short,C.budget_le]
    linarith [B.X_step hmarks hn]
  have d := abs_le.mp dist
  suffices c : above (B.X (i+1)) (B.runBlockBackward y 0) =
      above (B.X i) (B.runBlockBackward y 0) by rw [c, sub_self, add_zero]
  unfold above Cuts.ind
  rcases lt_abs.mp a with h | h <;> rcases lt_abs.mp b with h' | h' <;>
    split <;> split <;> first | rfl | linarith

theorem count_jump {i : ℤ} (hmarks : @GoodMarks C) (hn : B.sheet (i+1) ≠ B.sheet i)
    (hi : ∀ j ≤ B.blockRows.length,
      hStar < |B.trackPath (lab i) j - B.trackPath (lab (i+23)) j|)
    (hi' : ∀ j ≤ B.blockRows.length,
      hStar < |B.trackPath (lab (i+1)) j - B.trackPath (lab (i+23)) j|) :
    B.Kt (i+1) - B.Kt i + ((B.sheet i : ℝ) - (B.sheet (i+1) : ℝ)) =
      above (B.Z (i+1)) (B.Z (i+23)) - above (B.Z i) (B.Z (i+23)) := by
  have a := (B.forward_compare (lab_mesh i) (lab_mesh (i+23)) hi).2
  have b := (B.forward_compare (lab_mesh (i+1)) (lab_mesh (i+23)) hi').2
  have far := hi' 0 (Nat.zero_le _)
  rw [B.track_start,B.track_start] at far
  rw [← B.jump_partner hmarks hn (by unfold X;linarith)]
  unfold CountIdentity at a b
  unfold Kt X Z
  linarith only [a, b]

end C95.TwoRefContext.BlockContext
