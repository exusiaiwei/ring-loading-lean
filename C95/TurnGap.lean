/-
The forward/backward test predicate used in the half-circle argument.
-/
module

public import C95.TurnWalk

@[expose] public section
noncomputable section

namespace C95.TwoRefContext

def Middle (t u : ℝ) : Prop := 6 ≤ |t| ∧ |t| ≤ 42 ∧ 6 ≤ |u| ∧ |u| ≤ 42

open Classical in
def edgeBudget (C : TwoRefContext) (t u : ℝ) :=
  if |t-u| ≤ 2 then if Middle t u then C.trialBudget else 20 else 17

theorem edgeBudget_bounds (C : TwoRefContext) (t u : ℝ) :
    17 ≤ C.edgeBudget t u ∧ C.edgeBudget t u ≤ C.trialBudget := by
  unfold edgeBudget
  split_ifs <;>constructor <;>linarith [C.budget_ge]

theorem edgeBudget_comm (C : TwoRefContext) (t u : ℝ) : C.edgeBudget t u = C.edgeBudget u t := by
  have m : Middle t u ↔ Middle u t := by unfold Middle;tauto
  unfold edgeBudget;rw [abs_sub_comm];split_ifs <;>first | rfl | tauto

namespace BlockContext

variable {C : TwoRefContext}

/-- A test at a fixed exit height, including both vertices of an empty block. -/
def TurnGap (B : C.BlockContext) (t y : ℝ) (P : ℝ := 17) : Prop :=
  InStrip y ∧ ∀ j ≤ B.blockRows.length,
    Qval-P < |B.trackPath t j - B.runBlockBackward y j|

end BlockContext
end C95.TwoRefContext
