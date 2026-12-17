/-
The forward/backward test predicate used in the half-circle argument.
-/
module

public import C95.TurnWalk

@[expose] public section
noncomputable section

namespace C95.TwoRefContext

def edgeBudget (C : TwoRefContext) (t u : ℝ) := if |t-u| ≤ 2 then C.trialBudget else 19

theorem edgeBudget_bounds (C : TwoRefContext) (t u : ℝ) :
    19 ≤ C.edgeBudget t u ∧ C.edgeBudget t u ≤ C.trialBudget := by
  unfold edgeBudget
  split <;>constructor <;>linarith [C.budget_ge]

theorem edgeBudget_comm (C : TwoRefContext) (t u : ℝ) : C.edgeBudget t u = C.edgeBudget u t := by
  unfold edgeBudget;rw [abs_sub_comm]

namespace BlockContext

variable {C : TwoRefContext}

/-- A test at a fixed exit height, including both vertices of an empty block. -/
def TurnGap (B : C.BlockContext) (t y : ℝ) (P : ℝ := 19) : Prop :=
  InStrip y ∧ ∀ j ≤ B.blockRows.length,
    Qval-P < |B.trackPath t j - B.runBlockBackward y j|

end BlockContext
end C95.TwoRefContext
