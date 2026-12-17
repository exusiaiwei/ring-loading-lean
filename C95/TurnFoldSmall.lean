module

public import C95.TurnFoldWalk

/-! Small labels and the two endpoints across the cut. -/
@[expose] public section
noncomputable section
namespace C95.TwoRefContext

variable (C : TwoRefContext) {i : ℕ} {p s t z y B : ℝ}

theorem fold_cost_prepend (hi : i < C.n) (hz : InStrip z) (b : Bool)
    (h : C.FoldCost (i+1) t (z + C.body[i].step b) B) : C.FoldCost i t z B := by
  obtain ⟨y, K, hr, hc⟩ := h
  exact ⟨y, K, C.fold_prepend hi hz b hr, hc⟩

theorem fold_antipodes (hs : Label s) (ht : Label t) (he : |s-t| = Qval) :
    |s| + |t| = Qval ∧ 0 ≤ s*(s-t) := by
  rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at he
  rcases hs.cases with a | a <;> rcases ht.cases with b | b
  · rcases he with h | h <;> linarith
  · rw [abs_of_pos (by linarith : 0 < s), abs_of_neg (by linarith : t < 0)]
    exact ⟨by rcases he with h | h <;> linarith, mul_nonneg (by linarith) (by linarith)⟩
  · rw [abs_of_neg (by linarith : s < 0), abs_of_pos (by linarith : 0 < t)]
    exact ⟨by rcases he with h | h <;> linarith,
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
  · rcases he with h | h <;> linarith

private theorem fold_cut_end {D : ℝ} (hd : 4 ≤ D) (hd' : D ≤ 22)
    (ht : Label t) (ht' : |t| = 44)
    (hy : InStrip y) (he : |y| < D ∨ Hval-D < |y|)
    (hg : C.gap C.n t y ≤ Nval-(D+C.A t)) : Qval-(D+4) ≤ C.Phi (t+y) := by
  have fp := C.f_pos
  have ha : C.A t < 4 := by linarith [C.A_bounds t, C.f_lt]
  rw [gap, abs_le] at hg
  rw [C.phi_eq_min, le_min_iff]
  have ay := hy.bounds
  rcases ht.cases with a | a
  · have b : 0 < t := by linarith
    simp only [own, A, ite_eq_left b, abs_of_pos b] at ha hg ht'
    rcases he with h | h
    · rw [abs_lt] at h
      rw [abs_of_pos (by linarith : 0 < t+y)]
      constructor <;> linarith [C.f_lt,C.r_lt]
    · have h' : y < -Hval+D := by rcases lt_abs.mp h with h|h <;> linarith
      rw [abs_of_neg (by linarith : t+y < 0)]
      constructor <;> linarith [C.f_lt,C.r_lt]
  · have b : t < 0 := by linarith
    simp only [own, A, ite_eq_right b.not_gt, abs_of_neg b] at ha hg ht'
    rcases he with h | h
    · rw [abs_lt] at h
      rw [abs_of_neg (by linarith : t+y < 0)]
      constructor <;> linarith [C.f_lt,C.r_lt]
    · have h' : Hval-D < y := by rcases lt_abs.mp h with h|h <;> linarith
      rw [abs_of_pos (by linarith : 0 < t+y)]
      constructor <;> linarith [C.f_lt,C.r_lt]

/-- A corridor for every unbroken suffix suffices, even when the
opposite reference is followed separately for the two labels. -/
theorem fold_cut_cost {D P : ℝ} (p₁ : D+4 ≤ P) (p₂ : D+2*C.A t+C.r-2 ≤ P) (hi : i ≤ C.n) (hd : 4 ≤ D) (hd' : D ≤ 22)
    (ht : Label t) (ht' : |t| = 44) (hz : InStrip z)
    (he : ∀ y, C.Suffix i z y → |y| < D ∨ Hval-D < |y|)
    (hg : C.gap i t z ≤ Nval-(D+C.A t)) : C.FoldCost i t z P := by
  rcases C.fold_walk hi t hz (K:=D+C.A t) (by linarith [C.A_bounds t,C.f_lt]) with
    hm | ⟨y, hy, h⟩ | ⟨h,_⟩
  · refine ⟨_, _, hm, ?_⟩
    rw [C.phi_eq_min, C.own_end ht, le_min_iff]
    constructor <;> linarith [C.A_bounds t, C.f_lt, C.f_add_r]
  · apply C.fold_cost_plain hy
    linarith [C.fold_cut_end hd hd' ht ht' hy.2 (he _ hy) h]
  · exact False.elim (h.not_ge hg)

/-- A single bridge gives a corridor with two units of label error
and two units of endpoint error. -/
theorem fold_corridor {D : ℝ} (hs : |s| ≤ 2) (hp : C.Bridged i s p)
    (herr : |p-z| ≤ D-4) (hy : C.Suffix i z y) :
    |y| < D ∨ Hval-D < |y| := by
  have he := (C.splice hp hy).trans_le herr
  rw [C.phi_eq_min, min_lt_iff] at he
  rcases he with hc|hc
  · left
    have hl := abs_sub (s+y) s
    rw [add_sub_cancel_left] at hl
    linarith [C.r_lt]
  · right
    linarith [abs_add_le s y, C.f_lt]

/-- When both small labels can reach the same trial within twenty-two,
their opposite offsets cancel the two endpoint errors. -/
theorem fold_cut_both (hp : C.Phi (2+y) < 22)
    (hm : C.Phi (-2+y) < 22) : |y| < 22 ∨ Hval-22 < |y| := by
  rw [C.phi_eq_min, min_lt_iff] at hp hm
  have h : |y| ≤ 26 ∨ 26 < |y| := le_or_gt _ _
  rcases h with h|h
  · left
    rw [abs_le] at h
    have h₁ : |2+y| ≤ 31 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₂ : |-2+y| ≤ 31 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_lt]
    rcases hp with hp|hp <;> rcases hm with hm|hm <;> constructor <;>
      linarith [C.f_lt, C.r_lt, le_abs_self (2+y), neg_le_abs (-2+y)]
  right
  rcases lt_abs.mp h with h|h
  · rw [abs_of_pos (show 0 < y by linarith)]
    rw [abs_of_pos (show 0 < -2+y by linarith)] at hm
    rcases hm with hm|hm <;> linarith [C.f_lt, C.r_lt]
  · rw [abs_of_neg (show y < 0 by linarith)]
    rw [abs_of_neg (show 2+y < 0 by linarith)] at hp
    rcases hp with hp|hp <;> linarith [C.f_lt, C.r_lt]

theorem fold_zero_both (hy : InStrip y) (hp : C.Phi (44+y) < (15))
    (hm : C.Phi (-44+y) < (15)) (ht : |t| ≤ 2) : Qval-17 ≤ C.Phi (t+y) := by
  rw [C.phi_eq_min, min_lt_iff] at hp hm
  rw [C.phi_eq_min, le_min_iff]
  have hb := hy.bounds
  have he : 20 ≤ C.trialBudget := C.budget_ge
  rw [abs_le] at ht
  rcases le_total 0 y with h|h
  · rw [abs_of_pos (show 0 < 44+y by linarith [C.f_lt])] at hp
    have hl : Qval-(13)-C.f < y := by rcases hp with g|g <;> linarith [C.f_lt, C.r_lt]
    have hu : y < Qval+(13)+C.r := by
      rcases hm with g|g
      · linarith [le_abs_self (-44+y), C.r_lt]
      · rcases lt_abs.mp (show Hval-C.f-((15)) < |-44+y| by linarith) with g|g <;>
          linarith [C.f_lt]
    rw [abs_of_pos (show 0 < t+y by linarith [C.f_lt])]
    constructor <;> linarith [C.f_lt,C.r_lt,C.f_add_r]
  · rw [abs_of_neg (show -44+y < 0 by linarith [C.f_lt])] at hm
    have hl : y < -Qval+(13)+C.f := by rcases hm with g|g <;> linarith [C.f_lt, C.r_lt]
    have hu : -Qval-(13)-C.r < y := by
      rcases hp with g|g
      · linarith [neg_le_abs (44+y), C.r_lt]
      · rcases lt_abs.mp (show Hval-C.f-((15)) < |44+y| by linarith) with g|g <;>
          linarith [C.f_lt]
    rw [abs_of_neg (show t+y < 0 by linarith [C.f_lt])]
    constructor <;> linarith [C.f_lt,C.r_lt,C.f_add_r]

end C95.TwoRefContext
