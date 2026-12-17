module

public import C95.TurnMoving
public import C95.TurnTests

/-! The exceptional edge at the terminal exit and exclusion of the
remaining block. No choice of a distinguished test across this edge
is required beyond the single shared backward path ending at zero. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

theorem last_cut (hf : B.exitMark = .final) (hm : @GoodMarks C)
    (i : ℤ) (hi : i%46 = 45) (hn : B.sheet (i+1) = B.sheet i) :
    B.lastValue (i+1) - B.lastValue i ≤ 1 := by
  obtain ⟨h₁,h₂,_⟩ := lab_cut hi
  have g {m : ℤ} (h : |lab m| = 46) : B.TurnGap (lab m) 0 := by
    apply B.last_test hf (lab_mesh m) (by norm_num [InStrip, Hval])
    rw [add_zero]
    linarith only [C.phi_lower (z:=lab m) (d:=46) h.ge (by linarith)]
  have hi₁ := g (m:=i) (by rw [h₁]; norm_num)
  have hi₂ := g (m:=i+1) (by rw [h₂]; norm_num)
  have hz := B.turn_nojump hm hn hi₁ hi₂ (C.edgeBudget_bounds _ _).1
  have a : B.endJ i = above (B.Z i) 0 + 1 := by
    rcases B.end_codes hf i with ⟨e,x⟩ | ⟨_,x,_⟩ | ⟨e,_,_,x⟩
    · have h : ¬ B.Z i > 0 := by linarith [abs_lt.mp x]
      rw [e, above, Cuts.ind, ite_eq_right h, zero_add]
    · linarith
    · have h : B.Z i > 0 := by linarith
      rw [e, above, Cuts.ind, ite_eq_left h]; norm_num
  have b : B.endJ (i+1) = above (B.Z (i+1)) 0 := by
    rcases B.end_codes hf (i+1) with ⟨e,x⟩ | ⟨e,_,_,x⟩ | ⟨_,x,_⟩
    · have h : B.Z (i+1) > 0 := by linarith [abs_lt.mp x]
      rw [e, above, Cuts.ind, ite_eq_left h]
    · have h : ¬ B.Z (i+1) > 0 := by linarith
      rw [e, above, Cuts.ind, ite_eq_right h]
    · linarith
  have ub : above (B.Z i) 0 ≤ 1 := by unfold above Cuts.ind; split <;> norm_num
  have lb : 0 ≤ above (B.Z (i+1)) 0 := by unfold above Cuts.ind; split <;> norm_num
  rw [lastValue, lastValue, period_cut hi, Int.cast_add, Int.cast_one]
  linarith only [a,b,hz,ub,lb]

private def lastTop (m : ℤ) := Qval - lab m
private def lastLift (m : ℤ) := Qval - loc m

private theorem last_rep (m : ℤ) : Rep 0 0 (lastTop m) (lastLift m) := by
  have a := abs_le.mp (lab_mesh m).1.2
  refine ⟨?_,?_,period m,?_⟩
  · unfold lastTop; linarith
  · unfold lastTop; linarith
  · unfold lastTop lastLift
    rw [add_zero]
    linarith only [lab_unroll m]

private theorem last_bottom (m : ℤ) : lastTop m - Hval = -Qval - lab m := by
  unfold lastTop
  norm_num [Qval,Hval]
  ring

private theorem last_far (hf : B.exitMark = .final) (m : ℤ) :
    OwnFar (B.Z m) (lastTop m) Hval 0 0 := by
  refine ⟨?_,by intros;linarith [hFormal_min Hval],by intros;linarith [hFormal_min Hval]⟩
  rw [Far, last_bottom m, lastTop]
  have hmax := hFormal_max Hval
  have e : B.exitVertex = C.n := by rw [exitVertex,hf];rfl
  have p := B.track_end_prefix (lab_mesh m)
  rw [Prefix,e,n,List.take_length] at p
  unfold Z
  rw [lt_abs,lt_abs]
  rcases C.endpoint_alternative p with h|h
  · exact ⟨.inr (by linarith [abs_lt.mp h, C.r_lt]),.inl (by linarith [abs_lt.mp h, C.r_lt])⟩
  rcases lt_abs.mp h with h|h
  · exact ⟨.inl (by linarith [C.f_lt]),.inl (by linarith [C.f_lt])⟩
  exact ⟨.inr (by linarith [C.f_lt]),.inr (by linarith [C.f_lt])⟩

private theorem last_J (m : ℤ) :
    Turn.J (B.Z m) (lastTop m) (lastLift m) 0 Hval = B.endJ m + (period m : ℝ) := by
  rw [Turn.J, cnt, last_bottom m]
  have e : (lastTop m - lastLift m) / (Hval + 0) = (period m : ℝ) := by
    apply (div_eq_iff (by norm_num [Hval] : Hval + 0 ≠ 0)).mpr
    unfold lastTop lastLift
    rw [add_zero]
    linarith only [lab_unroll m]
  rw [e]
  rfl

theorem exclude_final (hf : B.exitMark = .final) : False := by
  have hm : @GoodMarks C := all_good
  obtain ⟨i, hn⟩ := terminalHalf B.sheet B.lastValue B.sheet_period
    (B.sheet_step hm) (B.sheet_mono hm) B.last_period (B.last_edges hf hm) (B.last_cut hf hm)
  have hb : Bounds 0 Hval 0 := by norm_num [Bounds,hFormal,Hval]
  have hd : 40 ≤ lastLift i - lastLift (i+23) := by
    unfold lastLift
    rw [loc_anti]
    linarith
  refine B.turn_half_contradiction hm hb last_rep (B.last_far hf) hd
    (fun j hj => by rw [abs_sub_comm]; exact B.end_anti_gap hf i j hj)
    (fun m a b => (hn m a b).1) ?_
  intro m a b
  obtain ⟨h, hc⟩ := hn m a b
  obtain ⟨_, _, he, _⟩ := B.last_edges hf hm m m le_rfl (by omega) rfl hc hc
  rw [h, sub_self, mul_zero, sub_eq_zero] at he
  rw [B.last_J, B.last_J]
  exact he

end C95.TwoRefContext.BlockContext
