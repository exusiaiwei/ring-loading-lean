module

public import C95.TurnRecover

/-! An actual exit also bounds the two exceptional jumps.
A short row has tight small-label antipodes. At a long exit,
one full increment is bounded by the exceptional decrease. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext
open Turn
variable {C : TwoRefContext} {R : C.RowMark}

private theorem short_limits (R : C.RowMark) (h : tau R.row ≤ -3) :
    |R.F 2-R.G 2| ≤ k R.row/2+4 ∧ |R.F 44-R.G 44| ≤ k R.row/2+4 := by
  let p := R.F 2-R.G 2
  let q := R.G (Qval-2)-R.F (Qval-2)
  have hp : |p| ≤ k R.row/2+8 := R.paired (.full .left)
  have hq : |q| ≤ k R.row/2+8 := by
    unfold q;rw [abs_sub_comm];exact R.paired (.full .right)
  have mp : ModW (W R.row) p (R.x 2 - R.x (2-Qval) + W R.row/2) := by
    unfold p
    convert (R.F_mod 2).sub (R.G_mod 2) using 1
    unfold RowMark.shifted
    ring
  have mq : ModW (W R.row) q (R.x (Qval-2-Qval) - R.x (Qval-2) + W R.row/2) := by
    exact ((R.G_mod (Qval-2)).sub (R.F_mod (Qval-2))).trans
      ⟨-1,by rw [Int.cast_neg,Int.cast_one]; unfold RowMark.shifted; ring⟩
  have rs : rho (2 - (2-Qval)) = Qval := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  have rt : rho (Qval-2-Qval - (Qval-2)) = Qval := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  refine ⟨(R.small_signed Half.left.mesh Half.left.other (by norm_num) (by norm_num [Qval])
    rs hp mp).1 h,?_⟩
  rw [abs_sub_comm,show (44:ℝ)=Qval-2 by norm_num [Qval]]
  exact (R.small_signed Half.right.other Half.right.mesh (by norm_num [Qval])
    (by norm_num [Qval]) rt hq mq).1 h

private theorem substantial {w u z : ℝ} (hw : 108 < w) (lo : w+36 < u)
    (hi : u < 150) (m : ModW w (-u) z) (h : z ≤ 8) : z ≤ -36 := by
  by_contra! h'
  have e : ModW w (w-u) z := ModW.trans ⟨1,by rw [Int.cast_one]; ring⟩ m
  have eq := e.eq_of_lt (by rw [abs_lt];constructor <;>linarith)
  linarith

namespace BlockContext
variable (B : C.BlockContext)
private theorem long_limit (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hs : R.markSign = -1) (high : 16 < tau R.row) :
    R.F 44-R.F 2 ≤ -36 ∨ R.G 44-R.G 2 ≤ -36 := by
  have hd : Hval+16 < R.row.size := by unfold tau at high;linarith
  have wd : W R.row = R.row.size := by unfold W k;rw [abs_of_pos (by linarith : 0 < tau R.row)];unfold tau;ring
  obtain ⟨pos,hl,_⟩ := B.exit_decrease hexit hd
  obtain ⟨z,y,hy,ho,hg,hsize⟩ := B.extra_strip hexit hd pos hl
  have low : W R.row+36 < R.excGap pos := by
    by_contra! bad
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hg hsize
  have u := R.retrospective_upper hd pos hl (B:=4) (by norm_num) (by linarith [C.A_bounds (large pos),C.f_lt])
  rw [← R.abs_excGap] at u
  have h : R.excGap pos < 150 := by linarith [le_abs_self (R.excGap pos)]
  have l := R.outer_margin pos
  obtain ⟨f,g,_⟩ := R.modular_data wd
  cases pos
  · right
    refine substantial (by linarith) low h ?_ ?_
    · norm_num [RowMark.excGap,face,large,small,Qval,neg_sub] ; exact g
    norm_num [RowMark.inc,RowMark.lift,hs,Qval] at l; linarith
  left
  refine substantial (by linarith) low h ?_ ?_
  · norm_num [RowMark.excGap,face,large,small,Qval] ; convert f using 2; ring
  norm_num [RowMark.inc,RowMark.lift,hs,Qval] at l; linarith

private theorem exit_jumps (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) :
    |R.V 2-R.V (-2)| ≤ 36 ∧ |R.V (-44)+R.markSign*W R.row-R.V 44| ≤ 36 := by
  by_cases sm : k R.row ≤ 16
  · exact ⟨R.jump_zero.trans ((min_le_left _ _).trans (by linarith)),
      R.jump_wrap.trans ((min_le_left _ _).trans (by linarith))⟩
  have hs : R.markSign = -1 := by
    have e := B.exit_neg
    rw [hexit] at e
    exact e
  have line := R.jump_upper hs
  have v := R.V_neg Half.right
  have v' := R.V_neg Half.left
  have f := R.V_pos Half.right
  have f' := R.V_pos Half.left
  rw [hs] at v v' line ⊢
  norm_num [Qval] at v v' f line
  have w : W R.row = Hval + k R.row := rfl
  by_cases short : tau R.row ≤ -3
  · obtain ⟨b,hb⟩ := R.strong_full
    obtain ⟨x,y⟩ := short_limits R short
    rw [abs_le] at x y
    cases b <;>norm_num [RowMark.inc,RowMark.lift,hs,Qval] at hb <;>
      rw [abs_le,abs_le] <;>norm_num <;>refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>linarith
  have high : 16 < tau R.row := by
    unfold k at sm;rcases lt_abs.mp (lt_of_not_ge sm) with h|h <;>linarith
  have top : k R.row ≤ 18 := by
    rw [k, abs_of_pos (by linarith : 0 < tau R.row)]
    exact B.exit_eighteen hexit
  have a := R.paired (.full .left)
  have b := R.paired (.full .right)
  norm_num [Qval,liftErr,loss,abs_le] at a b
  rcases B.long_limit hexit hs high with h|h <;>rw [abs_le,abs_le] <;>norm_num <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>linarith

theorem exit_steps (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : |R.phase (i+1)-R.phase i| ≤ 36 := by
  by_cases hc : i % 44 = 43
  · obtain ⟨ha,hb,_,_⟩ := lab_cut hc
    rw [RowMark.phase,RowMark.phase,RowMark.VPeriod,RowMark.VPeriod,ha,hb,period_cut hc,Int.cast_add,Int.cast_one]
    convert (B.exit_jumps hexit hd).2 using 2
    ring
  rcases lab_space hc with h|⟨a,b⟩
  · exact (R.phase_inner i (by rw [abs_le];constructor <;>linarith)).trans (by linarith)
  rw [RowMark.phase,RowMark.phase,RowMark.VPeriod,RowMark.VPeriod,period_next hc,add_sub_add_right_eq_sub,a,b]
  exact (B.exit_jumps hexit hd).1
end BlockContext
end C95.TwoRefContext
