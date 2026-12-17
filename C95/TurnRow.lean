module

public import C95.TurnMoving
public import C95.TurnExitSteps
public import C95.TurnInputs
public import C95.TurnTranslate

/-! The winding obstruction at a row exit. At a cyclic boundary it
is enough to have a common pair of tests from either endpoint. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext) {R : C.RowMark}

private theorem as_pair {i : ℤ} {s : ℝ}
    (h : ∀ b, B.FoldPair R.row.size (lab i) (lab (i+1)) (R.x s - R.row.step b)) :
    B.MovingPair R.row.size i (R.x s + R.row.u) ∧
    B.MovingPair R.row.size i (R.x s + R.row.u - R.row.size) := by
  constructor
  · have a := h false
    rw [Row.step_down, sub_neg_eq_add] at a
    exact a
  · rw [Row.size, show R.x s + R.row.u - (R.row.u + R.row.v) = R.x s - R.row.v by ring]
    exact h true

private theorem gap_geom {W L M X Y P : ℝ} (l : 92 ≤ W) (u : W ≤ 112)
    (rx : Rep (W-92) P X L) (ry : Rep (W-92) P Y M)
    (lo : 26 < |M-L|) (hi : |M-L| ≤ 36) (bad : X-L ≠ Y-M) :
    56 ≤ |X-Y| ∧ |X-Y| ≤ 86 := by
  obtain ⟨px,qx,m,hx⟩ := rx
  obtain ⟨py,qy,n,hy⟩ := ry
  rw [show Hval+(W-92)=W by ring] at hx hy
  have e : X-Y+(M-L) = ((m-n:ℤ):ℝ)*W := by rw [Int.cast_sub,sub_mul];linarith
  rw [abs_le] at hi
  have b : -2 < ((m-n:ℤ):ℝ) ∧ ((m-n:ℤ):ℝ) < 2 := by
    constructor
    · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ W);linarith
    · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ W);linarith
  have b' : -2 < m-n ∧ m-n < 2 := by exact_mod_cast b
  rw [abs_le]
  rcases (show m-n=1 ∨ m-n= -1 ∨ m-n=0 by omega) with a|a|a <;>
    rw [a] at e <;>norm_num at e
  · rcases lt_abs.mp lo with g|g
    · exact ⟨le_abs.mpr (.inl (by linarith)),by constructor <;>linarith⟩
    exfalso;linarith
  · rcases lt_abs.mp lo with g|g
    · exfalso;linarith
    exact ⟨le_abs.mpr (.inr (by linarith)),by constructor <;>linarith⟩
  exact (bad (by linarith)).elim

private theorem close_labels (i : ℤ) :
    |lab (i+1+22)-lab (i+22)| ≤ 4 ∨ |lab (i+1+22)-lab (i+22)| = 88 := by
  rw [show i+1+22=i+22+1 by omega]
  by_cases cut : (i+22)%44=43
  · rw [(lab_cut cut).1,(lab_cut cut).2.1];norm_num
  left
  rcases lab_space cut with e|⟨a,b⟩
  · rw [abs_le];constructor <;>linarith
  rw [a,b];norm_num

private theorem near_anti {s t u : ℝ} (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (eq : |s-t|=Qval) (near : |t-u| ≤ 4) :
    42 ≤ rho (s-u) ∧ 0 ≤ s*(s-u) := by
  have lo : 42 ≤ |s-u| := by linarith [abs_sub_le s u t,abs_sub_comm t u]
  have hi : |s-u| ≤ 50 := by linarith [abs_sub_le s t u]
  rw [rho_eq_min (hs.1.dist hu.1),le_min_iff]
  refine ⟨⟨lo, by linarith⟩,?_⟩
  have bd := abs_le.mp ht.1.2
  rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at eq
  rw [abs_le] at near
  rcases hs.1.cases with h|h
  · apply mul_nonneg (by linarith);rcases eq with g|g <;>linarith
  apply mul_nonneg_of_nonpos_of_nonpos (by linarith);rcases eq with g|g <;>linarith

private theorem guard_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ)
    (cost : 56 ≤ |R.x (lab (i+22))-R.x (lab (i+1+22))| ∧
        |R.x (lab (i+22))-R.x (lab (i+1+22))| ≤ 86 →
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+22))) 10 ∧
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+1+22))) 10) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) := by
  unfold Guard
  by_cases same : R.firstTest i-R.liftedTest i=R.firstTest (i+1)-R.liftedTest (i+1)
  · exact .inl same
  right
  have g : |R.liftedTest (i+1)-R.liftedTest i| ≤ 36 := by
    rw [RowMark.liftedTest,RowMark.liftedTest,add_sub_add_right_eq_sub,
      show i+1+22=i+22+1 by omega]
    exact B.exit_steps hexit hd _
  by_cases low : |R.liftedTest (i+1)-R.liftedTest i| ≤ hFormal R.row.size
  · exact .inl ⟨(abs_le.mp low).2,.inl (abs_le.mp low).1⟩
  have price := gap_geom (W:=Hval+k R.row) (P:=R.leftLimit)
    (by linarith [show 0 ≤ k R.row from abs_nonneg _]) (by linarith)
    (by rw [show Hval+k R.row-92=k R.row by ring];exact R.test_rep i)
    (by rw [show Hval+k R.row-92=k R.row by ring];exact R.test_rep (i+1))
    (by linarith [hFormal_min R.row.size]) g same
  rw [RowMark.firstTest,RowMark.firstTest,add_sub_add_right_eq_sub] at price
  obtain ⟨c,d⟩ := cost price
  have h (m : ℤ) (p : C.FoldCost (R.idx+1) (lab j) (R.x (lab (m+22))) 10) :
      36 < |B.Z j-R.firstTest m| ∧ 36 < |B.Z j-(R.firstTest m-R.row.size)| := by
    have e := B.formal_bound hexit (lab_mesh j) false p
    have f := B.formal_bound hexit (lab_mesh j) true p
    rw [Row.step_down,sub_neg_eq_add] at e
    rw [Row.step_up] at f
    rw [Z,RowMark.firstTest,Row.size,show R.x (lab (m+22))+R.row.u-(R.row.u+R.row.v) =
      R.x (lab (m+22))-R.row.v by ring]
    constructor <;>linarith [e,f]
  obtain ⟨l,l'⟩ := h i c
  obtain ⟨u,u'⟩ := h (i+1) d
  have hh := hFormal_min R.row.size
  rw [abs_le] at g
  have bg := (B.Z_in j).bounds
  rcases le_total (R.liftedTest (i+1)) (R.liftedTest i) with h|h
  · left;refine ⟨by linarith,.inr ⟨?_,?_⟩⟩
    · intro e;rcases lt_abs.mp l' with p|p <;>linarith
    intro e;rcases lt_abs.mp u with p|p <;>linarith
  right;refine ⟨by linarith,.inr ⟨?_,?_⟩⟩
  · intro e;rcases lt_abs.mp u' with p|p <;>linarith
  intro e;rcases lt_abs.mp l with p|p <;>linarith

private theorem common_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : B.BothTests R i := by
  have nearL := close_labels i
  have nearR := nearL
  rw [abs_sub_comm] at nearR
  by_cases h : i % 44 = 43
  · obtain ⟨a,b,e,f⟩ := lab_cut h
    obtain ⟨s, hs, cp, cn, g⟩ := B.turn_gap_cut hexit hd
    refine ⟨R.x s + R.row.u, ?_, B.as_pair (R:=R) (s:=s) ?_⟩
    · rcases hs with h₁ | h₂
      · left
        refine ⟨by rw [RowMark.firstTest,e,h₁],B.guard_pair hexit hd i (i+1) ?_⟩
        intro diff
        constructor
        · rw [b,e,←h₁]
          exact C.fold_cost_weaken cn (by linarith [C.f_lt])
        rw [abs_sub_comm] at diff
        apply R.neighbor_price (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
        · rw [rho_eq_abs (lab_anti (i+1)).le,lab_anti];norm_num [Qval]
        rw [f,b];norm_num
      right
      refine ⟨by rw [RowMark.firstTest,f,h₂],B.guard_pair hexit hd i i ?_⟩
      intro diff
      constructor
      · apply R.neighbor_price (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
        · rw [rho_eq_abs (lab_anti i).le,lab_anti];norm_num [Qval]
        rw [e,a];norm_num
      rw [a,f,←h₂]
      exact C.fold_cost_weaken cp (by linarith [C.f_lt])
    · rwa [a,b]
  obtain ⟨s,hs,g⟩ := B.turn_gap_ordinary (B.divide_all hexit hd) hexit hd (lab_mesh i) (lab_mesh (i+1))
    (lab_mesh (i+22)) (lab_mesh (i+1+22)) (lab_anti i) (lab_anti (i+1)) (lab_extreme _) (lab_extreme _) (lab_space h)
  have gs (j : ℤ) (eq : j=i ∨ j=i+1) :
      Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i+1)) := by
    apply B.guard_pair hexit hd
    intro diff
    have z := lab_next h
    have l := near_anti (lab_mesh _) (lab_mesh _) (lab_mesh j) (lab_anti i)
      (by rw [abs_le];rcases eq with m|m <;>rw [m] <;>constructor <;>linarith)
    have r := near_anti (lab_mesh _) (lab_mesh _) (lab_mesh j) (lab_anti (i+1))
      (by rw [abs_le];rcases eq with m|m <;>rw [m] <;>constructor <;>linarith)
    refine ⟨R.neighbor_price (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _) l.1 l.2,?_⟩
    rw [abs_sub_comm] at diff
    exact R.neighbor_price (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _) r.1 r.2
  refine ⟨R.x s + R.row.u, ?_, B.as_pair (R:=R) (s:=s) g⟩
  rcases hs with h₁ | h₂
  · exact .inl ⟨by rw [RowMark.firstTest,h₁],gs _ (.inr rfl)⟩
  · exact .inr ⟨by rw [RowMark.firstTest,h₂],gs _ (.inl rfl)⟩

private theorem near_center {s t : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (hs : Mesh s) (ht : Mesh t)
    (ha : |s-t|=Qval) (hsign : 0 ≤ s*(s-t))
    (near : tau R.row ≤ 10 ∨ |R.x s| ≤ Qval+4) (b : Bool) :
    34 < |(B.trackPath t).z-(R.x s-R.row.step b)| := by
  rcases near with h|h
  · have fee := R.fold_true_price (P:=12) (by norm_num) hd hs ht
      ⟨10+C.r,by linarith [C.r_pos],by linarith,
        by constructor <;>linarith [C.f_add_r]⟩ hsign
    linarith [B.formal_bound hexit ht b fee]
  have recov : R.TurnRecovers s := by
    by_contra hn
    rcases hs.1.cases with m|m
    · linarith [(R.failed_pos hs (by linarith) hn).2.1,abs_le.mp h]
    linarith [(R.failed_neg hs (by linarith) hn).2.1,abs_le.mp h]
  obtain ⟨y,hy,co⟩ := recov
  have bu := C.main_budget hs.1
  have ac := C.accurate_end hs.1 (by simpa using (R.prefix_x hs).append hy) co bu.1 bu.2
  have fee : C.FoldCost (R.idx+1) t (R.x s) 12 := by
    apply C.fold_cost_plain hy
    have w : rho (s-t)=Qval := by rw [rho_eq_abs ha.le,ha]
    rcases ac with e|e
    · linarith [C.central_test (hs.1.dist ht.1) e]
    linarith [C.outer_test hs.1 (hs.1.dist ht.1) hsign e]
  linarith [B.formal_bound hexit ht b fee]

private theorem top_margin (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ)
    (z : B.Z i+hFormal R.row.size < R.firstTest i-R.row.size)
    (e : R.firstTest i ≤ R.leftLimit+(Hval+k R.row)-38) : B.Z i < -52 := by
  have upper := B.exit_eighteen hexit
  have g := hFormal_min R.row.size
  have u := R.row.hu
  have v := R.row.hv
  have first : R.leftLimit + (Hval+k R.row) - R.row.size ≤ 20 := by
    have c := (R.test_bounds hd).2.2.2.1
    linarith
  have y : R.firstTest i-R.row.size = R.x (lab (i+22))-R.row.v := by
    rw [RowMark.firstTest,Row.size];ring
  by_contra! bad
  rw [y] at z
  have small : tau R.row ≤ 10 ∨ |R.x (lab (i+22))| ≤ Qval+4 := by
    by_cases c : tau R.row ≤ 10
    · exact .inl c
    have h : 0 ≤ tau R.row := by linarith
    have w : Hval+k R.row=R.row.size := by rw [k,abs_of_nonneg h];unfold tau;ring
    have p : 12 < R.leftLimit := by linarith
    rw [RowMark.leftLimit,projLo,ite_eq_left h,sub_add_cancel] at p
    have a := lt_of_lt_of_le p (min_le_right (Hval-R.row.v) (max 0 (R.row.u-Hval)))
    rw [lt_max_iff] at a
    right
    rw [abs_le]
    unfold tau Row.size at upper
    rcases a with a|a <;>constructor <;>linarith
  have f := B.near_center hexit hd (lab_mesh (i+22)) (lab_mesh i) (lab_anti i)
    (fold_antipodes (lab_mesh (i+22)).1 (lab_mesh i).1 (lab_anti i)).2 small true
  rw [Row.step_up] at f
  change 34 < |B.Z i - _| at f
  rcases lt_abs.mp f with m|m <;>linarith

private theorem bottom_margin (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ)
    (z : R.firstTest i+hFormal R.row.size < B.Z i)
    (e : R.leftLimit+38 ≤ R.firstTest i) : 52 < B.Z i := by
  have upper := B.exit_eighteen hexit
  have g := hFormal_min R.row.size
  have u := R.row.hu
  have v := R.row.hv
  have p0l := (abs_le.mp (R.test_bounds hd).2.2.1).1
  unfold RowMark.firstTest at z e
  by_contra! bad
  have small : tau R.row ≤ 10 ∨ |R.x (lab (i+22))| ≤ Qval+4 := by
    by_cases c : tau R.row ≤ 10
    · exact .inl c
    have h : 0 ≤ tau R.row := by linarith
    have p : R.leftLimit < -12 := by linarith
    rw [RowMark.leftLimit,projLo,ite_eq_left h,sub_add_cancel] at p
    rcases min_lt_iff.mp p with a|a
    · right
      rw [abs_le]
      unfold tau Row.size at upper
      constructor <;>linarith
    linarith [le_max_left (0:ℝ) (R.row.u-Hval)]
  have f := B.near_center hexit hd (lab_mesh (i+22)) (lab_mesh i) (lab_anti i)
    (fold_antipodes (lab_mesh (i+22)).1 (lab_mesh i).1 (lab_anti i)).2 small false
  rw [Row.step_down,sub_neg_eq_add] at f
  change 34 < |B.Z i - _| at f
  rcases lt_abs.mp f with m|m <;>linarith



private theorem first_far (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : OwnFar (B.Z i) (R.firstTest i) R.row.size R.leftLimit (k R.row) := by
  have hdir : 0 ≤ lab (i+22) * (lab (i+22) - lab i) := by
    apply opposite_direction
    have a := abs_le.mp (lab_mesh i).1.2
    rcases lab_pair i with ⟨h,e⟩ | ⟨h,e⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h.le
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le
  have hr : Qval ≤ rho (lab (i+22) - lab i) := by
    rw [rho_eq_abs (lab_anti i).le, lab_anti]
  have h := B.turn_gap hexit hd (lab_mesh (i+22)) (lab_mesh i) hr hdir
  refine ⟨?_,B.top_margin hexit hd i,B.bottom_margin hexit hd i⟩
  rw [Far, RowMark.firstTest, Row.size,
    show R.x (lab (i+22)) + R.row.u - (R.row.u + R.row.v) =
      R.x (lab (i+22)) - R.row.v by ring]
  have a := h false
  rw [Row.step_down, sub_neg_eq_add] at a
  exact ⟨a, h true⟩

theorem exclude_row (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) : False :=
  B.exclude_row_given_tests hexit hd (B.first_far hexit hd) (B.common_pair hexit hd)

end C95.TwoRefContext.BlockContext
