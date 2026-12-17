module

public import C95.TurnMoving
public import C95.TurnExitSteps
public import C95.TurnInputs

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

/-- Away from the seams and the short end intervals, the bound is k+10.
A signed comparison is needed only for the seams. -/
private theorem step_cases (R : C.RowMark) (hs : R.markSign = -1)
    (hd : k R.row+10 ≤ hFormal R.row.size) (i : ℤ) :
    |R.liftedTest (i+1)-R.liftedTest i| ≤ hFormal R.row.size ∨
    ((2 ≤ lab (i+23) ∧ lab (i+1+23) ≤ 8 ∧ lab (i+23) ≤ lab (i+1+23)) ∨
      (-8 ≤ lab (i+23) ∧ lab (i+1+23) ≤ -2 ∧ lab (i+23) ≤ lab (i+1+23))) ∨
    (R.liftedTest (i+1)-R.liftedTest i ≤ hFormal R.row.size ∧
    ((lab (i+23) = 46 ∧ lab (i+1+23) = -46) ∨
     (lab (i+23) = -2 ∧ lab (i+1+23) = 2))) := by
  simp only [RowMark.liftedTest, add_sub_add_right_eq_sub, show i+1+23=i+23+1 by omega]
  by_cases hc : (i+23)%46 = 45
  · obtain ⟨a,b,_,_⟩ := lab_cut hc
    right;right
    refine ⟨?_,Or.inl ⟨a,b⟩⟩
    rw [RowMark.phase,RowMark.phase,RowMark.VPeriod,RowMark.VPeriod,a,b,
      period_cut hc,Int.cast_add,Int.cast_one]
    linarith [(R.jump_upper hs).2]
  rw [RowMark.phase,RowMark.phase,RowMark.VPeriod,RowMark.VPeriod,period_next hc,add_sub_add_right_eq_sub]
  rcases lab_space hc with h|⟨a,b⟩
  · rcases (lab_mesh (i+23)).1.cases with hi|hi
    · have sa := Half.of_pos (lab_mesh (i+23)) (by linarith)
      have sb := Half.of_pos (lab_mesh (i+23+1)) (by linarith)
      rw [R.V_pos sa,R.V_pos sb]
      by_cases hi : 6 ≤ lab (i+23)
      · left;linarith [R.stepFsharp sa sb (by linarith) hi]
      right;left;left;refine ⟨?_,?_,?_⟩ <;>linarith [sa.1]
    · have sa := Half.of_neg (lab_mesh (i+23)) (by linarith)
      have sb := Half.of_neg (lab_mesh (i+23+1)) (by
        rcases (lab_mesh (i+23+1)).1.cases with e|e <;> linarith)
      have a := R.V_neg sa
      have b := R.V_neg sb
      rw [add_sub_cancel_right] at a b
      rw [a,b,sub_sub_sub_cancel_right]
      by_cases h' : lab (i+23+1) ≤ -6
      · left;linarith [R.stepGsharp sa sb (by linarith) (by linarith)]
      right;left;right
      rcases (lab_mesh (i+23+1)).1.cases with t|t <;> refine ⟨?_,?_,?_⟩ <;>linarith
  right;right
  refine ⟨?_,Or.inr ⟨a,b⟩⟩
  rw [a,b]
  linarith [(R.jump_upper hs).1]

private theorem near_zero_price {s t : ℝ} (R : C.RowMark) (hs : Mesh s) (ht : Mesh t)
    (ss : |s| ≤ 8) (tt : 40 ≤ |t|) (opp : s*t ≤ 0) :
    C.FoldCost (R.idx+1) t (R.x s) 10 := by
  have hp := R.prefix_x hs
  obtain ⟨y,hy⟩ := C.continue_strip R.hi hp.2
  apply C.fold_cost_plain hy
  have h := C.endpoint_alternative (by simpa using hp.append hy : Strip C.body (C.w+s) y)
  have bounds := hy.2.bounds
  have e := abs_le.mp ss
  have t' := abs_le.mp ht.1.2
  rw [C.phi_eq_min,le_min_iff]
  rcases hs.1.cases with p|n
  · have m : t ≤ 0 := nonpos_of_mul_nonpos_right opp (by linarith)
    rw [abs_of_nonpos m] at tt
    rcases h with a|a
    · rw [abs_lt] at a
      rw [abs_of_neg (by linarith [C.r_lt] : t+y<0)]
      constructor <;>linarith [C.f_lt,C.r_lt]
    have g : Hval-C.f < s+y := by rcases lt_abs.mp a with z|z <;> linarith [C.f_lt]
    rw [abs_of_pos (by linarith [C.f_lt] : 0<t+y)]
    constructor <;>linarith [C.f_lt,C.r_lt]
  have m : 0 ≤ t := by
    by_contra! g
    exact opp.not_gt (mul_pos_of_neg_of_neg (by linarith) g)
  rw [abs_of_nonneg m] at tt
  rcases h with a|a
  · rw [abs_lt] at a
    rw [abs_of_pos (by linarith [C.r_lt] : 0<t+y)]
    constructor <;>linarith [C.f_lt,C.r_lt]
  have g : s+y < -Hval+C.f := by rcases lt_abs.mp a with z|z <;>linarith [C.f_lt]
  rw [abs_of_neg (by linarith [C.f_lt] : t+y<0)]
  constructor <;>linarith [C.f_lt,C.r_lt]

private theorem enclose_small {s t : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hs : Mesh s) (ht : Mesh t) (ss : |s| ≤ 8) (tt : 40 ≤ |t|) (opp : s*t ≤ 0) (b : Bool) :
    36 < |(B.trackPath t).z-(R.x s-R.row.step b)| := by
  linarith [B.formal_bound hexit ht b (near_zero_price R hs ht ss tt opp)]

private theorem strong_guard {z x y d a b : ℝ} (hz : InStrip z) (g : |b-a| ≤ 36)
    (l : 36 < |z-x|) (l' : 36 < |z-(x-d)|) (u : 36 < |z-y|) (u' : 36 < |z-(y-d)|) :
    Guard z x y d a b := by
  have hh := hFormal_min d
  rw [abs_le] at g
  have bg := hz.bounds
  rcases le_total b a with h|h
  · left;refine ⟨by linarith,.inr ⟨?_,?_⟩⟩
    · intro e; rcases lt_abs.mp l' with p|p <;>linarith
    intro e;rcases lt_abs.mp u with p|p <;>linarith
  right;refine ⟨by linarith,.inr ⟨?_,?_⟩⟩
  · intro e; rcases lt_abs.mp u' with p|p <;>linarith
  intro e;rcases lt_abs.mp l with p|p <;>linarith

private theorem run_step (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) :
    |R.liftedTest (i+1)-R.liftedTest i| ≤ 36 := by
  rw [RowMark.liftedTest,RowMark.liftedTest,add_sub_add_right_eq_sub,
    show i+1+23=i+23+1 by omega]
  exact B.exit_steps hexit hd _

private theorem small_guard (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ) (eq : j=i ∨ j=i+1)
    (hh : (2 ≤ lab (i+23) ∧ lab (i+1+23) ≤ 8 ∧ lab (i+23) ≤ lab (i+1+23)) ∨
      (-8 ≤ lab (i+23) ∧ lab (i+1+23) ≤ -2 ∧ lab (i+23) ≤ lab (i+1+23))) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) := by
  have a : |lab (i+23)| ≤ 8 := by rw [abs_le];rcases hh with h|h <;>constructor <;>linarith
  have b : |lab (i+1+23)| ≤ 8 := by rw [abs_le];rcases hh with h|h <;>constructor <;>linarith
  have c : 40 ≤ |lab j| := by
    have t := (fold_antipodes (lab_mesh (j+23)).1 (lab_mesh j).1 (lab_anti j)).1
    rcases eq with h|h <;>rw [h] at t ⊢ <;>linarith
  have opp : lab (i+23)*lab j ≤ 0 ∧ lab (i+1+23)*lab j ≤ 0 := by
    rcases hh with h|h
    · have t : lab j ≤ 0 := by
        have w := abs_le.mp (lab_mesh j).1.2
        rcases lab_pair j with t|t <;> rcases eq with e|e <;>rw [e] at t w ⊢ <;>linarith
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) t,mul_nonpos_of_nonneg_of_nonpos (by linarith) t⟩
    have t : 0 ≤ lab j := by
      have w := abs_le.mp (lab_mesh j).1.2
      rcases lab_pair j with t|t <;> rcases eq with e|e <;>rw [e] at t w ⊢ <;>linarith
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) t,mul_nonpos_of_nonpos_of_nonneg (by linarith) t⟩
  have x := B.enclose_small hexit (lab_mesh _) (lab_mesh _) a c opp.1
  have y := B.enclose_small hexit (lab_mesh _) (lab_mesh _) b c opp.2
  apply strong_guard (B.Z_in j) (B.run_step hexit hd i)
  · simpa only [Z,RowMark.firstTest,Row.step_down,sub_neg_eq_add] using x false
  · simpa only [Z,RowMark.firstTest,Row.step_up,Row.size,add_sub_add_left_eq_sub,add_sub_add_right_eq_sub,
      show R.x (lab (i+23))+R.row.u-(R.row.u+R.row.v)=R.x (lab (i+23))-R.row.v by ring] using x true
  · simpa only [Z,RowMark.firstTest,Row.step_down,sub_neg_eq_add] using y false
  · simpa only [Z,RowMark.firstTest,Row.step_up,Row.size,
      show R.x (lab (i+1+23))+R.row.u-(R.row.u+R.row.v)=R.x (lab (i+1+23))-R.row.v by ring] using y true



private theorem recover_margin {s t : ℝ} (R : C.RowMark) (hs : Mesh s) (ht : Mesh t)
    (hand : |s|=46) (htiny : |t|=2) (hp : R.TurnRecovers s) :
    C.FoldCost (R.idx+1) t (R.x s) 12 := by
  obtain ⟨y,hy,hc⟩ := hp
  have hb := C.main_budget hs.1
  have h := C.accurate_end hs.1 (by simpa using (R.prefix_x hs).append hy) hc hb.1 hb.2
  have dist := hs.1.dist ht.1
  have hr : Qval-4 ≤ rho (s-t) := by
    rw [rho_eq_min dist, le_min_iff]
    constructor <;> linarith [abs_sub s t,abs_sub_abs_le_abs_sub s t]
  apply C.fold_cost_plain hy
  rcases h with h|h
  · linarith [C.central_test dist h]
  · linarith [C.outer_test hs.1 dist (hs.1.direction (by linarith)) h]

private theorem small_margin {s t : ℝ} (R : C.RowMark) (hs : Mesh s) (ht : Mesh t)
    (ha : |s| = 2) (hanti : |s-t|=Qval) :
    C.FoldCost (R.idx+1) t (R.x s) 4 := by
  have he := R.prefix_x hs
  obtain ⟨y,hy⟩ := C.continue_strip R.hi he.2
  have h : Accurate s y 2 := by
    rcases C.endpoint_alternative (by simpa using he.append hy :
        Strip C.body (C.w+s) y) with a | a
    · exact .inl (a.trans C.r_lt).le
    · right
      rw [abs_eq (by norm_num : (0:ℝ) ≤ 2)] at ha
      rcases ha with rfl | rfl <;> norm_num [sgn] <;>
        rw [abs_le] <;> rcases lt_abs.mp a with h | h <;>
        constructor <;> linarith [C.f_lt,hy.2.bounds]
  have hr : rho (s-t)=Qval := by rw [rho_eq_abs hanti.le,hanti]
  apply C.fold_cost_plain hy
  rcases h with h|h
  · linarith [C.central_test (hs.1.dist ht.1) h]
  · linarith [C.outer_test hs.1 (hs.1.dist ht.1) (fold_antipodes hs.1 ht.1 hanti).2 h]

/-- When the first label is large positive, a critical lower test has
a recovered suffix. The second, negative label works at the upper end. -/
private theorem room_price {s t : ℝ} (R : C.RowMark) (hs : Mesh s) (ht : Mesh t)
    (hand : |s|=46) (htiny : |t|=2)
    (room : if 0<s then R.x s ≤ 40 else -40 ≤ R.x s) :
    C.FoldCost (R.idx+1) t (R.x s) 10 := by
  let D := |s|+C.A s-4
  have hk : D ≤ Qval := by unfold D;linarith [C.A_bounds s,C.f_lt]
  have fee : D ≤ C.Phi (s+C.own s C.n) := by
    rw [C.phi_eq_min,C.own_end hs.1,le_min_iff]
    unfold D
    constructor <;>linarith [C.A_bounds s,C.f_add_r,C.f_lt]
  have side : if 0<s then R.x s-C.own s (R.idx+1) < Nval-D else
      C.own s (R.idx+1)-R.x s < Nval-D := by
    have a := ((C.own s).mem (R.idx+1) R.hi).bounds
    split at room <;>rename_i e <;>simp only [e,↓reduceIte] <;>linarith
  obtain ⟨y,hy,hg⟩ := RowMark.restore_exact R.hi (R.prefix_x hs) hk fee side
  have h := C.accurate_end hs.1 (by simpa using (R.prefix_x hs).append hy) hg (b:=4)
    (by norm_num) (by unfold D;linarith)
  have dist := hs.1.dist ht.1
  have hr : Qval-4 ≤ rho (s-t) := by
    rw [rho_eq_min dist,le_min_iff]
    constructor <;>linarith [abs_sub s t,abs_sub_abs_le_abs_sub s t]
  apply C.fold_cost_plain hy
  rcases h with h|h
  · linarith [C.central_test dist h]
  linarith [C.outer_test hs.1 dist (hs.1.direction (by linarith)) h]



private theorem large_guard (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ) (a : lab (i+23) = 46)
    (b : lab (i+1+23) = -46) (tiny : |lab j| = 2)
    (hl : R.liftedTest (i+1)-R.liftedTest i ≤ hFormal R.row.size) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) := by
  have ep := B.exit_eighteen hexit
  unfold tau Row.size at ep
  have h := abs_le.mp hd
  change -(20:ℝ) ≤ R.row.u+R.row.v-Hval ∧ R.row.u+R.row.v-Hval ≤ 20 at h
  have hz := (B.Z_in j).bounds
  have hmin := hFormal_min R.row.size
  have hmin' : 28 ≤ hFormal (R.row.u+R.row.v) := hmin
  have edge := B.run_step hexit hd i
  have desc := (abs_le.mp edge).1
  have combo : R.row.u+R.row.v-Hval+(R.liftedTest i-R.liftedTest (i+1)) ≤ 54 := by linarith
  left;refine ⟨hl,Or.inr ⟨?_,?_⟩⟩
  · intro lo
    by_contra! bound
    unfold RowMark.firstTest Row.size at lo bound
    by_cases short : R.row.u+R.row.v ≤ Hval
    · have f := room_price R (lab_mesh (i+23)) (lab_mesh j) (by rw [a]; norm_num) tiny
        (by rw [ite_eq_left (by rw [a];norm_num : 0<lab (i+23))];linarith [R.row.hu])
      have e := B.formal_bound hexit (lab_mesh j) true f
      rw [Row.step_up] at e
      change Qval-10 < |B.Z j-(R.x (lab (i+23))-R.row.v)| at e
      rcases lt_abs.mp e with m|m <;>linarith
    have tight : R.liftedTest i-R.liftedTest (i+1) ≤ 36 := by linarith
    have cost : C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+23))) 12 := by
      by_cases p : R.TurnRecovers (lab (i+23))
      · exact recover_margin R (lab_mesh _) (lab_mesh j) (by rw [a];norm_num) tiny p
      have v := R.failed_pos (lab_mesh _) (by rw [a]; norm_num) p
      have largeStep : 16 < tau R.row := by
        have g := (abs_le.mp (R.phase_step (all_good R).1 (i+23))).1
        rw [RowMark.liftedTest,RowMark.liftedTest,add_sub_add_right_eq_sub,show i+1+23=i+23+1 by omega] at bound
        rw [show i+23+1=i+1+23 by omega] at bound g
        unfold k at g
        unfold tau Row.size at g ⊢
        rcases le_total 0 (R.row.u+R.row.v-Hval) with e|e
        · rw [abs_of_nonneg e] at g;linarith [v.2.1,R.row.hu]
        rw [abs_of_nonpos e] at g;linarith [v.2.1,R.row.hu]
      rw [show lab (i+23)=large true by rw [a];norm_num [large,Qval]]
      apply B.extreme_price hexit true largeStep _ tiny
      have pr : R.x (lab (i+23))=R.input (lab (i+23))+R.row.v := by rw [RowMark.x,projVal,v.1,Row.step_up]
      norm_num [large,Qval,face]
      rw [← a]
      linarith
    have e := B.formal_bound hexit (lab_mesh j) true cost
    rw [Row.step_up] at e
    change Qval-12 < |B.Z j-(R.x (lab (i+23))-R.row.v)| at e
    rcases lt_abs.mp e with e|e <;> linarith
  · intro hi
    by_contra! bound
    unfold RowMark.firstTest at hi bound
    by_cases short : R.row.u+R.row.v ≤ Hval
    · have f := room_price R (lab_mesh (i+1+23)) (lab_mesh j) (by rw [b]; norm_num) tiny
        (by rw [ite_eq_right (by rw [b];norm_num : ¬0<lab (i+1+23))];linarith [R.row.hv])
      have e := B.formal_bound hexit (lab_mesh j) false f
      rw [Row.step_down,sub_neg_eq_add] at e
      change Qval-10 < |B.Z j-(R.x (lab (i+1+23))+R.row.u)| at e
      rcases lt_abs.mp e with m|m <;>linarith
    have tight : R.liftedTest i-R.liftedTest (i+1) ≤ 36 := by linarith
    have cost : C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+1+23))) 12 := by
      by_cases p : R.TurnRecovers (lab (i+1+23))
      · exact recover_margin R (lab_mesh _) (lab_mesh j) (by rw [b];norm_num) tiny p
      have v := R.failed_neg (lab_mesh _) (by rw [b]; norm_num) p
      have largeStep : 16 < tau R.row := by
        have g := (abs_le.mp (R.phase_step (all_good R).1 (i+23))).1
        rw [RowMark.liftedTest,RowMark.liftedTest,add_sub_add_right_eq_sub,show i+1+23=i+23+1 by omega] at bound
        rw [show i+23+1=i+1+23 by omega] at bound g
        unfold k at g
        unfold tau Row.size at g ⊢
        rcases le_total 0 (R.row.u+R.row.v-Hval) with e|e
        · rw [abs_of_nonneg e] at g;linarith [v.2.1,R.row.hv]
        rw [abs_of_nonpos e] at g;linarith [v.2.1,R.row.hv]
      rw [show lab (i+1+23)=large false by rw [b];norm_num [large,Qval]]
      apply B.extreme_price hexit false largeStep _ tiny
      have pr : R.x (lab (i+1+23))=R.input (lab (i+1+23))-R.row.u := by rw [RowMark.x,projVal,v.1,Row.step_down];ring
      norm_num [large,Qval,face]
      rw [← b]
      linarith
    have e := B.formal_bound hexit (lab_mesh j) false cost
    rw [Row.step_down,sub_neg_eq_add] at e
    change Qval-12 < |B.Z j-(R.x (lab (i+1+23))+R.row.u)| at e
    rcases lt_abs.mp e with e|e <;> linarith

private theorem cut_guard (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ) {A D : ℝ} (hA : A ≤ 10) (hD : D ≤ 10)
    (hc : C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+23))) A)
    (he : C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+1+23))) D)
    (hl : R.liftedTest (i+1)-R.liftedTest i ≤ hFormal R.row.size) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) := by
  have hz := (B.Z_in j).bounds
  have hmin := hFormal_min R.row.size
  have hmin' : 28 ≤ hFormal (R.row.u+R.row.v) := hmin
  have edge := B.run_step hexit hd i
  have desc := (abs_le.mp edge).1
  left;refine ⟨hl,Or.inr ⟨?_,?_⟩⟩
  · intro lo
    have e := B.formal_bound hexit (lab_mesh j) true hc
    rw [Row.step_up] at e
    change Qval-A < |B.Z j-(R.x (lab (i+23))-R.row.v)| at e
    unfold RowMark.firstTest Row.size at lo ⊢
    rcases lt_abs.mp e with e|e <;> linarith
  intro hi
  have e := B.formal_bound hexit (lab_mesh j) false he
  rw [Row.step_down,sub_neg_eq_add] at e
  change Qval-D < |B.Z j-(R.x (lab (i+1+23))+R.row.u)| at e
  unfold RowMark.firstTest at hi ⊢
  rcases lt_abs.mp e with e|e <;> linarith

private theorem common_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : B.BothTests R i := by
  have sign : R.markSign = -1 := by
    have e := B.exit_neg
    rw [hexit] at e
    exact e
  have gap : k R.row+10 ≤ hFormal R.row.size := by rw [add_comm];exact hFormal_step hd
  have hl := step_cases R sign gap i
  by_cases h : i % 46 = 45
  · obtain ⟨a,b,e,f⟩ := lab_cut h
    have hu : R.liftedTest (i+1)-R.liftedTest i ≤ hFormal R.row.size := by
      rcases hl with h|hh|h
      · exact (abs_le.mp h).2
      · rcases hh with g|g <;>linarith
      exact h.1
    obtain ⟨s, hs, cp, cn, g⟩ := B.turn_gap_cut hexit hd
    refine ⟨R.x s + R.row.u, ?_, B.as_pair (R:=R) (s:=s) ?_⟩
    · rcases hs with h₁ | h₂
      · left
        refine ⟨by rw [RowMark.firstTest,e,h₁],?_⟩
        have cm := small_margin R (lab_mesh (i+1+23)) (lab_mesh (i+1)) (by rw [f];norm_num)
          (lab_anti (i+1))
        apply B.cut_guard hexit hd i (i+1) (A:=8+C.f) (by linarith [C.f_lt]) _ _ cm hu
        · norm_num
        rw [b,e,← h₁]
        exact cn
      · right
        refine ⟨by rw [RowMark.firstTest,f,h₂],?_⟩
        have cm := small_margin R (lab_mesh (i+23)) (lab_mesh i) (by rw [e];norm_num)
          (lab_anti i)
        apply B.cut_guard hexit hd i i (D:=8+C.f) _ (by linarith [C.f_lt]) cm _ hu
        · norm_num
        rw [a,f,← h₂]
        exact cp
    · rwa [a,b]
  obtain ⟨s,hs,g⟩ := B.turn_gap_ordinary (B.divide_all hexit hd) hexit hd (lab_mesh i) (lab_mesh (i+1))
    (lab_mesh (i+23)) (lab_mesh (i+1+23)) (lab_anti i) (lab_anti (i+1)) (lab_extreme _) (lab_extreme _) (lab_space h)
  have gs (j : ℤ) (eq : j=i ∨ j=i+1) :
      Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i+1)) := by
    rcases hl with h₀|hh|⟨hu,⟨a,b⟩|⟨a,b⟩⟩
    · exact .inl ⟨(abs_le.mp h₀).2,.inl (abs_le.mp h₀).1⟩
    · exact B.small_guard hexit hd i j eq hh
    · apply B.large_guard hexit hd i j a b _ hu
      have e : |lab (j+23)|=46 := by rcases eq with rfl|rfl <;> simp [a,b]
      linarith [(fold_antipodes (lab_mesh (j+23)).1 (lab_mesh j).1 (lab_anti j)).1]
    · have d := (lab_next h).1
      have m := lab_anti i
      have n := lab_anti (i+1)
      rw [a] at m
      rw [b] at n
      have y := abs_le.mp (lab_mesh i).1.2
      have z := abs_le.mp (lab_mesh (i+1)).1.2
      rcases le_abs.mp m.ge with g|g <;> rcases le_abs.mp n.ge with e|e <;> linarith
  refine ⟨R.x s + R.row.u, ?_, B.as_pair (R:=R) (s:=s) g⟩
  rcases hs with h₁ | h₂
  · exact .inl ⟨by rw [RowMark.firstTest,h₁],gs _ (.inr rfl)⟩
  · exact .inr ⟨by rw [RowMark.firstTest,h₂],gs _ (.inl rfl)⟩

private theorem near_center {s t : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (hs : Mesh s) (ht : Mesh t)
    (ha : |s-t|=Qval) (hsign : 0 ≤ s*(s-t))
    (near : tau R.row ≤ 12 ∨ |R.x s| ≤ Qval+4) (b : Bool) :
    34 < |(B.trackPath t).z-(R.x s-R.row.step b)| := by
  rcases near with h|h
  · have fee := R.fold_true_price (P:=14) (by norm_num) hd hs ht
      ⟨12+C.r,by linarith [C.r_pos],by linarith,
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
  have fee : C.FoldCost (R.idx+1) t (R.x s) 14 := by
    apply C.fold_cost_plain hy
    have w : rho (s-t)=Qval := by rw [rho_eq_abs ha.le,ha]
    rcases ac with e|e
    · linarith [C.central_test (hs.1.dist ht.1) e]
    linarith [C.outer_test hs.1 (hs.1.dist ht.1) hsign e]
  linarith [B.formal_bound hexit ht b fee]

private theorem top_margin (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ)
    (z : B.Z i+hFormal R.row.size < R.firstTest i-R.row.size)
    (e : R.firstTest i ≤ R.leftLimit+(Hval+k R.row)-40) : B.Z i < -54 := by
  have upper := B.exit_eighteen hexit
  have g := hFormal_min R.row.size
  have u := R.row.hu
  have v := R.row.hv
  have first : R.leftLimit + (Hval+k R.row) - R.row.size ≤ 20 := by
    have c := (R.test_bounds hd).2.2.2.1
    linarith
  have y : R.firstTest i-R.row.size = R.x (lab (i+23))-R.row.v := by
    rw [RowMark.firstTest,Row.size];ring
  by_contra! bad
  rw [y] at z
  have small : tau R.row ≤ 12 ∨ |R.x (lab (i+23))| ≤ Qval+4 := by
    by_cases c : tau R.row ≤ 12
    · exact .inl c
    have h : 0 ≤ tau R.row := by linarith
    have w : Hval+k R.row=R.row.size := by rw [k,abs_of_nonneg h];unfold tau;ring
    have p : 14 < R.leftLimit := by linarith
    rw [RowMark.leftLimit,projLo,ite_eq_left h,sub_add_cancel] at p
    have a := lt_of_lt_of_le p (min_le_right (Hval-R.row.v) (max 0 (R.row.u-Hval)))
    rw [lt_max_iff] at a
    right
    rw [abs_le]
    unfold tau Row.size at upper
    rcases a with a|a <;>constructor <;>linarith
  have f := B.near_center hexit hd (lab_mesh (i+23)) (lab_mesh i) (lab_anti i)
    (fold_antipodes (lab_mesh (i+23)).1 (lab_mesh i).1 (lab_anti i)).2 small true
  rw [Row.step_up] at f
  change 34 < |B.Z i - _| at f
  rcases lt_abs.mp f with m|m <;>linarith

private theorem bottom_margin (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ)
    (z : R.firstTest i+hFormal R.row.size < B.Z i)
    (e : R.leftLimit+40 ≤ R.firstTest i) : 54 < B.Z i := by
  have upper := B.exit_eighteen hexit
  have g := hFormal_min R.row.size
  have u := R.row.hu
  have v := R.row.hv
  have p0l := (abs_le.mp (R.test_bounds hd).2.2.1).1
  unfold RowMark.firstTest at z e
  by_contra! bad
  have small : tau R.row ≤ 12 ∨ |R.x (lab (i+23))| ≤ Qval+4 := by
    by_cases c : tau R.row ≤ 12
    · exact .inl c
    have h : 0 ≤ tau R.row := by linarith
    have p : R.leftLimit < -14 := by linarith
    rw [RowMark.leftLimit,projLo,ite_eq_left h,sub_add_cancel] at p
    rcases min_lt_iff.mp p with a|a
    · right
      rw [abs_le]
      unfold tau Row.size at upper
      constructor <;>linarith
    linarith [le_max_left (0:ℝ) (R.row.u-Hval)]
  have f := B.near_center hexit hd (lab_mesh (i+23)) (lab_mesh i) (lab_anti i)
    (fold_antipodes (lab_mesh (i+23)).1 (lab_mesh i).1 (lab_anti i)).2 small false
  rw [Row.step_down,sub_neg_eq_add] at f
  change 34 < |B.Z i - _| at f
  rcases lt_abs.mp f with m|m <;>linarith



private theorem first_far (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : OwnFar (B.Z i) (R.firstTest i) R.row.size R.leftLimit (k R.row) := by
  have hdir : 0 ≤ lab (i+23) * (lab (i+23) - lab i) := by
    apply opposite_direction
    have a := abs_le.mp (lab_mesh i).1.2
    rcases lab_pair i with ⟨h,e⟩ | ⟨h,e⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h.le
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le
  have hr : Qval ≤ rho (lab (i+23) - lab i) := by
    rw [rho_eq_abs (lab_anti i).le, lab_anti]
  have h := B.turn_gap hexit hd (lab_mesh (i+23)) (lab_mesh i) hr hdir
  refine ⟨?_,B.top_margin hexit hd i,B.bottom_margin hexit hd i⟩
  rw [Far, RowMark.firstTest, Row.size,
    show R.x (lab (i+23)) + R.row.u - (R.row.u + R.row.v) =
      R.x (lab (i+23)) - R.row.v by ring]
  have a := h false
  rw [Row.step_down, sub_neg_eq_add] at a
  exact ⟨a, h true⟩

theorem exclude_row (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) : False :=
  B.exclude_row_given_tests hexit hd (B.first_far hexit hd) (B.common_pair hexit hd)

end C95.TwoRefContext.BlockContext
