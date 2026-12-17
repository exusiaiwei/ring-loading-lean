module

public import C95.TurnCompare
public import C95.TurnExitSteps
public import C95.TurnInputs
public import C95.Sec5_OddCycles
public import C95.TurnRecover
public import C95.TurnLevels

/-! The winding obstruction at a row exit. At a cyclic boundary it
is enough to have a common pair of tests from either endpoint. -/
@[expose] public section
noncomputable section

/-! Real-interval order and a level half-turn. Contributed by the parallel step review. -/

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

/-- Cross comparison down to a displacement of two before the antipode. -/
private theorem star_cross (R : C.RowMark) (hp : R.markSign = 1)
    {s t : ℝ} (hs : Half s) (ht : Half t) (g : s ≤ t+2) :
    R.F s - R.G t < W R.row / 2 ∧ R.G s - R.F t < W R.row / 2 := by
  rcases le_or_gt s t with h|h
  · exact R.mixed_forward hp hs ht h
  have a := R.nearby (.full hs) (.full ht) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have b := R.nearby (.full ht) (.full hs) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [abs_of_nonneg (by linarith : 0 ≤ s-t),abs_le] at a
  rw [abs_of_nonpos (by linarith : t-s ≤ 0),abs_le] at b
  norm_num [liftErr,loss,W] at a b ⊢
  constructor <;> linarith

private theorem star_period {s t : ℝ} {p q : ℤ} (hs : Mesh s) (ht : Mesh t)
    (lo : 44 ≤ (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval))
    (hi : (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval) ≤ 92) :
    q=p ∨ q=p+1 := by
  have a := abs_le.mp hs.1.2
  have b := abs_le.mp ht.1.2
  have low : (p:ℝ) - 1 < q := by linarith
  have high : (q:ℝ) < p + 2 := by linarith
  have low' : p-1 < q := by exact_mod_cast low
  have high' : q < p+2 := by exact_mod_cast high
  omega

private theorem star_rise (R : C.RowMark) (hp : R.markSign = 1)
    {s t : ℝ} {p q : ℤ} (hs : Mesh s) (ht : Mesh t)
    (lo : 44 ≤ (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval))
    (hi : (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval) ≤ 92) :
    R.V s + (p:ℝ)*W R.row < R.V t + (q:ℝ)*W R.row := by
  have a := abs_le.mp hs.1.2
  have b := abs_le.mp ht.1.2
  rcases star_period hs ht lo hi with eq|eq
  · rw [eq] at lo ⊢
    have hs' := Half.of_neg hs (by rcases hs.1.cases with h|h <;> linarith)
    have ht' := Half.of_pos ht (by rcases ht.1.cases with h|h <;> linarith)
    have e := R.V_neg hs'
    rw [add_sub_cancel_right] at e
    rw [e,R.V_pos ht',hp,one_mul]
    linarith [(star_cross R hp hs' ht' (by linarith)).2]
  rw [eq, Int.cast_add, Int.cast_one,add_mul,one_mul] at lo hi ⊢
  rcases hs.1.cases with h|h
  · have hs' := Half.of_pos hs (by linarith)
    rw [R.V_pos hs']
    rcases ht.1.cases with v|v
    · have ht' := Half.of_pos ht (by linarith)
      rw [R.V_pos ht']
      have u := R.F_bound (.full hs') (.full ht')
      rw [abs_of_nonneg (by linarith : 0 ≤ s-t),abs_le] at u
      norm_num [liftErr,loss] at u
      unfold W
      linarith
    have ht' := Half.of_neg ht (by linarith)
    have e := R.V_neg ht'
    rw [add_sub_cancel_right] at e
    rw [e,hp,one_mul]
    linarith [(star_cross R hp hs' ht' (by linarith)).1]
  have hs' := Half.of_neg hs (by linarith)
  have ht' := Half.of_neg ht (by linarith)
  have e := R.V_neg hs'
  have f := R.V_neg ht'
  rw [add_sub_cancel_right] at e f
  rw [e,f]
  have u := R.G_bound (.full hs') (.full ht')
  rw [add_sub_add_right_eq_sub,abs_of_nonneg (by linarith : 0 ≤ s-t),abs_le] at u
  norm_num [liftErr,loss] at u
  unfold W
  linarith

/-- Sheet numbers do not decrease over any forward arc of length in [44,92]. -/
theorem sheet_interval {s t : ℝ} {p q i j : ℤ}
    (hs : Mesh s) (ht : Mesh t)
    (lo : 44 ≤ (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval))
    (hi : (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval) ≤ 92)
    (first : B.entMark.liftAt s+(p:ℝ)*B.entMark.width-B.entMark.projection s=(i:ℝ)*B.entMark.width)
    (last : B.entMark.liftAt t+(q:ℝ)*B.entMark.width-B.entMark.projection t=(j:ℝ)*B.entMark.width) :
    i ≤ j := by
  have rise : B.entMark.liftAt s+(p:ℝ)*B.entMark.width <
      B.entMark.liftAt t+(q:ℝ)*B.entMark.width := by
    rcases B.entrance with e|⟨a,ha,hm,e⟩
    · rw [e]
      simp only [Mark.liftAt,Mark.width]
      linarith
    have h := B.ent_pos
    rw [e] at h ⊢
    exact star_rise (RowMark.mk (C:=C) a ha hm) h hs ht lo hi
  by_contra! h
  have g : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
  have step := mul_le_mul_of_nonneg_right g B.width_pos.le
  rw [add_mul,one_mul] at step
  linarith [(abs_le.mp (B.entrance_distance ht hs)).2]

end C95.TwoRefContext.BlockContext

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

def LevelInside (i : ℤ) : Prop :=
  ∀ v : ℝ, Mesh v → lab i ≤ v → v ≤ lab (i+1) → lab (i+1)-lab i ≤ 2 →
    B.entMark.liftAt v+(period i:ℝ)*B.entMark.width-B.entMark.projection v=
      (B.sheet i:ℝ)*B.entMark.width

private def realLevel (i : ℤ) (v : ℝ) : ℤ :=
  Classical.choose (B.entrance_mod v) + period i

private theorem realLevel_spec (i : ℤ) (v : ℝ) :
    B.entMark.liftAt v+(period i:ℝ)*B.entMark.width-B.entMark.projection v =
      (B.realLevel i v : ℝ)*B.entMark.width := by
  have h := Classical.choose_spec (B.entrance_mod v)
  rw [realLevel,Int.cast_add,add_mul,← h]
  ring

private theorem level_main (i : ℤ) : B.realLevel i (lab i) = B.sheet i := by
  have a := B.realLevel_spec i (lab i)
  have b := B.sheet_eq i
  unfold X liftX at b
  have e : (B.realLevel i (lab i) : ℝ) = (B.sheet i : ℝ) := by
    apply mul_right_cancel₀ B.width_pos.ne'
    exact a.symm.trans b
  exact_mod_cast e

private theorem level_period (i : ℤ) (v : ℝ) :
    B.realLevel (i+44) v = B.realLevel i v + 1 := by
  rw [realLevel,realLevel,period_succ,add_assoc]

private theorem level_interval {i j : ℤ} {v w : ℝ} (hv : Mesh v) (hw : Mesh w)
    (lo : 44 ≤ loc j - loc i + (w-lab j) - (v-lab i))
    (hi : loc j - loc i + (w-lab j) - (v-lab i) ≤ 92) :
    B.realLevel i v ≤ B.realLevel j w := by
  exact B.sheet_interval hv hw
    (by linarith only [lo,lab_unroll i,lab_unroll j])
    (by linarith only [hi,lab_unroll i,lab_unroll j])
    (B.realLevel_spec i v) (B.realLevel_spec j w)

private theorem ordered_loc {i j : ℤ} (e : i ≤ j) : loc i ≤ loc j := by
  rcases e.eq_or_lt with h|h
  · exact le_of_eq (congrArg loc h)
  exact (loc_strict h).le

private theorem full_loc (i : ℤ) : loc (i+44) = loc i + 92 := by
  rw [show i+44=i+22+22 by omega,loc_anti,loc_anti]
  ring

private def edgeHigh (i : ℤ) : Prop :=
  ∃ v : ℝ, Mesh v ∧ lab i ≤ v ∧ v ≤ lab i+2 ∧ B.sheet 0 < B.realLevel i v

/-- The full next period is an upper comparison point for every possible
witness. No continuity or real-valued minimum is needed. -/
private theorem first_high (hm : @GoodMarks C) :
    ∃ q : ℤ, B.edgeHigh q ∧ ∀ j : ℤ, j < q → ∀ v : ℝ, Mesh v →
        lab j ≤ v → v ≤ lab j+2 → B.realLevel j v ≤ B.sheet 0 := by
  classical
  have start : ∃ n : ℕ, B.edgeHigh ((n:ℤ)-65) := by
    refine ⟨109,?_⟩
    rw [show ((109:ℕ):ℤ)-65=0+44 by omega]
    refine ⟨_, lab_mesh _, le_rfl, by linarith, ?_⟩
    rw [B.level_main,B.sheet_period]
    omega
  let q := (Nat.find start : ℤ)-65
  refine ⟨q,Nat.find_spec start,?_⟩
  intro j hj v hv a b
  by_cases old : j < -65
  · have h := B.level_interval (i:=j) (j:=j+44) hv (lab_mesh (j+44))
      (by linarith [full_loc j]) (by linarith [full_loc j])
    rw [B.level_main] at h
    exact h.trans (B.sheet_mono hm _ _ (by omega))
  have small : (j+65).toNat < Nat.find start := by unfold q at hj; omega
  have before := Nat.find_min start small
  rw [show ((j+65).toNat : ℤ)-65=j by omega] at before
  exact le_of_not_gt (fun e => before ⟨v,hv,a,b,e⟩)

/-- Choose a vertex or a point strictly after that vertex as the witness.
The latter permits one further edge before the upper cutoff. -/
private theorem choose_start (hm : @GoodMarks C) :
    ∃ (q m : ℤ) (p : ℝ), Mesh p ∧ lab q ≤ p ∧ p ≤ lab q+2 ∧
      B.sheet 0 < B.realLevel q p ∧
      ((m = q+21 ∧ p=lab q) ∨ (m=q+22 ∧ B.sheet q ≤ B.sheet 0)) ∧
      ∀ j : ℤ, j < q → ∀ v : ℝ, Mesh v →
        lab j ≤ v → v ≤ lab j+2 → B.realLevel j v ≤ B.sheet 0 := by
  obtain ⟨q, ⟨p,hp,a,b,e⟩, before⟩ := B.first_high hm
  rcases le_or_gt (B.sheet q) (B.sheet 0) with h|h
  · exact ⟨q,q+22,p,hp,a,b,e,.inr ⟨rfl,h⟩,before⟩
  exact ⟨q,q+21,lab q,lab_mesh _,le_rfl,by linarith,
    by rw [B.level_main];exact h,.inl ⟨rfl,rfl⟩,before⟩

/-- A common sheet on 22 whole edges. The last vertex is included. The
interior assertion is simultaneous for all real labels on ordinary edges. -/
theorem clean_real (hm : @GoodMarks C) :
    ∃ i : ℤ, (∀ j, i ≤ j → j < i+22 → B.sheet (j+1)=B.sheet j) ∧
              (∀ j, i ≤ j → j < i+22 → B.LevelInside j) := by
  obtain ⟨q,m,p,hp,a,b,high,start,before⟩ := B.choose_start hm
  have span : q+21 ≤ m ∧ m ≤ q+22 := by rcases start with h|h <;> omega
  have upper (j : ℤ) (hj : j < q+44) (v : ℝ) (hv : Mesh v)
      (lo : lab j ≤ v) (hi : v ≤ lab j+2) :
      B.realLevel j v ≤ B.sheet 0 + 1 := by
    have e : lab (j-44)=lab j := by simpa only [sub_add_cancel] using lab_period (j-44) |>.symm
    have g := before (j-44) (by omega) v hv (by rw [e];exact lo) (by rw [e];exact hi)
    have t := B.level_period (j-44) v
    rw [sub_add_cancel] at t
    omega
  have major (j : ℤ) (jl : m ≤ j) (ju : j ≤ m+22) :
      B.sheet j = B.sheet 0+1 := by
    have top : B.sheet j ≤ B.sheet 0+1 := by
      rcases lt_or_ge j (q+44) with l|l
      · rw [← B.level_main]
        exact upper j l _ (lab_mesh _) le_rfl (by linarith)
      have hj : j=q+44 := by omega
      rw [hj,B.sheet_period]
      rcases start with h|h <;> omega
    have bot : B.sheet 0 < B.sheet j := by
      by_cases early : j=q+21
      · have eq : p=lab q := by rcases start with h|h;exact h.2;omega
        rw [eq,B.level_main] at high
        exact high.trans_le (B.sheet_mono hm _ _ (by omega))
      have l := ordered_loc (show q+22 ≤ j by omega)
      have h := ordered_loc (show j ≤ q+44 by omega)
      rw [loc_anti] at l
      rw [full_loc] at h
      have z := B.level_interval (i:=q) (j:=j) hp (lab_mesh j)
        (by linarith) (by linarith)
      rw [B.level_main] at z
      exact high.trans_le z
    omega
  refine ⟨m,?_,?_⟩
  · intro j jl ju
    rw [major (j+1) (by omega) (by omega),major j jl ju.le]
  intro j jl ju v hv lo hi width
  have uncut : j%44 ≠ 43 := by
    intro hc
    obtain ⟨s,t,_⟩ := lab_cut hc
    linarith
  have next := lab_unroll (j+1)
  rw [period_next uncut] at next
  have top := upper j (by omega) v hv lo (by linarith)
  have end_le := ordered_loc (show j+1 ≤ q+44 by omega)
  rw [full_loc] at end_le
  have enough : 44 ≤ loc j-loc q+(v-lab j)-(p-lab q) := by
    by_cases early : j=q+21
    · have eq : p=lab q := by rcases start with h|h;exact h.2;omega
      have shift := ordered_loc (show q+22 ≤ j+1 by omega)
      rw [loc_anti] at shift
      linarith [lab_unroll j]
    have shift := ordered_loc (show q+22 ≤ j by omega)
    rw [loc_anti] at shift
    linarith
  have bot := high.trans_le (B.level_interval hp hv enough (by linarith [lab_unroll j]))
  have eq : B.realLevel j v=B.sheet 0+1 := by omega
  rw [B.realLevel_spec,eq,major j jl ju.le]

end C95.TwoRefContext.BlockContext

namespace C95.TwoRefContext
open Turn
variable {C : TwoRefContext}
namespace RowMark
variable (R : C.RowMark)

def leftLimit := projLo R.row + R.row.u
def firstTest (i : ℤ) := R.x (lab (i+22)) + R.row.u
def liftedTest (i : ℤ) := R.phase (i+22) + R.row.u

theorem test_bounds (hd : k R.row ≤ 20) :
    Bounds (k R.row) R.row.size R.leftLimit := by
  have cap : R.row.size ≤ Hval+k R.row := by unfold k tau;linarith [le_abs_self (R.row.size-Hval)]
  refine ⟨⟨R.k_nonneg, hd⟩, hd, ?_⟩
  unfold leftLimit projLo
  split
  · rename_i h
    rw [sub_add_cancel, k, abs_of_nonneg h]
    have e := (p0_abs R.row).trans (max_le le_rfl h)
    exact ⟨e, (le_abs_self _).trans e, by simpa only [k,abs_of_nonneg h] using (show 8+k R.row ≤ hFormal R.row.size from hFormal_step hd),by unfold tau;linarith⟩
  · rw [show -Hval + R.row.v + R.row.u = tau R.row by unfold tau Row.size; ring]
    exact ⟨le_rfl, le_rfl, hFormal_step hd,cap⟩

theorem test_rep (i : ℤ) :
    Rep (k R.row) R.leftLimit (R.firstTest i) (R.liftedTest i) := by
  have a := proj_contained (R.mem (lab_mesh (i+22))) R.row
  have b := proj_width R.row
  obtain ⟨m, e⟩ := (R.phase_mod (i+22)).symm
  unfold W at b e
  unfold leftLimit firstTest liftedTest
  refine ⟨?_, ?_, m, ?_⟩
  · unfold x
    linarith only [a.1]
  · unfold x
    linarith only [a.2,b]
  · rwa [add_sub_add_right_eq_sub]

theorem test_step (B : C.BlockContext) (he : B.exitMark = .row R.idx R.hi R.marked) (hd : k R.row ≤ 20) (i : ℤ) :
    |R.liftedTest (i+1) - R.liftedTest i| ≤ 38 := by
  rw [liftedTest, liftedTest, add_sub_add_right_eq_sub,
    show i+1+22 = i+22+1 by omega]
  exact (B.exit_steps he hd _).trans (by linarith)

theorem test_decline (h : R.markSign = -1) (i : ℤ) :
    38 ≤ R.liftedTest i - R.liftedTest (i+22) := by
  rw [liftedTest, liftedTest, add_sub_add_right_eq_sub]
  linarith only [(R.phase_decline h (i+22)).1]

end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

/-- Both formal tests in a pair have the desired order change, even
when a different, legal comparison point witnesses the change. -/
def MovingPair (d : ℝ) (i : ℤ) (c : ℝ) : Prop :=
  B.FoldPair d (lab i) (lab (i+1)) c

private theorem interior_distance {i : ℤ} {s t : ℝ} (inside : B.LevelInside i)
    (hs : Mesh s) (ht : Mesh t) (l : lab i ≤ s) (a : s ≤ t) (u : t ≤ lab (i+1))
    (d : lab (i+1)-lab i ≤ 2) (m : Middle (lab i) (lab (i+1))) :
    |B.entMark.projection t-B.entMark.projection s| ≤ 50 := by
  have e := inside s hs l (a.trans u) d
  have f := inside t ht (l.trans a) u d
  rw [show B.entMark.projection t-B.entMark.projection s =
    B.entMark.liftAt t-B.entMark.liftAt s by linarith only [e,f]]
  rcases B.entrance with h|⟨j,hj,mark,h⟩
  · rw [h]
    change |C.w+t-(C.w+s)| ≤ 50
    rw [abs_le];constructor <;>linarith
  let R : C.RowMark := ⟨j,hj,mark⟩
  rw [h]
  have sm : 6 ≤ |s| ∧ |s| ≤ 42 ∧ 6 ≤ |t| ∧ |t| ≤ 42 := by
    unfold Middle at m
    rcases le_abs.mp m.1 with h|h
    · rw [abs_of_pos (by linarith : 0<s),abs_of_pos (by linarith : 0<t)]
      exact ⟨by linarith,by linarith [le_abs_self (lab (i+1))],by linarith,by linarith [le_abs_self (lab (i+1))]⟩
    rw [abs_of_neg (by linarith : s<0),abs_of_neg (by linarith : t<0)]
    rcases le_abs.mp m.2.2.1 with k|k <;>
      exact ⟨by linarith,by linarith [neg_le_abs (lab i)],by linarith,by linarith [neg_le_abs (lab i)]⟩
  change |R.V t-R.V s| ≤ 50
  linarith [R.substepV hs ht a (by linarith) (K:=84) (.inr ⟨le_rfl,sm⟩)]

private theorem flat_count {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (d : |B.entMark.projection t-B.entMark.projection s| ≤ 50)
    (e : B.FlatTest s t) :
    ((B.trackPath s).K:ℝ) = ((B.trackPath t).K:ℝ) := by
  obtain ⟨y,g,h,c⟩ := e
  have lo : C.testGap ≤ Qval-C.trialBudget := by unfold trialBudget testGap;linarith
  have a := B.count_greedy (B.track_spec hs) (B.backward_spec g.1) (fun j hj => lo.trans_lt (g.2 j hj))
  have b := B.count_greedy (B.track_spec ht) (B.backward_spec h.1) (fun j hj => lo.trans_lt (h.2 j hj))
  rw [B.track_start,B.backward_end] at a b
  have p := g.2 0 (Nat.zero_le _)
  have q := h.2 0 (Nat.zero_le _)
  rw [B.track_start] at p q
  rw [abs_le] at d
  have z : above (B.entMark.projection t) (B.runBlockBackward y 0) =
      above (B.entMark.projection s) (B.runBlockBackward y 0) := by
    unfold above Cuts.ind
    rcases lt_abs.mp p with j|j <;>rcases lt_abs.mp q with k|k <;>
      split <;>split <;>first | rfl | linarith [C.budget_le]
  change above (B.trackPath t).z y = above (B.trackPath s).z y at c
  linarith only [a,b,z,c]

theorem nojump_moving {d : ℝ} {i : ℤ} {c : ℝ} (hm : @GoodMarks C)
    (h : B.sheet (i+1) = B.sheet i) (inside : B.LevelInside i) (ha : B.MovingPair d i c) :
    I (B.Z (i+1)) c - I (B.Z i) c = B.Kt (i+1) - B.Kt i := by
  rcases ha.2.2 with ⟨y,P,Q,pl,ql,eq,hy,hy',e⟩|⟨v,hv,z,m,mid,g,j,e⟩
  · exact e.trans (B.turn_nojump_pair hm h hy hy' pl ql eq)
  have nc : i%44 ≠ 43 := by
    intro hc
    obtain ⟨a,b,_⟩ := lab_cut hc
    rw [a,b] at m
    norm_num at m
  have r := lab_next nc
  rw [abs_le] at m
  have u : lab i ≤ v ∧ v ≤ lab (i+1) := by
    rcases z with a|a
    · exact a
    constructor <;>linarith
  have p := B.interior_distance inside (lab_mesh i) hv le_rfl u.1 u.2 (by linarith) mid
  have q := B.interior_distance inside hv (lab_mesh (i+1)) u.1 u.2 le_rfl (by linarith) mid
  rw [abs_sub_comm] at q
  have eq := (B.flat_count (lab_mesh i) hv p g).trans (B.flat_count (lab_mesh (i+1)) hv q j).symm
  unfold Z Kt
  rw [e,eq,sub_self,sub_self]

def BothTests (R : C.RowMark) (i : ℤ) : Prop :=
  ∃ c, ((c = R.firstTest i ∧ Guard (B.Z (i+1)) (R.firstTest i) (R.firstTest (i+1))
    R.row.size (R.liftedTest i) (R.liftedTest (i+1))) ∨
    (c = R.firstTest (i+1) ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i+1))
    R.row.size (R.liftedTest i) (R.liftedTest (i+1)))) ∧
    B.MovingPair R.row.size i c ∧ B.MovingPair R.row.size i (c - R.row.size)

theorem exclude_row_given_tests (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (hf : ∀ i, OwnFar (B.Z i) (R.firstTest i) R.row.size R.leftLimit (k R.row))
    (hpair : ∀ i, B.BothTests R i) : False := by
  have hm : @GoodMarks C := all_good
  obtain ⟨i,hn,inside⟩ := B.clean_real hm
  have hs : R.markSign = -1 := by
    have e := B.exit_neg
    rw [hexit] at e
    exact e
  refine B.turn_half_contradiction hm (R.test_bounds hd) R.test_rep hf
    (R.test_decline hs i) (B.row_partner_gap hexit hd i) hn ?_
  intro m hm₀ hm₁
  obtain ⟨c,hc,a,b⟩ := hpair m
  have h := hn m hm₀ hm₁
  have ht := Turn.transport (R.test_bounds hd) (R.test_rep m) (R.test_rep (m+1))
    (B.Z_in m) (B.Z_in (m+1)) (hf m).ordinary (hf (m+1)).ordinary (R.test_step B hexit hd m) hc
    ⟨a.1, b.1⟩ ⟨a.2.1, b.2.1⟩
    (B.nojump_moving hm h (inside m hm₀ hm₁) a) (B.nojump_moving hm h (inside m hm₀ hm₁) b)
  linarith only [ht]

end BlockContext
end C95.TwoRefContext
