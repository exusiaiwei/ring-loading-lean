module

public import C95.TurnFoldExit
public import C95.Sec5_OddCycles
public import C95.TurnAlgebra
public import C95.TurnGap

/-!
Common tests at a row exit. The two formal thresholds give the
corrected count. A comparison walk may instead use a nearby boundary
or the opposite boundary, retaining the difference of indicators.
The path decomposition uses the adaptation of Jing Qian's Sec6_ExitInv
in TurnWalk. The folded continuations are in the TurnFold modules.
-/
@[expose] public section
noncomputable section
namespace C95.TwoRefContext
variable {C : TwoRefContext} {s t u x y L : ℝ}

private theorem fold_compare {i : ℕ} {a d : List Row} {p q z : ℝ}
    (he : C.body = a ++ d ++ C.body.drop i)
    (ha : Bridge a (C.w+t) p) (hd : Bridge d q x) (hc : C.FoldCost i t z L) :
    Qval-L < |p-q| + |x-z| := by
  obtain ⟨Y, K, ⟨r, w, v, b, h, hr, hw, hk⟩, hp⟩ := hc
  have eq : C.body = a ++ d ++ r ++ w := by
    rw [List.append_assoc (a ++ d), ← h]
    exact he
  have h' := C.splice_three_bridges eq ha hd hr.bridge hw
  linarith only [h', hk, hp]

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

/-- One label between the two targets allows different legal tests at
the two endpoints of the strip. The tests are used only on a level arc. -/
def Divided (R : C.RowMark) (t u : ℝ) : Prop :=
  ∃ v, Mesh v ∧ ((t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t)) ∧
    R.FoldBoundary t v ∧ R.FoldBoundary u v

/-- Equal terminal indicators at a legal test. -/
def FlatTest (t v : ℝ) : Prop :=
  ∃ y, B.TurnGap t y C.trialBudget ∧ B.TurnGap v y C.trialBudget ∧
    Turn.I (B.trackPath v).z y = Turn.I (B.trackPath t).z y

/-- The comparison across an edge may use a different test height.
The formal distances and both endpoint indicators are kept explicit. -/
def FoldPair (d t u x : ℝ) : Prop :=
  hFormal d < |(B.trackPath t).z - x| ∧ hFormal d < |(B.trackPath u).z - x| ∧
  ((∃ y P Q : ℝ, P ≤ C.trialBudget ∧ Q ≤ C.trialBudget ∧ P+Q ≤ 2*C.edgeBudget t u ∧
    B.TurnGap t y P ∧ B.TurnGap u y Q ∧
    Turn.I (B.trackPath u).z x - Turn.I (B.trackPath t).z x =
    Turn.I (B.trackPath u).z y - Turn.I (B.trackPath t).z y) ∨
  (∃ v, Mesh v ∧ ((t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t)) ∧ |t-u| ≤ 2 ∧ Middle t u ∧
    B.FlatTest t v ∧ B.FlatTest u v ∧ Turn.I (B.trackPath u).z x = Turn.I (B.trackPath t).z x))

private theorem fold_z_mem (ht : Mesh t) : InStrip (B.trackPath t).z :=
  (B.trackPath t).path (B.track_spec ht).1 |>.mem _ le_rfl

theorem formal_bound (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (b : Bool) (hc : C.FoldCost (R.idx+1) t x L) :
    Qval-L < |(B.trackPath t).z - (x - R.row.step b)| := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  have hf := ((B.trackPath t).path (B.track_spec ht).1).take B.blockRows.length le_rfl
  rw [List.take_length] at hf
  have ha := (B.track_prefix ht).append hf
  have hd := (Run.nil (B.fold_z_mem ht)).reach R.row b
  have eq : C.body = (C.body.take B.entVertex ++ B.blockRows) ++ ([] ++ [R.row]) ++
      C.body.drop (R.idx+1) := by
    have h := B.split_body
    rw [he, List.drop_eq_getElem_cons R.hi] at h
    simpa only [List.append_assoc, List.singleton_append, List.nil_append, RowMark.row] using h
  have h := fold_compare eq ha.bridge hd hc
  change Qval-L < |(B.trackPath t).z - (B.trackPath t).z| +
    |(B.trackPath t).z + R.row.step b - x| at h
  rw [sub_self, abs_zero, zero_add] at h
  rw [show (B.trackPath t).z - (x - R.row.step b) =
    (B.trackPath t).z + R.row.step b - x by ring]
  exact h

private theorem formal_far (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (b : Bool) (hc : C.FoldCost (R.idx+1) t x L) (hl : L ≤ Qval-hFormal R.row.size) :
    hFormal R.row.size < |(B.trackPath t).z - (x - R.row.step b)| := by
  linarith [B.formal_bound hexit ht b hc]

private theorem fold_backward (hy : InStrip y) {j : ℕ} (hj : j ≤ B.blockRows.length) :
    Strip (B.blockRows.drop j) (B.runBlockBackward y j) y := by
  have h := ((B.runBlockBackward y).path (B.backward_spec hy).1).drop j hj
  change Strip _ _ (B.runBlockBackward y).z at h
  rwa [B.backward_end] at h

private theorem folded_pre {P : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (hy : InStrip y) (hc : C.FoldCost R.idx t y P) :
    B.TurnGap t y P := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  refine ⟨hy, ?_⟩
  intro j hj
  have eq : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      B.blockRows.drop j ++ C.body.drop R.idx := by
    rw [List.append_assoc (C.body.take _), List.take_append_drop, ← he]
    exact B.split_body
  have hf := ((B.trackPath t).path (B.track_spec ht).1).take j hj
  have hg := B.fold_backward hy hj
  have h := fold_compare eq ((B.track_prefix ht).append hf).bridge hg.bridge hc
  rw [sub_self, abs_zero, add_zero] at h
  change Qval-P < |B.trackPath t j - B.runBlockBackward y j| at h
  change Qval-P < |B.trackPath t j - B.runBlockBackward y j|
  exact h

private theorem folded_post {P : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (b : Bool) (hy : InStrip y) (hc : C.FoldCost (R.idx+1) t x L)
    (hl : L + |y - (x - R.row.step b)| ≤ P) : B.TurnGap t y P := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  refine ⟨hy, ?_⟩
  intro j hj
  have hh : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      (B.blockRows.drop j ++ [R.row]) ++ C.body.drop (R.idx+1) := by
    have h := B.split_body
    rw [he, List.drop_eq_getElem_cons R.hi] at h
    rw [List.append_assoc (C.body.take _), ← List.append_assoc (B.blockRows.take j),
        List.take_append_drop]
    simpa only [List.append_assoc, List.singleton_append, RowMark.row] using h
  have hf := ((B.trackPath t).path (B.track_spec ht).1).take j hj
  have hg := B.fold_backward hy hj
  have h := fold_compare hh ((B.track_prefix ht).append hf).bridge (hg.reach R.row b) hc
  rw [show y + R.row.step b - x = y - (x - R.row.step b) by ring] at h
  change Qval-L < |B.trackPath t j - B.runBlockBackward y j| + |y - (x-R.row.step b)| at h
  change Qval-P < |B.trackPath t j - B.runBlockBackward y j|
  linarith only [h, hl]

private theorem fold_terminal {P : ℝ} (h : B.TurnGap t y P) : Qval-P < |(B.trackPath t).z-y| := by
  have he := h.2 B.blockRows.length le_rfl
  change Qval-P < |(B.trackPath t).z-(B.runBlockBackward y).z| at he
  rwa [B.backward_end] at he

private theorem fold_const {a b K : ℝ} (ha : InStrip a) (hb : InStrip b)
    (he : Hval-K ≤ |y|) (h : K < |a-y|) (h' : K < |b-y|) :
    Turn.I a y - Turn.I b y = 0 := by
  have hne : y ≤ -Hval+K ∨ Hval-K ≤ y := by
    rcases le_abs.mp he with h | h
    · exact .inr h
    · left; linarith
  unfold Turn.I
  rcases hne with hne|hne <;> split <;> split <;> first
    | exact sub_self _
    | rcases lt_abs.mp h with g|g <;> rcases lt_abs.mp h' with j|j <;>
        linarith [ha.bounds, hb.bounds]

private theorem equal_test {d : ℝ} (hf : hFormal d < |(B.trackPath t).z-x|)
    (hf' : hFormal d < |(B.trackPath u).z-x|)
    (gt : B.TurnGap t x (C.edgeBudget t u)) (gu : B.TurnGap u x (C.edgeBudget t u)) :
    B.FoldPair d t u x := by
  have ep := (C.edgeBudget_bounds t u).2
  exact ⟨hf,hf',.inl ⟨_,_,_,ep,ep,by linarith,gt,gu,rfl⟩⟩

private theorem folded_replace {d P Q : ℝ} (ht : Mesh t) (hu : Mesh u)
    (hf : hFormal d < |(B.trackPath t).z-x|) (hf' : hFormal d < |(B.trackPath u).z-x|)
    (hx : ¬ InStrip x) (ep : P ≤ C.trialBudget) (eq : Q ≤ C.trialBudget)
    (pq : P+Q ≤ 2*C.edgeBudget t u)
    (ne : Hval-Qval+P ≤ |y|) (ne' : Hval-Qval+Q ≤ |y|)
    (gt : B.TurnGap t y P) (gu : B.TurnGap u y Q) :
    B.FoldPair d t u x := by
  refine ⟨hf, hf', .inl ⟨y, P,Q,ep,eq,pq,gt,gu,?_⟩⟩
  have hx' : Hval-26 ≤ |x| := by unfold InStrip at hx; linarith
  have a : Hval-(Hval-|y|) ≤ |y| := by linarith
  rw [fold_const (B.fold_z_mem hu) (B.fold_z_mem ht) hx' (by linarith [hFormal_min d]) (by linarith [hFormal_min d]),
      fold_const (B.fold_z_mem hu) (B.fold_z_mem ht) a (by linarith [B.fold_terminal gu])
        (by linarith [B.fold_terminal gt])]

/-- Distance to a formal inverse input. This statement does not clip. -/
theorem turn_gap (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (hr : Qval ≤ rho (s - t)) (hdir : 0 ≤ s * (s - t)) (b : Bool) :
    hFormal R.row.size < |(B.trackPath t).z - (R.x s - R.row.step b)| := by
  have h : |s-t|=Qval := by
    rw [rho_eq_min (hs.1.dist ht.1),le_min_iff] at hr;linarith
  exact B.formal_far hexit ht b (R.fold_true_cost hd (B.exit_eighteen hexit) hs ht
    (by linarith) (.inl ⟨h.ge,by linarith⟩) hdir) le_rfl

private theorem flat_pre (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {t v : ℝ} (ht : Mesh t) (hv : Mesh v) (r : R.FoldBoundary t v) : B.FlatTest t v := by
  obtain ⟨y,hy,near,h,g⟩ := r
  have a := B.folded_pre hexit ht hy h
  have c := B.folded_pre hexit hv hy g
  exact ⟨y,a,c,sub_eq_zero.mp (fold_const (B.fold_z_mem hv) (B.fold_z_mem ht) (K:=Qval-C.trialBudget) (by linarith)
    (by linarith [C.budget_le,B.fold_terminal c]) (by linarith [C.budget_le,B.fold_terminal a]))⟩

private theorem fold_symm {d : ℝ} (h : B.FoldPair d t u x) : B.FoldPair d u t x := by
  obtain ⟨hp,hm,ho⟩ := h
  rcases ho with ⟨y,P,Q,ep,eq,pq,ht,hu,he⟩|⟨v,hv,mid,h2,m,a,b,e⟩
  case inr =>
    exact ⟨hm,hp,.inr ⟨v,hv,mid.symm,by rwa [abs_sub_comm],by unfold Middle at *;tauto,b,a,e.symm⟩⟩
  unfold FoldPair
  rw [C.edgeBudget_comm u t]
  refine ⟨hm, hp, .inl ⟨y,Q,P,eq,ep,by linarith,hu,ht,?_⟩⟩
  simpa only [neg_sub] using congrArg Neg.neg he

private theorem fold_ordinary_from (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t t' : ℝ} (ht : Mesh t) (hu : Mesh t') (hs : Mesh s)
    (heq : |s - t| = Qval) (he : |t' - t| ≤ 4)
    (hn : |s-t'| = Qval+2 ∨ tau R.row ≤ 11)
    (hf : ∀ b, ¬ InStrip (R.x s - R.row.step b) → (∃ P, P ≤ C.edgeBudget t t' ∧ R.FoldBoundary t t' P) ∨
        Divided R t t' ∧ |t-t'| ≤ 2 ∧ Middle t t') (b : Bool) :
    B.FoldPair R.row.size t t' (R.x s - R.row.step b) := by
  have hr : Qval-4 ≤ rho (s-t) := by rw [rho_eq_abs heq.le, heq]; linarith
  have hr' : Qval-4 ≤ rho (s-t') := by
    rw [rho_eq_min (hs.1.dist hu.1), le_min_iff]
    exact ⟨by linarith [abs_sub_le s t' t], by linarith [abs_sub_le s t t', abs_sub_comm t' t]⟩
  have dir' : 0 ≤ s*(s-t') := by
    rcases hs.1.cases with e | e
    · apply mul_nonneg (by linarith)
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
      rcases heq with h | h <;> linarith [abs_le.mp ht.1.2, abs_le.mp he]
    · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
      rcases heq with h | h <;> linarith [abs_le.mp ht.1.2, abs_le.mp he]
  have close : (Qval ≤ |s-t'| ∧ |s-t'| ≤ Qval+2) ∨ tau R.row ≤ 14 := by
    rcases hn with k|k
    · left;constructor <;>linarith
    exact .inr (by linarith)
  have ct := R.fold_true_cost hd (B.exit_eighteen hexit) hs ht hr (.inl (by constructor <;>linarith)) (fold_antipodes hs.1 ht.1 heq).2
  have cu := R.fold_true_cost hd (B.exit_eighteen hexit) hs hu hr' close dir'
  have ft := B.formal_far hexit ht b ct le_rfl
  have fu := B.formal_far hexit hu b cu le_rfl
  have legalCost (v : ℝ) (hv : Mesh v) (gv : Qval-4 ≤ rho (s-v)) (hsd : 0 ≤ s*(s-v))
      (given : C.FoldCost (R.idx+1) v (R.x s) (Qval-hFormal R.row.size)) :
      C.FoldCost (R.idx+1) v (R.x s) (C.edgeBudget t t') := by
    by_cases z : |t-t'| ≤ 2
    · exact C.fold_cost_weaken given (by rw [edgeBudget,ite_eq_left z];split <;>linarith [hFormal_min R.row.size,C.budget_ge])
    have tiny : tau R.row ≤ 11 := by
      rcases hn with l|l
      · rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval+2)] at l
        rw [abs_le] at he z
        rcases heq with e|e <;>rcases l with g|g <;>exfalso <;>apply z <;>constructor <;>linarith
      exact l
    apply R.fold_true_price (by linarith [C.budget_le,(C.edgeBudget_bounds t t').2]) hd hs hv _ hsd
    rw [rho_eq_min (hs.1.dist hv.1),le_min_iff] at gv
    exact ⟨11+C.r,by linarith [C.r_pos],by linarith,by constructor <;>linarith [C.f_add_r,(C.edgeBudget_bounds t t').1]⟩
  by_cases hx : InStrip (R.x s - R.row.step b)
  · exact B.equal_test ft fu (B.folded_post hexit ht b hx (legalCost _ ht hr (fold_antipodes hs.1 ht.1 heq).2 ct) (by simp))
      (B.folded_post hexit hu b hx (legalCost _ hu hr' dir' cu) (by simp))
  rcases hf b hx with ⟨P,ep,y,hy,hnear,cty,cuy⟩|⟨⟨v,hv,mid,h,g⟩,h2,mm⟩
  case inr =>
    have top : Hval-26 ≤ |R.x s-R.row.step b| := by unfold InStrip at hx;linarith
    exact ⟨ft,fu,.inr ⟨v,hv,mid,h2,mm,B.flat_pre hexit ht hv h,B.flat_pre hexit hu hv g,
      sub_eq_zero.mp (fold_const (B.fold_z_mem hu) (B.fold_z_mem ht) top
        (by linarith [hFormal_min R.row.size]) (by linarith [hFormal_min R.row.size]))⟩⟩
  have bound := ep.trans (C.edgeBudget_bounds t t').2
  exact B.folded_replace ht hu ft fu hx bound bound (by linarith) hnear hnear (B.folded_pre hexit ht hy cty)
    (B.folded_pre hexit hu hy cuy)

/-- At the last ordinary pair, a small input on the trial side
places the opposite long drop near the boundary. Its own legal
suffix then tests both small targets. -/
private theorem long_boundary (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {s t u : ℝ} (ht : |t| ≤ 4) (hu : |u| ≤ 4)
    (hs : |s|=Qval-2) (high : 14 < tau R.row) (lo : |R.input s| < 4) :
    R.FoldBoundary t u 20 := by
  have hh : Hval+14 < R.row.size := by unfold tau at high; linarith
  obtain ⟨pos,hl,_⟩ := B.exit_decrease8 (R:=R) hexit (by linarith)
  have ne : s ≠ large pos := by
    intro eq
    rw [eq] at lo
    have g := R.abs_excGap pos
    have e : |R.input (small pos)| ≤ Hval := R.mem (small_mesh pos)
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)),le_abs_self (R.excGap pos)]
  have hh' : s = large (!pos) := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval-2)] at hs
    rcases hs with rfl|rfl <;> cases pos <;> norm_num [large,Qval] at ne <;> norm_num [large,Qval]
  rw [hh'] at lo
  have sm' : |R.input (small pos)| < R.row.size-Qval+12 := by
    have h := C.opposite_bridge R.hi C.main_valid (R.controlled (large_mesh (!pos))) (R.controlled (small_mesh pos))
      (C.main_budget (small_mesh pos).1) (C.main_budget (large_mesh (!pos)).1)
      (by cases pos <;> norm_num [small,large,Qval])
    rw [show rho (small pos-large (!pos))=Qval by simpa using large_opposite (!pos),
      abs_sub_comm (R.input (large (!pos)))] at h
    change Qval-(6+2) < |(|R.input (small pos)-R.input (large (!pos))|-R.row.size)| at h
    have x := abs_sub_le (R.input (small pos)) (R.input (large (!pos))) 0
    rw [sub_zero,sub_zero] at x
    have z := abs_sub (R.input (small pos)) (R.input (large (!pos)))
    rcases lt_abs.mp h with v|v <;>linarith [show |R.input (small pos)| ≤ Hval from R.mem (small_mesh pos)]
  have src : ∃ a y, C.Suffix (R.idx+1) a y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos)+R.row.step pos-a| ≤ R.row.size := by
    rcases B.alternative8 hexit (by linarith) (!pos) with h|h
    · exfalso
      linarith [le_abs_self (R.excGap (!pos)),R.abs_excGap (!pos),abs_sub (R.input (small (!pos))) (R.input (large (!pos))),
        show |R.input (small (!pos))| ≤ Hval from R.mem (small_mesh (!pos))]
    exact R.extra_tracked8 (by linarith) pos hl h.1 (B.ent_inc _ h.2.2).1
  obtain ⟨a,y,hy,ho,hgap⟩ := src
  have hd' : R.row.size < Nval-Qval := by linarith [R.d_upper]
  have low : R.row.size+Qval-10 < R.excGap pos := by
    by_contra! h
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hgap hd'
  have near : Hval-26 ≤ |R.input (large pos)| := by
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)),
      le_abs_self (R.excGap pos),R.abs_excGap pos]
  obtain ⟨x,hx,hlo,ha⟩ := R.follow_large pos hl hy ho hgap hd'
  have cost (t : ℝ) (he : |t| ≤ 4) :
      C.FoldCost R.idx t (R.input (large pos)) 20 := by
    apply C.fold_cost_prepend R.hi (R.mem (large_mesh pos)) pos
    apply C.fold_cost_plain hx
    have hx' := hx.2.bounds
    have z := abs_le.mp he
    rw [C.phi_eq_min,le_min_iff]
    rcases ha with ha|ha
    · rw [abs_lt] at ha
      cases pos
      · simp only [large, Bool.false_eq_true,ite_false] at ha
        rw [abs_of_pos (show 0<t+x by linarith [C.r_lt])]
        constructor <;> linarith [C.f_lt,C.r_lt]
      simp only [large,ite_true] at ha
      rw [abs_of_neg (show t+x<0 by linarith [C.r_lt])]
      constructor <;> linarith [C.f_lt,C.r_lt]
    unfold Outer at ha
    cases pos
    · simp only [face, large, Bool.false_eq_true,ite_false] at ha hlo
      rcases lt_abs.mp ha with h|h
      · exfalso; linarith [C.f_lt]
      rw [abs_of_neg (show t+x<0 by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt,C.r_lt]
    simp only [face,large,ite_true] at ha hlo
    rcases lt_abs.mp ha with h|h
    · rw [abs_of_pos (show 0<t+x by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt,C.r_lt]
    exfalso; linarith [C.f_lt]
  exact ⟨_,R.mem (large_mesh pos),by linarith,cost t ht,cost u hu⟩


private def centralRisk (C : TwoRefContext) (x : ℝ) : Prop :=
  (-19 < x ∧ x < -17-C.r) ∨ (75-2*C.f < x ∧ x < 75-C.f)

private def reverseRisk (C : TwoRefContext) (x : ℝ) : Prop :=
  -71-C.f ≤ x ∧ x < -75+2*C.f

private def away (R : C.RowMark) (pos b : Bool) (S : ℝ) (risk : TwoRefContext → ℝ → Prop) : Prop :=
  ∀ y : ℝ, C.Suffix (R.idx+1) (foldOut R.row b) y → ¬risk C (S+face pos y)

private theorem central_witness (S : ℝ) (mag : 5 ≤ S ∧ S ≤ 42) :
    ∃ a : ℝ, Label a ∧ 24 ≤ S-a ∧ S-a ≤ 30 := by
  by_cases h : S ≤ 28
  · exact ⟨S-30, by unfold Label;rw [abs_of_nonpos (by linarith : S-30 ≤ 0)];constructor <;>linarith,
      by linarith,by linarith⟩
  exact ⟨S-24,by unfold Label;rw [abs_of_nonneg (by linarith : 0 ≤ S-24)];constructor <;>linarith,
    by linarith,by linarith⟩


private theorem twin_price (R : C.RowMark) (hi : 17 < tau R.row ∧ tau R.row ≤ 20)
    {a yp ym : ℝ} (ha : Mesh a)
    (hp : C.Suffix (R.idx+1) (foldOut R.row true) yp)
    (hm : C.Suffix (R.idx+1) (foldOut R.row false) ym)
    (e : 38 ≤ C.Phi (a+yp)) (f : 38 ≤ C.Phi (a+ym)) : False := by
  have p := (R.controlled ha).path
  have ap := e.trans_lt (C.splice (C.bridge_step R.hi p true) hp)
  have bp := e.trans_lt (C.splice (C.bridge_step R.hi p false) hp)
  have am := f.trans_lt (C.splice (C.bridge_step R.hi p true) hm)
  have bm := f.trans_lt (C.splice (C.bridge_step R.hi p false) hm)
  change 38 < |R.input a+R.row.step true-foldOut R.row true| at ap
  change 38 < |R.input a+R.row.step false-foldOut R.row true| at bp
  change 38 < |R.input a+R.row.step true-foldOut R.row false| at am
  change 38 < |R.input a+R.row.step false-foldOut R.row false| at bm
  have mem := p.2.bounds
  simp only [foldOut,foldEdge,Row.step_up,Row.step_down,ite_true,ite_false,
    Bool.false_eq_true,Bool.not_true,Bool.not_false] at ap bp am bm
  have u := hi.2
  unfold tau Row.size at u
  unfold tau Row.size at hi
  have upper : R.row.u+R.row.v-Hval ≤ 20 := u
  rcases lt_abs.mp ap with h|h <;>rcases lt_abs.mp bp with g|g <;>
    rcases lt_abs.mp am with i|i <;>rcases lt_abs.mp bm with j|j <;>linarith

private theorem face_mesh (pos : Bool) {a : ℝ} (h : Label a) : Mesh (face pos a) := by
  refine ⟨?_,trivial⟩
  rw [Label,face_abs]
  exact h

private theorem face_twice (pos : Bool) (a : ℝ) : face pos (face pos a) = a := by
  cases pos <;>simp [face]

private theorem prices (R : C.RowMark) (pos : Bool) (S : ℝ) (mag : 5 ≤ S ∧ S ≤ 42)
    (hi : 17 < tau R.row ∧ tau R.row ≤ 20) :
    (away R pos true S centralRisk ∨ away R pos false S centralRisk) ∧
    (away R pos true S reverseRisk ∨ away R pos false S reverseRisk) := by
  constructor
  · obtain ⟨a,h,l,u⟩ := central_witness S mag
    have cost (y : ℝ) (e : centralRisk C (S+face pos y)) : 38 ≤ C.Phi (face pos a+y) := by
      rw [C.phi_eq_min,←face_abs pos,face_add,face_twice,le_min_iff]
      rcases e with e|e
      · rw [abs_of_neg (by linarith [C.r_pos] : a+face pos y < 0)]
        constructor <;>linarith [C.f_lt,C.r_lt]
      rw [abs_of_pos (by linarith [C.f_lt] : 0<a+face pos y)]
      constructor <;>linarith [C.f_lt,C.r_lt]
    by_contra! no
    unfold away at no
    push Not at no
    obtain ⟨⟨p,hp,rp⟩,⟨m,hm,rm⟩⟩ := no
    exact twin_price R hi (face_mesh pos h) hp hm (cost p rp) (cost m rm)
  let a := min 44 (S+26)
  have mem : Label a := by unfold a Label;simp only [min_def];split <;>
    rw [abs_of_nonneg (by linarith)] <;>constructor <;>linarith
  have cost (y : ℝ) (hy : InStrip y) (e : reverseRisk C (S+face pos y)) :
      38 ≤ C.Phi (face pos a+y) := by
    rw [C.phi_eq_min,←face_abs pos,face_add,face_twice,le_min_iff]
    have strip := (face_strip pos hy).bounds
    unfold reverseRisk at e
    unfold a
    rcases le_total 44 (S+26) with k|k
    · rw [min_eq_left k,abs_of_neg (by linarith [C.f_lt] : 44+face pos y < 0)]
      constructor <;>linarith [C.f_lt,C.r_lt]
    rw [min_eq_right k,abs_of_neg (by linarith [C.f_lt] : S+26+face pos y < 0)]
    constructor <;>linarith [C.f_lt,C.r_lt]
  by_contra! no
  unfold away at no
  push Not at no
  obtain ⟨⟨p,hp,rp⟩,⟨m,hm,rm⟩⟩ := no
  exact twin_price R hi (face_mesh pos mem) hp hm (cost p hp.2 rp) (cost m hm.2 rm)

private theorem interval_price (C : TwoRefContext) {x a d l : ℝ} (hl : 0 ≤ l)
    (d₀ : 0 ≤ d) (d₂ : d ≤ 2) (ha : a < 17+C.f)
    (lo : -71-C.f+l ≤ x) (hi : x ≤ 113-C.f+d)
    (step : |x|-C.r < a ∨ Hval-C.f-|x| < a)
    (cent : a+d ≤ 19 ∨ ¬centralRisk C x)
    (rev : a ≤ 21-2*C.f+l ∨ ¬reverseRisk C x) :
    25 ≤ min (|x-46-d|-C.r) (Hval-C.f-|x-46-d|) := by
  have h := C.f_add_r
  have p := C.f_pos
  have q := C.f_lt
  rw [le_min_iff]
  rcases step with m|m
  · have b : -19<x ∧ x<19 := by constructor <;>linarith [neg_le_abs x,le_abs_self x]
    have low : -19-C.r+d ≤ x := by
      rcases cent with g|g
      · linarith [neg_le_abs x]
      by_contra! r
      exact g (.inl ⟨b.1,by linarith⟩)
    rw [abs_of_neg (by linarith : x-46-d<0)]
    constructor <;>linarith
  rcases le_total 0 x with j|j
  · rw [abs_of_nonneg j] at m
    have low : 71+C.r+d ≤ x := by
      rcases cent with g|g
      · linarith
      by_contra! r
      exact g (.inr ⟨by linarith,by linarith⟩)
    rw [abs_of_pos (by linarith : 0<x-46-d)]
    constructor <;>linarith
  rw [abs_of_nonpos j] at m
  rcases rev with g|g
  · exfalso;linarith
  exact (g ⟨by linarith,by linarith⟩).elim

private def displacement (R : C.RowMark) (s : ℝ) (b : Bool) :=
  |R.input s+R.row.step b-foldOut R.row b|

private theorem displacement_band (R : C.RowMark) {s : ℝ} (p : |R.input s| < tau R.row-17)
    (tuned : tau R.row ≤ 17+C.f/2) (b : Bool) :
    17 < displacement R s b ∧ displacement R s b < 17+C.f ∧
    (if b then foldOut R.row b ≤ R.input s+R.row.step b else
      R.input s+R.row.step b ≤ foldOut R.row b) ∧
    displacement R s b+displacement R s (!b)=2*tau R.row := by
  unfold displacement
  rw [abs_lt] at p
  unfold tau Row.size at p tuned ⊢
  have f := C.f_lt
  cases b <;>
    simp only [foldOut,foldEdge,Row.step_up,Row.step_down,ite_true,ite_false,
      Bool.false_eq_true,Bool.not_true,Bool.not_false]
  · rw [abs_of_neg (by linarith : R.input s + -R.row.u-(-Hval+R.row.v)<0),
        abs_of_pos (by linarith : 0<R.input s+R.row.v-(Hval+ -R.row.u))]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [abs_of_neg (by linarith : R.input s + -R.row.u-(-Hval+R.row.v)<0),
      abs_of_pos (by linarith : 0<R.input s+R.row.v-(Hval+ -R.row.u))]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem end_price (R : C.RowMark) (pos b : Bool) {s t S d l : ℝ} (hl : 0 ≤ l)
    (hs : Mesh s) (es : face pos s=S) (et : face pos t=S-46-d) (hd : 0 ≤ d ∧ d ≤ 2)
    (he : displacement R s b < 17+C.f)
    (cent : displacement R s b+d ≤ 19 ∨ away R pos b S centralRisk)
    (rev : displacement R s b ≤ 21-2*C.f+l ∨ away R pos b S reverseRisk)
    {y : ℝ} (hy : C.Suffix (R.idx+1) (foldOut R.row b) y)
    (lo : -71-C.f+l ≤ S+face pos y) (hi : S+face pos y ≤ 113-C.f+d) :
    C.FoldCost (R.idx+1) t (foldOut R.row b) C.trialBudget := by
  have m := C.splice (C.bridge_step R.hi (R.controlled hs).path b) hy
  change C.Phi (s+y) < displacement R s b at m
  rw [C.phi_eq_min,←face_abs pos,face_add,es,min_lt_iff] at m
  apply C.fold_cost_plain hy
  rw [C.phi_eq_min,←face_abs pos,face_add,et,show S-46-d+face pos y=S+face pos y-46-d by ring]
  have w := interval_price C hl hd.1 hd.2 he lo hi m (cent.imp_right (fun g => g y hy))
    (rev.imp_right (fun g => g y hy))
  unfold trialBudget
  linarith

private def upperRisk (C : TwoRefContext) (x : ℝ) : Prop :=
  113-C.f < x ∧ x < 109+2*C.f

private theorem high_prices (R : C.RowMark) (pos : Bool) (S : ℝ) (mag : 5 ≤ S ∧ S ≤ 42)
    (hi : 17 < tau R.row ∧ tau R.row ≤ 20) :
    away R pos true S upperRisk ∨ away R pos false S upperRisk := by
  let a := max (-44) (S-62)
  have mem : Label a := by unfold a Label;simp only [max_def];split <;>
    rw [abs_of_nonpos (by linarith)] <;>constructor <;>linarith
  have cost (y : ℝ) (hy : InStrip y) (e : upperRisk C (S+face pos y)) :
      38 ≤ C.Phi (face pos a+y) := by
    rw [C.phi_eq_min,←face_abs pos,face_add,face_twice,le_min_iff]
    have strip := (face_strip pos hy).bounds
    unfold upperRisk at e
    unfold a
    rcases le_total (-44) (S-62) with k|k
    · rw [max_eq_right k,abs_of_pos (by linarith [C.f_lt] : 0<S-62+face pos y)]
      constructor <;>linarith [C.f_lt,C.r_lt]
    rw [max_eq_left k,abs_of_pos (by linarith [C.f_lt] : 0< -44+face pos y)]
    constructor <;>linarith [C.f_lt,C.r_lt]
  by_contra! no
  unfold away at no
  push Not at no
  obtain ⟨⟨p,hp,rp⟩,⟨m,hm,rm⟩⟩ := no
  exact twin_price R hi (face_mesh pos mem) hp hm (cost p hp.2 rp) (cost m hm.2 rm)

private def awayEnds (R : C.RowMark) (pos b : Bool) (S : ℝ) : Prop :=
  away R pos b S reverseRisk ∧ away R pos b S upperRisk

private theorem cover_pair (R : C.RowMark) (pos b : Bool) {s t u S l h : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17+C.f/2)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (mag : 5 ≤ S ∧ S ≤ 42) (p : |R.input s| < tau R.row-17)
    (es : face pos s=S) (et : face pos t=S-46-l) (eu : face pos u=S-46-h)
    (hl : 0 ≤ l) (hh : h ≤ 2) (elh : l ≤ h)
    (cent : displacement R s b+h ≤ 19 ∨ away R pos b S centralRisk)
    (rev : displacement R s b ≤ 21-2*C.f+l ∨ awayEnds R pos b S) :
    R.FoldBoundary t u := by
  have hb := displacement_band R p tuned b
  have he := hb.2.1
  have f := C.f_lt
  have g := C.f_add_r
  have hz := R.fold_out_mem hd b
  have es' : |s| = S := by rw [←face_abs pos,es,abs_of_pos (by linarith : 0<S)]
  have finish (c : C.FoldCost (R.idx+1) t (foldOut R.row b) C.trialBudget)
      (c' : C.FoldCost (R.idx+1) u (foldOut R.row b) C.trialBudget) : R.FoldBoundary t u :=
    ⟨_,(fold_edge_mem b).1,by linarith [(fold_edge_mem b).2,C.budget_le],
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c,
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c'⟩
  have pay (y : ℝ) (hy : C.Suffix (R.idx+1) (foldOut R.row b) y)
      (low : -71-C.f+l ≤ S+face pos y) (high : S+face pos y ≤ 113-C.f+l) :
      R.FoldBoundary t u := by
    have r := rev.imp_right (fun a => a.1)
    exact finish
      (end_price R pos b hl hs es et ⟨hl,by linarith⟩ he (cent.imp_left (by intro e;linarith)) r hy low high)
      (end_price R pos b hl hs es eu ⟨by linarith,hh⟩ he cent r hy low (by linarith))
  rcases le_total (21-C.f+l) S with z|z
  · let M := max (21-C.f+l) (displacement R s b+C.f)
    have m : 21-C.f+l ≤ M := le_max_left _ _
    have m' : displacement R s b+C.f ≤ M := le_max_right _ _
    have a := C.A_bounds s
    have hp := (R.controlled hs).path
    have finish' (y : ℝ) (hy : C.Suffix (R.idx+1) (foldOut R.row b) y)
        (hc : C.gap C.n s y ≤ Nval-(|s|+C.A s-M)) : R.FoldBoundary t u := by
      apply pay y hy (by linarith [(face_strip pos hy.2).bounds])
      have hi : S+face pos y ≤ 92+M := by
        rw [gap,abs_le,es'] at hc
        cases pos
        · simp only [face,Bool.false_eq_true,ite_false] at es ⊢
          simp only [own,A,ite_eq_left (show 0<s by linarith)] at hc
          linarith
        simp only [face,ite_true] at es ⊢
        simp only [own,A,ite_eq_right (show ¬0<s by linarith)] at hc
        linarith
      rcases le_total (displacement R s b+C.f) (21-C.f+l) with r|r
      · rw [show M = _ from max_eq_left r] at hi
        linarith
      rw [show M = _ from max_eq_right r] at hi
      rcases rev with v|v
      · linarith
      by_contra! no
      exact v.2 y hy ⟨by linarith,by linarith⟩
    rcases C.fold_walk R.hi s hz (K:=|s|+C.A s-M) (by linarith) with
      hm|⟨y,hy,hu'⟩|⟨hg,hw,y,hy,hu'⟩
    · have e := C.fold_bridge (C.bridge_step R.hi hp b) hm
      change C.Phi (s+C.own s C.n) < displacement R s b+(|s|+C.A s-M) at e
      rw [C.phi_eq_min,C.own_end hs.1,min_lt_iff] at e
      rcases e with e|e <;>exfalso <;>linarith
    · exact finish' y hy hu'
    have hgap : C.gap R.idx s (R.input s) ≤ Hval+1 :=
      (abs_sub _ _).trans (by linarith [show |C.own s R.idx| ≤ Hval from (C.own s).mem _ R.hi.le])
    have band : -20 ≤ tau R.row ∧ tau R.row ≤ 44 := by
      have e := abs_le.mp hd
      constructor <;>linarith
    have e : |R.input s+R.row.step b-foldOut R.row b| ≤ 20 :=
      show displacement R s b ≤ 20 by linarith
    exact finish' y hy (C.fold_translated_sharp (M:=M) (by linarith) R.hi hs.1 hp b hz band
      (show tau R.row ≤ M-C.r by linarith) e hb.2.2.1
      (show C.gap R.idx s (R.input s)+displacement R s b ≤ Nval-(|s|+C.A s-M) by linarith)
      hg hw hu')
  let K := 21-C.f+l+C.A t-S
  have at' := C.A_bounds t
  have hk : 0 ≤ K ∧ K ≤ 25 := by unfold K;constructor <;>linarith [C.f_pos]
  have same : C.own u=C.own t ∧ C.A u=C.A t := by
    unfold own A
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at et eu
      simp only [ite_eq_right (show ¬0<t by linarith),ite_eq_right (show ¬0<u by linarith),and_self]
    simp only [face,ite_true] at et eu
    simp only [ite_eq_left (show 0<t by linarith),ite_eq_left (show 0<u by linarith),and_self]
  have price {v d : ℝ} (hv : Mesh v) (ev : face pos v = S-46-d) (dl : l ≤ d) (dh : d ≤ 2)
      (eq : C.A v = C.A t) : Qval-C.trialBudget+K ≤ C.Phi (v+C.own v C.n) := by
    rw [C.phi_eq_min,C.own_end hv.1,←face_abs pos,ev,abs_of_neg (by linarith : S-46-d<0),eq,le_min_iff]
    unfold trialBudget K
    constructor <;>linarith
  have pt := price ht et le_rfl (by linarith) rfl
  have pu := price hu eu elh hh same.2
  rw [same.1] at pu
  rcases C.fold_walk R.hi t hz (K:=K) (by linarith) with
    hm|⟨y,hy,e⟩|⟨hg,_⟩
  · exact finish ⟨_,_,hm,pt⟩ ⟨_,_,hm,pu⟩
  · apply pay y hy _ (by linarith [(face_strip pos hy.2).bounds])
    rw [gap,abs_le] at e
    unfold K at e
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at et ⊢
      simp only [own,A,ite_eq_right (show ¬0<t by linarith)] at e
      linarith
    simp only [face,ite_true] at et ⊢
    simp only [own,A,ite_eq_left (show 0<t by linarith)] at e
    linarith
  have near := (R.fold_ref_nearer hd b (t:=t) (by linarith)).1
  have hpath := (C.own t).drop R.idx R.hi.le
  exact ⟨_,hpath.start,by linarith [C.budget_le],C.fold_cost_plain hpath (by linarith),C.fold_cost_plain hpath (by linarith)⟩

/-- An anchor two units farther out. If it lies outside the test band,
one of its two true preimages is already a suitable boundary test. -/
private theorem double_true (R : C.RowMark) {a t u : ℝ} (hd : k R.row ≤ 20)
    (tuned : tau R.row ≤ 17+C.f/2)
    (ha : Mesh a) (ht : Mesh t) (hu : Mesh u)
    (dt : |a-t|=48) (du : |a-u|=50)
    (input : Hval-25 ≤ |R.input a| ∨
      (tau R.row < |R.input a| ∧ |R.input a| ≤ 27)) (hi : 17 < tau R.row) :
    R.FoldBoundary t u := by
  have trial : ∃ (y : ℝ) (b : Bool),
      InStrip y ∧ Hval-25 ≤ |y| ∧ y+R.row.step b = R.x a := by
    rcases input with h|⟨e,f⟩
    · exact ⟨_,_,R.mem ha,h,rfl⟩
    have cut := abs_le.mp ((p0_abs R.row).trans (max_le le_rfl (by linarith)))
    rcases lt_abs.mp e with l|l
    · refine ⟨R.input a-R.row.size,true,?_,?_,?_⟩
      · change |R.input a-R.row.size| ≤ Hval
        unfold tau at l hi tuned
        rw [abs_le]
        constructor <;>linarith [le_abs_self (R.input a)]
      · unfold tau at hi
        linarith [neg_le_abs (R.input a-R.row.size),le_abs_self (R.input a)]
      rw [RowMark.x,projVal,projBit,decide_eq_false (by linarith : ¬ R.input a < p0 R.row),
          Row.step_up,Row.step_down,Row.size]
      ring
    refine ⟨R.input a+R.row.size,false,?_,?_,?_⟩
    · change |R.input a+R.row.size| ≤ Hval
      unfold tau at l hi tuned
      rw [abs_le]
      constructor <;>linarith [neg_le_abs (R.input a)]
    · unfold tau at hi
      linarith [le_abs_self (R.input a+R.row.size),neg_le_abs (R.input a)]
    rw [RowMark.x,projVal,projBit,decide_eq_true (by linarith : R.input a < p0 R.row),
        Row.step_up,Row.step_down,Row.size]
    ring
  obtain ⟨y,b,hy,near,eq⟩ := trial
  have pay (v : ℝ) (hv : Mesh v) (d : 48 ≤ |a-v| ∧ |a-v| ≤ 50) :
      C.FoldCost R.idx v y C.trialBudget := by
    apply C.fold_cost_prepend R.hi hy b
    change C.FoldCost (R.idx+1) v (y+R.row.step b) _
    rw [eq]
    apply R.fold_true_price (by linarith [C.budget_le]) hd ha hv
    · refine ⟨18+C.r,by linarith [C.r_pos],by linarith [C.f_lt],?_⟩
      constructor <;>linarith [C.f_add_r,C.budget_ge]
    rcases ha.1.cases with g|g
    · apply mul_nonneg (by linarith)
      rcases le_abs.mp d.1 with m|m <;>linarith [abs_le.mp hv.1.2]
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    rcases le_abs.mp d.1 with m|m <;>linarith [abs_le.mp hv.1.2]
  exact ⟨y,hy,by linarith [C.budget_le],pay t ht (by constructor <;> linarith),
      pay u hu (by constructor <;> linarith)⟩

/-- On an inner half the near-zero input fixes the translate of the new
anchor unless the latter input itself lies in the boundary zone. -/
private theorem double_lift (R : C.RowMark) (pos : Bool) {s a S : ℝ}
    (hs : Mesh s) (ha : Mesh a)
    (es : face pos s = S) (ea : face pos a = S+2)
    (mag : 19 < S ∧ S < 21) (p : |R.input s| < tau R.row-17)
    (tuned : tau R.row ≤ 17+C.f/2) :
    Hval-25 ≤ |R.input a| ∨ |R.input a| ≤ 27 := by
  have e : 17 < tau R.row := by linarith [abs_nonneg (R.input s)]
  have kpos : k R.row = tau R.row := abs_of_pos (by linarith)
  have win : |R.V a-R.V s| ≤ 26 := by
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at es ea
      have a' : Window true a := ⟨Half.of_pos ha (by linarith),fun _ => by constructor <;>linarith⟩
      have s' : Window true s := ⟨Half.of_pos hs (by linarith),fun _ => by constructor <;>linarith⟩
      rw [R.V_pos a'.1,R.V_pos s'.1]
      have h := R.pivot_margin a'.1 s'.1 (by linarith) (by linarith) (by linarith)
      have v := R.paired s'
      norm_num [liftErr,loss] at v
      norm_num [Qval,abs_le] at h v ⊢; constructor <;>linarith [C.f_lt]
    simp only [face,ite_true] at es ea
    have a' : Window true (a+Qval) := ⟨Half.of_neg ha (by linarith),fun _ => by constructor <;>linarith⟩
    have s' : Window true (s+Qval) := ⟨Half.of_neg hs (by linarith),fun _ => by constructor <;>linarith⟩
    have va := R.V_neg a'.1
    have vs := R.V_neg s'.1
    rw [add_sub_cancel_right] at va vs
    rw [va,vs,sub_sub_sub_cancel_right]
    have h := R.pivot_margin s'.1 a'.1 (by linarith) (by linarith) (by linarith)
    have v := R.paired s'
    norm_num [liftErr,loss] at v
    norm_num [Qval,abs_le] at h v ⊢; constructor <;>linarith [C.f_lt]
  by_cases large : Hval-25 ≤ |R.input a|
  · exact .inl large
  have rad : R.radius=0 := by unfold RowMark.radius W;rw [kpos];unfold tau;ring
  have same (v : ℝ) : ModW (W R.row) (R.input v-R.row.u) (R.V v) := by
    obtain ⟨g,l,m,_⟩ := R.input_error v
    rw [rad,add_zero,abs_nonpos_iff,sub_eq_zero] at l
    rwa [l] at m
  have h := (same a).sub (same s)
  rw [sub_sub_sub_cancel_right] at h
  have f := h.unwrap win (by unfold W; rw [kpos];linarith [abs_sub (R.input a) (R.input s)])
  right
  linarith [abs_sub_abs_le_abs_sub (R.input a) (R.input s),C.f_lt]

/-- If the high suffix of one probe and the low suffix of the other
both occur, the high suffix pays the farther target. The low suffix
deflects the shifted anchor enough to pay the nearer target. -/
private theorem double_end (R : C.RowMark) (pos b : Bool) {s t u S : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17+C.f/2)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u) (mag : 19 < S ∧ S < 21)
    (p : |R.input s| < tau R.row-17) (es : face pos s=S)
    (et : face pos t=S-46-0) (eu : face pos u=S-46-2)
    (hi : ¬away R pos b S upperRisk) (lo : ¬away R pos (!b) S reverseRisk) :
    R.FoldBoundary t u := by
  unfold away at hi lo
  push Not at hi lo
  obtain ⟨y,hy,high⟩ := hi
  obtain ⟨z,hz,low⟩ := lo
  let a := face pos (S+2)
  have ha : Mesh a := face_mesh pos (by
    unfold Label
    rw [abs_of_pos (by linarith : 0<S+2)]
    constructor <;> linarith)
  have ea : face pos a = S+2 := face_twice _ _
  have da : |a|=S+2 := by rw [←face_abs pos,ea,abs_of_pos (by linarith : 0<S+2)]
  have dt : |a-t|=48 := by
    rw [← face_abs_sub pos,ea,et,abs_of_pos (by linarith : 0<S+2-(S-46-0))]
    ring
  have du : |a-u|=50 := by
    rw [← face_abs_sub pos,ea,eu,abs_of_pos (by linarith : 0<S+2-(S-46-2))]
    ring
  have htau : 17 < tau R.row := by linarith [abs_nonneg (R.input s)]
  rcases le_or_gt |R.input a| (tau R.row) with short|bad
  case inr =>
    have choice := (double_lift R pos hs ha es ea mag p tuned).imp_right (fun e => And.intro bad e)
    exact double_true R hd tuned ha ht hu dt du choice htau
  have cost : 19 < C.Phi (a+z) := by
    unfold reverseRisk at low
    rw [C.phi_eq_min,←face_abs pos,face_add,ea,abs_of_neg (by linarith [C.f_lt] : S+2+face pos z < 0),
      lt_min_iff]
    constructor <;> linarith [C.f_lt,C.r_lt]
  have hp := (R.controlled ha).path
  have cl := cost.trans (C.splice (C.bridge_step R.hi hp (!b)) hz)
  change 19 < |R.input a+R.row.step (!b)-foldOut R.row (!b)| at cl
  have pair : |R.input a+R.row.step b-foldOut R.row b| ≤ 17 ∧
      (if b then foldOut R.row b ≤ R.input a+R.row.step b else
        R.input a+R.row.step b ≤ foldOut R.row b) := by
    have e := C.f_lt
    unfold tau Row.size at tuned short
    rw [abs_le] at short
    cases b <;>
      simp only [foldOut,foldEdge,Row.step_up,Row.step_down,ite_true,ite_false,
        Bool.false_eq_true,Bool.not_true,Bool.not_false,abs_le] at cl ⊢ <;>
      rcases lt_abs.mp cl with h|h <;>refine ⟨⟨?_,?_⟩,?_⟩ <;>linarith
  have own : |C.own a R.idx| ≤ Hval := (C.own a).mem _ R.hi.le
  have gap : C.gap R.idx a (R.input a) ≤ Hval+20 :=
    (abs_sub _ _).trans (by linarith [C.f_lt])
  have near : C.FoldCost (R.idx+1) t (foldOut R.row b) C.trialBudget :=
    C.fold_cost_weaken (C.side_large (D:=17) (by norm_num) le_rfl R.hi ha.1 ht.1 (by rw [SidePrice,dt];constructor <;>linarith)
      hp b (R.fold_out_mem hd b) hd tuned pair.1
      (pair.1.trans (show 17 ≤ tau R.row from htau.le)) pair.2
      (by change C.gap R.idx a (R.input a)+|R.input a+R.row.step b-foldOut R.row b| ≤ _
          linarith [C.A_bounds a,C.budget_ge,C.f_lt,pair.1]) (by linarith) (.inl (by linarith))) (by unfold trialBudget;linarith)
  have far : C.FoldCost (R.idx+1) u (foldOut R.row b) C.trialBudget := by
    apply C.fold_cost_plain hy
    unfold upperRisk at high
    rw [C.phi_eq_min,←face_abs pos,face_add,eu,abs_of_pos (by linarith [C.f_lt] : 0<S-46-2+face pos y),
        le_min_iff]
    constructor <;>linarith [C.f_add_r,C.f_lt,C.budget_ge]
  exact ⟨_,(fold_edge_mem b).1,by linarith [(fold_edge_mem b).2,C.budget_le],
    C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) near,
    C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) far⟩

private theorem divide_direct {R : C.RowMark} {t u : ℝ} (ht : Mesh t) (z : R.FoldBoundary t u) :
    Divided R t u := by
  obtain ⟨y,hy,e,c,d⟩ := z
  exact ⟨t,ht,by rcases le_total t u with l|l
                 · exact .inl ⟨le_rfl,l⟩
                 exact .inr ⟨l,le_rfl⟩,
    ⟨y,hy,e,c,c⟩,⟨y,hy,e,d,c⟩⟩

private theorem divide_labels (R : C.RowMark) (pos : Bool) {s t u S : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17+C.f/2)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (mag : 5 ≤ S ∧ S ≤ 42) (p : |R.input s| < tau R.row-17)
    (es : face pos s=S) (et : face pos t=S-46-0) (eu : face pos u=S-46-2)
    (double : ∀ b, 19 < S ∧ S < 21 → ¬away R pos b S upperRisk →
        ¬away R pos (!b) S reverseRisk → R.FoldBoundary t u) :
    Divided R t u := by
  have hi : 17 < tau R.row ∧ tau R.row ≤ 20 := by constructor <;>linarith [abs_nonneg (R.input s),C.f_lt]
  obtain ⟨c,r⟩ := prices R pos S mag hi
  have j := high_prices R pos S mag hi
  have overlap (b : Bool) (a : ¬away R pos b S upperRisk)
      (d : ¬away R pos (!b) S reverseRisk) : Divided R t u := by
    apply divide_direct ht
    apply double b _ a d
    unfold away at a d
    push Not at a d
    obtain ⟨x,hx,ex⟩ := a
    obtain ⟨y,hy,ey⟩ := d
    unfold upperRisk at ex
    unfold reverseRisk at ey
    constructor <;>linarith [(face_strip pos hx.2).bounds,(face_strip pos hy.2).bounds,C.f_lt]
  by_cases w : ∃ b, awayEnds R pos b S
  case neg =>
    push Not at w
    rcases r with r|r
    · have m : ¬away R pos true S upperRisk := fun h => w true ⟨r,h⟩
      exact overlap true m (fun h => w false ⟨h,j.resolve_left m⟩)
    have m : ¬away R pos false S upperRisk := fun h => w false ⟨r,h⟩
    exact overlap false m (fun h => w true ⟨h,j.resolve_right m⟩)
  obtain ⟨b,hb⟩ := w
  by_cases bc : away R pos b S centralRisk
  · exact divide_direct ht (cover_pair R pos b hd tuned hs ht hu mag p es et eu
      le_rfl le_rfl (by norm_num) (.inr bc) (.inr hb))
  have c' : away R pos (!b) S centralRisk := by
    cases b
    · exact c.resolve_right bc
    exact c.resolve_left bc
  have e := displacement_band R p tuned b
  let m := 19-displacement R s b
  have dm : 0 ≤ m ∧ m ≤ 2 := by unfold m;constructor <;>linarith [e.1,e.2.1,C.f_lt]
  let v := face pos (S-46-m)
  have hv : Mesh v := face_mesh pos (by
    unfold Label
    rw [abs_of_neg (by linarith : S-46-m<0)]
    constructor <;>linarith)
  have ev : face pos v=S-46-m := face_twice _ _
  have inside : (t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t) := by
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at et eu ev
      right;constructor <;>linarith
    simp only [face,ite_true] at et eu ev
    left;constructor <;>linarith
  refine ⟨v,hv,inside,cover_pair R pos b hd tuned hs ht hv mag p es et ev
    le_rfl dm.2 dm.1 (.inl (by unfold m;linarith)) (.inr hb),?_⟩
  have r' : displacement R s (!b) ≤ 21-2*C.f+m := by
    unfold m;linarith [e.2.2.2,C.f_lt]
  obtain ⟨y,hy,near,a,d⟩ := cover_pair R pos (!b) hd tuned hs hv hu mag p es ev eu dm.1
    le_rfl dm.2 (.inr c') (.inl r')
  exact ⟨y,hy,near,d,a⟩

def TrialDivision (R : C.RowMark) : Prop :=
  ∀ {s t u : ℝ}, Mesh s → Mesh t → Mesh u → |s-t|=Qval → |s-u|=Qval+2 →
    4 ≤ |s| → |s| ≤ Qval-4 → |R.input s| < tau R.row-16 →
      R.FoldBoundary t u 20 ∨ (Middle t u ∧ (tau R.row-|R.input s| ≤ 17 ∨ Divided R t u))

private theorem fold_ordinary_pick (division : TrialDivision R) (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t t' : ℝ} (ht : Mesh t) (hu : Mesh t') (hs : Mesh s)
    (heq : |s - t| = Qval) (he : |t' - t| ≤ 2) (hs4 : 4 ≤ |s|)
    (hhi : |s| ≤ Qval-4 ∨ |s|=Qval-2) (hu' : |s-t'| = Qval+2) (b : Bool) :
    B.FoldPair R.row.size t t' (R.x s - R.row.step b) := by
  apply B.fold_ordinary_from hexit hd ht hu hs heq (by linarith) (.inl hu') _ b
  intro c hx
  have close : |t-t'| ≤ 2 := by rwa [abs_sub_comm]
  have pc : 20 ≤ C.edgeBudget t t' := by
    rw [edgeBudget,ite_eq_left close]
    split <;>linarith [C.budget_ge]
  by_cases h : 14 < tau R.row ∧ |R.input s|<4 ∧ |s|=Qval-2
  · have m := (fold_antipodes hs.1 ht.1 heq).1
    have tsmall : |t| ≤ 2 := by linarith
    have usmall : |t'| ≤ 4 := by
      have w := abs_sub_le t' t 0
      rw [sub_zero,sub_zero] at w
      linarith
    exact .inl ⟨_,pc,B.long_boundary hexit (by linarith) usmall h.2.2 h.1 h.2.1⟩
  have hh (e : 14 < tau R.row) (g : |R.input s| < 4) : |s| ≤ Qval-4 :=
    hhi.resolve_right (fun a => h ⟨e,g,a⟩)
  have cond : Qval ≤ |s-t'| ∧ |s-t'| ≤ Qval+2 := by rw [hu'];constructor <;>linarith
  by_cases disc : tau R.row-|R.input s| ≤ 16
  · exact .inl ⟨16+4,by linarith,R.fold_outside (D:=16) le_rfl (by norm_num) hd
      (B.exit_tuned hexit) disc hs ht hu heq cond hs4 hh c hx⟩
  have missing := hh (by linarith [abs_nonneg (R.input s)]) (by linarith [B.exit_eighteen hexit])
  rcases division hs ht hu heq hu' hs4 missing (by linarith) with f|⟨mid,f|f⟩
  · exact .inl ⟨_,pc,f⟩
  · have pe : 17+4 ≤ C.edgeBudget t t' := by
      rw [edgeBudget,ite_eq_left close,ite_eq_left mid];unfold trialBudget;linarith
    exact .inl ⟨_,pe,R.fold_outside (D:=17) (by norm_num) le_rfl hd
      (B.exit_tuned hexit) f hs ht hu heq cond hs4 hh c hx⟩
  exact .inr ⟨f,close,mid⟩

private theorem zero_projection {R : C.RowMark} (pos : Bool) (high : 11 < tau R.row)
    (hl : R.row.size < R.excGap pos) :
    R.x (large pos) = R.input (large pos)+R.row.step pos := by
  have ph : |p0 R.row| ≤ tau R.row := (p0_abs _).trans (max_le le_rfl (by linarith))
  have hsmall := (R.mem (small_mesh pos)).bounds
  have e : projBit R.row (R.input (large pos)) = pos := by
    unfold projBit
    unfold RowMark.excGap at hl
    rw [abs_le] at ph
    unfold tau at ph
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at hl
      exact decide_eq_false (by linarith)
    simp only [face,ite_true] at hl
    exact decide_eq_true (by linarith)
  rw [RowMark.x,projVal,e]

theorem extreme_price (hexit : B.exitMark = .row R.idx R.hi R.marked) (pos : Bool)
    (hh : 16 < tau R.row) (p : 50 ≤ face pos (R.input (large pos)))
    {t : ℝ} (ht : |t|=2) : C.FoldCost (R.idx+1) t (R.x (large pos)) 12 := by
  have high : Hval+16 < R.row.size := by unfold tau at hh;linarith
  have hl : R.row.size < R.excGap pos := by
    by_contra! h
    obtain ⟨q,hq,_⟩ := B.exit_decrease hexit high
    have ne : q ≠ pos := by rintro rfl;linarith
    have same : q=(!pos) := by cases pos <;>cases q <;> first |rfl |contradiction
    subst q
    obtain ⟨a,y,hy,ho,hgap,hd'⟩ := B.extra_strip hexit high (!pos) hq
    have v : R.row.size+Qval-10 < R.excGap (!pos) := by
      by_contra! k
      exact R.no_large_decrease (!pos) hq (by linarith [C.f_lt]) hy ho hgap hd'
    have sep := (R.anti_exit high (!pos)).1
    rw [Bool.not_not] at sep
    have b := (R.mem (small_mesh (!pos))).bounds
    have c := (R.mem (large_mesh (!pos))).bounds
    have d := (R.mem (large_mesh pos)).bounds
    unfold RowMark.excGap at v
    cases pos <;>simp only [Bool.not_true,Bool.not_false,face,ite_true,ite_false,Bool.false_eq_true] at * <;>
      rcases lt_abs.mp sep with q|q <;>linarith
  obtain ⟨a,y,hy,ho,hgap,hd'⟩ := B.extra_strip hexit high pos hl
  obtain ⟨x,hx,hlo,ha⟩ := R.follow_large pos hl hy ho hgap hd'
  have eq := zero_projection pos (by linarith : 11 < tau R.row) hl
  rw [eq]
  apply C.fold_cost_plain hx
  have hz := hx.2.bounds
  have h := abs_le.mp ht.le
  rw [C.phi_eq_min,le_min_iff]
  rcases ha with ha|ha
  · rw [abs_lt] at ha
    cases pos
    · simp only [large,Bool.false_eq_true,ite_false] at ha
      rw [abs_of_pos (by linarith [C.r_lt] : 0<t+x)]
      constructor <;>linarith [C.f_lt,C.r_lt]
    simp only [large,ite_true] at ha
    rw [abs_of_neg (by linarith [C.r_lt] : t+x<0)]
    constructor <;>linarith [C.f_lt,C.r_lt]
  unfold Outer at ha
  cases pos
  · simp only [face,large,Bool.false_eq_true,ite_false] at ha hlo
    have m : x < -Qval := by rcases lt_abs.mp ha with h|h <;>linarith [C.f_lt]
    rw [abs_of_neg (by linarith : t+x<0)]
    constructor <;>linarith [C.f_lt,C.r_lt]
  simp only [face,large,ite_true] at ha hlo
  have m : Qval < x := by rcases lt_abs.mp ha with h|h <;>linarith [C.f_lt]
  rw [abs_of_pos (by linarith : 0<t+x)]
  constructor <;>linarith [C.f_lt,C.r_lt]



private theorem two_drops {R : C.RowMark} (pos : Bool) (high : 11 < tau R.row)
    (h : R.row.size < R.excGap pos) (g : R.row.size < R.excGap (!pos)) :
    R.TurnRecovers (large pos) ∨ R.TurnRecovers (large (!pos)) := by
  by_contra! bad
  have a := zero_projection pos high h
  have b := zero_projection (!pos) high g
  have s := (R.mem (small_mesh pos)).bounds
  have t := (R.mem (small_mesh (!pos))).bounds
  unfold RowMark.excGap at h g
  cases pos
  · have x := (R.failed_neg (large_mesh false) (by norm_num [large,Qval]) bad.1).2.1
    have y := (R.failed_pos (large_mesh true) (by norm_num [large,Qval]) bad.2).2.1
    simp only [Bool.not_false,face,ite_true,Bool.false_eq_true,ite_false,Row.step_down,Row.step_up,tau,Row.size] at *
    linarith
  have x := (R.failed_pos (large_mesh true) (by norm_num [large,Qval]) bad.1).2.1
  have y := (R.failed_neg (large_mesh false) (by norm_num [large,Qval]) bad.2).2.1
  simp only [Bool.not_true,face,ite_true,Bool.false_eq_true,ite_false,Row.step_down,Row.step_up,tau,Row.size] at *
  linarith

private theorem zero_source (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (high : 11 < tau R.row) :
    ∃ pos, R.row.size < R.excGap pos ∧ ∃ x,
      C.Suffix (R.idx+1) (R.x (large pos)) x ∧
      -Qval-8 ≤ face pos x ∧ (|large pos+x| < C.r ∨ C.Outer (large pos) x) := by
  have hh : Hval + 8 < R.row.size := by unfold tau at high;linarith
  have recovered (q : Bool) (hc : R.TurnRecovers (large q)) : ∃ x,
      C.Suffix (R.idx+1) (R.x (large q)) x ∧ -Qval-8 ≤ face q x ∧
      (|large q+x| < C.r ∨ C.Outer (large q) x) := by
    obtain ⟨x,hx,ctl⟩ := hc
    have hp := R.prefix_x (large_mesh q)
    have run : Strip C.body (C.w+large q) x := by simpa using hp.append hx
    have hb := C.main_budget (large_mesh q).1
    have ha := C.accurate_end (large_mesh q).1 run ctl hb.1 hb.2
    refine ⟨x,hx,?_,C.endpoint_alternative run⟩
    rcases ha with ha|ha
    · rw [← face_abs q,face_add,face_large,abs_le] at ha
      linarith
    cases q <;>norm_num [sgn,large,Qval,Hval,face,abs_le] at ha ⊢ <;>linarith
  obtain ⟨pos,hl,_⟩ := B.exit_decrease8 hexit hh
  rcases B.alternative8 hexit hh (!pos) with h|h
  · rcases two_drops pos high hl h.1 with recov|recov
    · exact ⟨pos,hl,recovered pos recov⟩
    exact ⟨!pos,h.1,recovered (!pos) recov⟩
  obtain ⟨s,y,hy,ho,hg⟩ := R.extra_tracked8 hh pos hl h.1 (B.ent_inc _ h.2.2).1
  obtain ⟨x,hx,hlo,ha⟩ := R.follow_large pos hl hy ho hg (by linarith [R.d_upper])
  exact ⟨pos,hl,x,by rw [zero_projection pos high hl];exact hx,by linarith [C.f_lt],ha⟩

/-- Above the short-exit threshold, use the very large label at the decreasing exception.
Both of its formal inverses are legal, and the extra outer endpoint gives a
strong terminal margin in both directions. -/
private theorem zero_long (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (_hd : k R.row ≤ 20) (high : 11 < tau R.row) :
    ∃ y : ℝ, (y = 44 ∨ y = -44) ∧ ∀ b : Bool, B.FoldPair R.row.size (-2) 2 (R.x y - R.row.step b) := by
  obtain ⟨pos,hl,x,hx,hlo,ha⟩ := B.zero_source hexit high
  have projected := zero_projection pos high hl
  have hsmall := (R.mem (small_mesh pos)).bounds
  have hlarge := (R.mem (large_mesh pos)).bounds
  have leg (b : Bool) : InStrip (R.x (large pos)-R.row.step b) := by
    rw [projected, InStrip, abs_le]
    unfold RowMark.excGap at hl
    unfold Row.size at hl
    cases pos <;> cases b <;>
      simp only [face,Bool.false_eq_true,ite_false,ite_true,Row.step_up,Row.step_down] at hl ⊢ <;>
      constructor <;> linarith [R.row.hu,R.row.hv]
  have cost (t : ℝ) (he : |t| ≤ 2) :
      C.FoldCost (R.idx+1) t (R.x (large pos)) 16 := by
    apply C.fold_cost_plain hx
    have hx' := hx.2.bounds
    have z := abs_le.mp he
    rw [C.phi_eq_min,le_min_iff]
    rcases ha with ha|ha
    · rw [abs_lt] at ha
      cases pos
      · simp only [large, Bool.false_eq_true,ite_false] at ha
        rw [abs_of_pos (show 0<t+x by linarith [C.r_lt])]
        constructor <;> linarith [C.f_lt,C.r_lt]
      simp only [large,ite_true] at ha
      rw [abs_of_neg (show t+x<0 by linarith [C.r_lt])]
      constructor <;> linarith [C.f_lt,C.r_lt]
    unfold Outer at ha
    cases pos
    · simp only [face, large, Bool.false_eq_true,ite_false] at ha hlo
      rcases lt_abs.mp ha with h|h
      · exfalso; linarith [C.f_lt]
      rw [abs_of_neg (show t+x<0 by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt,C.r_lt]
    simp only [face,large,ite_true] at ha hlo
    rcases lt_abs.mp ha with h|h
    · rw [abs_of_pos (show 0<t+x by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt,C.r_lt]
    exfalso; linarith [C.f_lt]
  refine ⟨large pos,by cases pos <;> norm_num [large,Qval],?_⟩
  intro b
  have ht : Mesh (-2) := small_mesh false
  have hu : Mesh 2 := small_mesh true
  have a := cost (-2) (by norm_num)
  have c := cost 2 (by norm_num)
  exact B.equal_test (B.formal_far hexit ht b a (by linarith [hFormal_max R.row.size]))
    (B.formal_far hexit hu b c (by linarith [hFormal_max R.row.size]))
    (B.folded_post hexit ht b (leg b) a (by norm_num [edgeBudget]))
    (B.folded_post hexit hu b (leg b) c (by norm_num [edgeBudget]))

/-- Ordinary steps have length two. At zero the two extreme
labels either give a short displacement or share a boundary test. -/
theorem turn_gap_ordinary (division : TrialDivision R) (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s s' t t' : ℝ} (ht : Mesh t) (hu : Mesh t')
    (hs : Mesh s) (hs' : Mesh s') (heq : |s-t| = Qval) (heq' : |s'-t'| = Qval)
    (hi : |s| ≤ Qval-4 ∨ |s|=Qval-2) (hj : |s'| ≤ Qval-4 ∨ |s'|=Qval-2)
    (he : (t+2 ≤ t' ∧ t' ≤ t+2) ∨ (t = -2 ∧ t' = 2)) :
    ∃ y, (y = s ∨ y = s') ∧ ∀ b : Bool, B.FoldPair R.row.size t t' (R.x y - R.row.step b) := by
  rcases he with he|⟨rfl,rfl⟩
  · have d : |t'-t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have d' : |t-t'| ≤ 2 := by rw [abs_sub_comm]; exact d
    have a := (fold_antipodes hs.1 ht.1 heq).1
    have a' := (fold_antipodes hs'.1 hu.1 heq').1
    have tm := abs_le.mp ht.1.2
    have tm' := abs_le.mp hu.1.2
    have sm := abs_le.mp hs.1.2
    have sm' := abs_le.mp hs'.1.2
    rcases ht.1.cases with h|h
    · have g : 4 ≤ t' := by linarith
      rw [abs_of_pos (by linarith : 0<t)] at a
      have e : |s-t'| = Qval+2 := by
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
        rw [abs_of_neg (by rcases heq with r|r <;>linarith : s-t'<0)]
        rcases heq with r|r <;>linarith
      exact ⟨_,.inl rfl,B.fold_ordinary_pick division hexit hd ht hu hs heq d (by linarith) hi e⟩
    · have g : t' ≤ -2 := by rcases hu.1.cases with w|w <;>linarith
      rw [abs_of_neg (by linarith : t'<0)] at a'
      have e : |s'-t| = Qval+2 := by
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq'
        rw [abs_of_pos (by rcases heq' with r|r <;>linarith : 0<s'-t)]
        rcases heq' with r|r <;>linarith
      exact ⟨_,.inr rfl,fun b => B.fold_symm (B.fold_ordinary_pick division hexit hd hu ht hs'
        heq' d' (by linarith) hj e b)⟩
  have p : s = 44 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
    rcases heq with e|e <;> linarith [abs_le.mp hs.1.2]
  have m : s' = -44 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq'
    rcases heq' with e|e <;> linarith [abs_le.mp hs'.1.2]
  subst s s'
  rcases le_or_gt (tau R.row) (11) with hd'|hd'
  case inr => exact B.zero_long hexit hd hd'
  by_cases hp : 4 ≤ |R.input 44|
  · exact ⟨_,.inl rfl,B.fold_ordinary_from hexit hd ht hu hs heq (by norm_num) (.inr hd')
      (fun c hc => by left;refine ⟨17,by norm_num [edgeBudget],?_⟩; exact R.zero_big hd hd' hs (by norm_num) hp c hc)⟩
  by_cases hm : 4 ≤ |R.input (-44)|
  · refine ⟨_,.inr rfl,fun b => B.fold_symm (B.fold_ordinary_from hexit hd hu ht hs'
      heq' (by norm_num) (.inr hd') ?_ b)⟩
    intro c hc
    left
    refine ⟨17,by norm_num [edgeBudget],?_⟩
    obtain ⟨y,hy,hb,ft,fu⟩ := R.zero_big hd hd' hs' (by norm_num) hm c hc
    exact ⟨y,hy,hb,fu,ft⟩
  exact ⟨_,.inl rfl,B.fold_ordinary_from hexit hd ht hu hs heq (by norm_num) (.inr hd')
    (fun b hx => by left;refine ⟨17,by norm_num [edgeBudget],?_⟩; exact R.fold_zero hd hd' (R.fold_nonneg hd hs b hx) (by linarith) (by linarith))⟩

end BlockContext

/-! ## The edge passing from 44 to -44

The other cuts use a single projected suffix. Here both directions are
needed, so when both small labels are outer we change continuations at
a vertex at which their common-greedy paths are within eight units.
-/

private theorem near_before_extremes {rs : List Row} {x y D : ℝ}
    (hs : ∀ a ∈ rs, a.size ≤ Nval) (h0 : |x - y| < Nval - D)
    (he : Nval - D < |(Walk.forward rs x).z - (Walk.forward rs y).z|) :
    ∃ j ≤ rs.length, |Walk.forward rs x j - Walk.forward rs y j| ≤ D := by
  by_contra! hn
  have upper (j : ℕ) (hj : j ≤ rs.length) :
      |Walk.forward rs x j - Walk.forward rs y j| < Nval - D := by
    induction j with
    | zero => rwa [Walk.forward_start, Walk.forward_start]
    | succ j ih =>
      rw [(Walk.forward rs x).step j hj, (Walk.forward rs y).step j hj,
          Walk.forward_bit _ j hj, Walk.forward_bit _ j hj]
      exact joint_step_bound (hs _ (List.getElem_mem hj)) (Walk.greedy_mono _)
        (hn j (Nat.le_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))
  exact (upper rs.length le_rfl).not_ge he.le

namespace RowMark
variable (R : C.RowMark)

private theorem cut_tails (hd : k R.row ≤ 20) :
    ∃ s : ℝ, (s = -2 ∨ s = 2) ∧ Mesh s ∧ C.FoldCost (R.idx+1) 44 (R.x s) (8+C.f) ∧
      C.FoldCost (R.idx+1) (-44) (R.x s) 8 := by
  have hp : Mesh 2 := Half.left.mesh
  have hm : Mesh (-2) := by
    refine ⟨by norm_num [Label, Qval], ?_⟩
    simpa using OnMesh.int (-2)
  let rs := C.body.drop (R.idx + 1)
  let F := Walk.forward rs (R.x 2)
  let G := Walk.forward rs (R.x (-2))
  have hs (a : Row) (ha : a ∈ rs) : a.size ≤ Nval :=
    (C.normalized.sizes a (List.mem_append_left _ (List.mem_of_mem_drop ha))).2
  have hf : F.Legal := (Walk.forward_spec hs (R.prefix_x hp).2).1
  have hg : G.Legal := (Walk.forward_spec hs (R.prefix_x hm).2).1
  have fs : F 0 = R.x 2 := Walk.forward_start _ _
  have gs : G 0 = R.x (-2) := Walk.forward_start _ _
  have fwhole : C.Suffix (R.idx + 1) (R.x 2) F.z := by
    have h := (F.path hf).drop 0 (Nat.zero_le _)
    change Strip (rs.drop 0) (F 0) F.z at h
    rw [List.drop_zero, fs] at h
    exact h
  have gwhole : C.Suffix (R.idx + 1) (R.x (-2)) G.z := by
    have h := (G.path hg).drop 0 (Nat.zero_le _)
    change Strip (rs.drop 0) (G 0) G.z at h
    rw [List.drop_zero, gs] at h
    exact h
  have cent {y : ℝ} (hy : |y| ≤ 4) :
      Qval - (8+C.f) ≤ C.Phi (44 + y) ∧ Qval - 8 ≤ C.Phi (-44 + y) := by
    have fp := C.f_pos
    have hb := abs_le.mp hy
    rw [C.phi_eq_min, C.phi_eq_min, abs_of_pos (show 0 < 44 + y by linarith),
        abs_of_neg (show -44 + y < 0 by linarith)]
    constructor <;> apply le_min <;> linarith [C.r_lt, C.f_lt]
  have hfend := C.endpoint_alternative (s := 2) (y := F.z)
    (by simpa using (R.prefix_x hp).append fwhole)
  have hgend := C.endpoint_alternative (s := -2) (y := G.z)
    (by simpa using (R.prefix_x hm).append gwhole)
  rcases hfend with h | hF
  · have hh := cent (y := F.z) (by
      rw [abs_le]
      constructor <;> linarith [abs_lt.mp h, C.r_lt])
    exact ⟨2, Or.inr rfl, hp, C.fold_cost_plain fwhole hh.1, C.fold_cost_plain fwhole hh.2⟩
  rcases hgend with h | hG
  · have hh := cent (y := G.z) (by
      rw [abs_le]
      constructor <;> linarith [abs_lt.mp h, C.r_lt])
    exact ⟨-2, Or.inl rfl, hm, C.fold_cost_plain gwhole hh.1, C.fold_cost_plain gwhole hh.2⟩
  have ftop : Hval - 4 < F.z := by
    rcases lt_abs.mp hF with h | h <;> linarith [fwhole.2.bounds, C.f_lt]
  have gbot : G.z < -Hval + 4 := by
    rcases lt_abs.mp hG with h | h <;> linarith [gwhole.2.bounds, C.f_lt]
  -- Keep the actual deficit of the negative endpoint in the meeting bound.
  have gsharp : G.z < -Hval+2+C.f := by
    rcases lt_abs.mp hG with h | h <;> linarith [gwhole.2.bounds, C.f_lt]
  let D := 4+Hval+G.z
  have hD : D ≤ 8 := by unfold D; linarith
  have h0 : |R.x 2 - R.x (-2)| < Nval - D := by
    have h := R.distance hp hm
    unfold W at h
    linarith
  have hfinal : Nval - D < |F.z - G.z| := by
    unfold D
    linarith [le_abs_self (F.z - G.z)]
  obtain ⟨j, hj, hnear⟩ := near_before_extremes hs h0 hfinal
  have hf' : Strip (rs.take j) (R.x 2) (F j) := by
    rw [← fs]
    exact (F.path hf).take j hj
  have hg' : Strip (rs.drop j) (G j) G.z := (G.path hg).drop j hj
  refine ⟨2, Or.inr rfl, hp, ⟨_, D, ⟨_, _, _, _, (List.take_append_drop j rs).symm, hf', hg', hnear⟩, ?_⟩,
    C.fold_cost_plain fwhole ?_⟩
  · rw [C.phi_eq_min, abs_of_neg (show 44 + G.z < 0 by linarith)]
    unfold D
    apply le_min <;> linarith [gwhole.2.bounds, C.f_lt, C.r_lt, C.f_add_r]
  · rw [C.phi_eq_min, abs_of_pos (show 0 < -44 + F.z by linarith)]
    apply le_min <;> linarith [fwhole.2.bounds, C.f_lt, C.r_lt,C.f_pos]

end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}


/-- Follow an arbitrary suffix until its translate can be reached with a
single jump, or finish in the strip without entering the far band. -/
private theorem cut_follow {i : ℕ} {p z y D : ℝ} (hi : i ≤ C.n)
    (hp : InStrip p) (hz : C.Suffix i z y) (hu : |p-z| < Nval-D) :
    C.FoldRoute i p y D ∨ ∃ x, C.Suffix i p x ∧ |x-y| < Nval-D := by
  induction hi using Nat.decreasingInduction generalizing p z with
  | self =>
    unfold Suffix n at hz ⊢
    rw [List.drop_length] at hz ⊢
    exact .inr ⟨p,.nil hp,by rwa [← (show z=y from hz.1)]⟩
  | of_succ i hi ih =>
    rcases le_or_gt |p-z| D with h|h
    · exact .inl ⟨[],_,p,z,rfl,.nil hp,hz,h⟩
    unfold Suffix at hz
    rw [List.drop_eq_getElem_cons hi] at hz
    obtain ⟨hz,c,hc⟩ := run_cons.mp hz
    obtain ⟨b,hb,_,hd⟩ := follow_other_step (C.size_bounds i hi).2 hp hz
      (show C.body[i].Legal z c from hc.start) h hu
    rcases ih hb hc hd with g|⟨x,hx,g⟩
    · exact .inl (C.fold_prepend hi hp b g)
    exact .inr ⟨x,by unfold Suffix;rw [List.drop_eq_getElem_cons hi];exact .cons hp b hx,g⟩

/-- The small label of a long decrease and both its inverse images
already lie on the correct side of the strip. -/
private theorem cut_inverse (pos : Bool) {R : C.RowMark} (high : 8 < tau R.row)
    (hl : R.row.size < R.excGap pos) :
    R.x (small pos) = R.input (small pos) + R.row.step (!pos) ∧
    ∀ b : Bool, InStrip (R.x (small pos)-R.row.step b) := by
  have ph : |p0 R.row| ≤ tau R.row := (p0_abs _).trans (max_le le_rfl (by linarith))
  have hsmall := (R.mem (small_mesh pos)).bounds
  have hlarge := (R.mem (large_mesh pos)).bounds
  unfold RowMark.excGap at hl
  rw [abs_le] at ph
  unfold tau at ph
  have e : projBit R.row (R.input (small pos)) = (!pos) := by
    unfold projBit
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at hl
      exact decide_eq_true (by linarith)
    simp only [face,ite_true] at hl
    exact decide_eq_false (by linarith)
  rw [RowMark.x,projVal,e]
  refine ⟨rfl,fun b => ?_⟩
  rw [InStrip, abs_le]
  unfold Row.size at hl
  cases pos <;> cases b <;>
    simp only [Bool.not_true,Bool.not_false,face,Bool.false_eq_true,ite_false,ite_true,Row.step_up,Row.step_down] at hl ⊢ <;>
    constructor <;>linarith [R.row.hu,R.row.hv]

/-- On a single long drop, follow the true outer suffix of the other
small label. The switching radius keeps its actual terminal deficit. -/
private theorem long_cut {R : C.RowMark} (pos : Bool) (high : 8 < tau R.row)
    (hl : R.row.size < R.excGap pos) {z y : ℝ}
    (hy : C.Suffix (R.idx+1) z y) (ho : C.Outer (small (!pos)) y)
    (hg : |R.input (large pos)+R.row.step pos-z| ≤ R.row.size) :
    C.FoldCost (R.idx+1) 44 (R.x (small pos)) (8+C.f) ∧
    C.FoldCost (R.idx+1) (-44) (R.x (small pos)) (8+C.f) := by
  have hs := small_mesh pos
  have hface : face pos (large (!pos)) = Qval-2 := by
    cases pos <;>norm_num [face,large,Qval]
  have hb := (face_strip pos hy.2).bounds
  unfold Outer at ho
  rw [← face_abs pos,face_add,face_other] at ho
  have top : Hval-2-C.f < face pos y := by
    rcases lt_abs.mp ho with h|h <;>linarith [C.f_lt]
  let D := 4+Hval-face pos y
  have d : D ≤ 8 := by unfold D;linarith [C.f_lt]
  have a := C.fixed_main R.hi.le hs (large_mesh pos)
  rw [exc_rho] at a
  have bound : |R.excGap pos| < Nval-qval+8 := by rw [R.abs_excGap];exact a.2
  have hd : |R.x (small pos)-z| < Nval-D := by
    have h := abs_sub_le (R.x (small pos)) (R.input (large pos)+R.row.step pos) z
    have e : |R.x (small pos)-(R.input (large pos)+R.row.step pos)| = R.excGap pos-R.row.size := by
      rw [(cut_inverse pos high hl).1,← face_abs_sub pos,face_add,face_add]
      unfold RowMark.excGap at hl ⊢
      rw [abs_of_neg (by linarith [face_step pos R.row])]
      linarith [face_step pos R.row]
    rw [e] at h
    linarith [le_abs_self (R.excGap pos)]
  have endpoint {x : ℝ} (hx : C.Suffix (R.idx+1) (R.x (small pos)) x) :
      |face pos x| ≤ 4 ∨ face pos x < -Hval+4 := by
    have h := C.endpoint_alternative (s:=small pos) (y:=x)
      (by simpa using (R.prefix_x hs).append hx)
    have m := (face_strip pos hx.2).bounds
    rcases h with h|h
    · rw [← face_abs pos,face_add,face_small,abs_lt] at h
      left;rw [abs_le];constructor <;>linarith [C.r_lt]
    rw [← face_abs pos,face_add,face_small] at h
    right;rcases lt_abs.mp h with h|h <;>linarith [C.f_lt]
  have first : C.FoldCost (R.idx+1) (large pos) (R.x (small pos)) (8+C.f) := by
    rcases cut_follow R.hi (R.legal hs) hy hd with h|⟨x,hx,hxy⟩
    · refine ⟨_,D,h,?_⟩
      rw [C.phi_eq_min,← face_abs pos,face_add,face_large,abs_of_pos
        (show 0 < -Qval+2+face pos y by linarith [C.f_lt])]
      unfold D
      apply le_min <;>linarith [C.f_lt,C.r_lt,C.f_add_r]
    have h : |face pos x| ≤ 4 := by
      rcases endpoint hx with h|h
      · exact h
      rw [← face_abs_sub pos,abs_lt] at hxy
      unfold D at hxy
      linarith
    rw [abs_le] at h
    apply C.fold_cost_plain hx
    rw [C.phi_eq_min,← face_abs pos,face_add,face_large,abs_of_neg
      (show -Qval+2+face pos x < 0 by linarith)]
    apply le_min <;>linarith [C.f_pos,C.r_lt]
  have second : C.FoldCost (R.idx+1) (large (!pos)) (R.x (small pos)) (8+C.f) := by
    obtain ⟨x,hx⟩ := C.continue_strip R.hi (show InStrip (R.x (small pos)) from R.legal hs)
    have m := (face_strip pos hx.2).bounds
    apply C.fold_cost_plain hx
    rw [C.phi_eq_min,← face_abs pos,face_add,hface]
    rcases endpoint hx with h|h
    · rw [abs_le] at h
      rw [abs_of_pos (show 0<Qval-2+face pos x by linarith)]
      apply le_min <;>linarith [C.f_pos,C.r_lt]
    rw [abs_of_neg (show Qval-2+face pos x < 0 by linarith)]
    apply le_min <;>linarith [C.f_pos,C.r_lt]
  cases pos
  · norm_num [large,Qval] at first second
    exact ⟨second,first⟩
  norm_num [large,Qval] at first second
  exact ⟨first,second⟩

private theorem low_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {s t u : ℝ} (hs : Mesh s) (ht : Mesh t) (hu : Mesh u) (et : |s-t|=Qval) (eu : |s-u|=Qval+2)
    (h : |s| ≤ 6) (p : |R.input s| < tau R.row-16) : R.FoldBoundary t u 20 := by
  have high : 16 < tau R.row := by linarith [abs_nonneg (R.input s)]
  have pp : |R.input s| < 2 := by linarith [B.exit_eighteen hexit]
  have hh : Hval+16 < R.row.size := by unfold tau at high;linarith
  obtain ⟨pos,hl,_⟩ := B.exit_decrease (R:=R) hexit hh
  obtain ⟨z,y,hy,ho,hg,hd⟩ := B.extra_strip hexit hh pos hl
  have low : R.row.size+Qval-10 < R.excGap pos := by
    by_contra! o
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hg hd
  obtain ⟨x,hx,lo,e⟩ := R.follow_large pos hl hy ho hg hd
  have px : 32 ≤ C.Phi (s+x) := by
    have m := (face_strip pos hx.2).bounds
    have v : 42 < |x| ∧ |x| < 52 := by
      rw [← face_abs pos]
      rcases e with e|e
      · rw [← face_abs pos,face_add,face_large,abs_lt] at e
        rw [abs_of_pos (by linarith [C.r_lt] : 0 < face pos x)]
        constructor <;>linarith [C.r_lt]
      unfold Outer at e
      rw [← face_abs pos,face_add,face_large] at e
      rcases lt_abs.mp e with j|j
      · exfalso;linarith [C.f_lt]
      rw [abs_of_neg (by linarith [C.f_lt] : face pos x < 0)]
      constructor <;>linarith [C.f_lt]
    rw [C.phi_eq_min,le_min_iff]
    have g := abs_sub_abs_le_abs_sub x (-s)
    rw [abs_neg,sub_neg_eq_add,add_comm x s] at g
    constructor <;>linarith [abs_add_le s x,C.r_lt,C.f_lt]
  have hin : Inward (R.input (large pos)) (R.input s) pos := by
    have m := (R.mem (small_mesh pos)).bounds
    unfold RowMark.excGap at low
    rw [abs_lt] at pp
    cases pos <;>simp only [face,Inward,Bool.false_eq_true,ite_true,ite_false] at low ⊢ <;>linarith
  have g := C.splice (C.bridge_step R.hi (R.controlled hs).path (!pos)) hx
  change C.Phi (s+x) <
    |R.input s+R.row.step (!pos)-(R.input (large pos)+R.row.step pos)| at g
  rw [bridge_distance R.row hin] at g
  have ch : |R.input (large pos)| < R.row.size-30 := by
    have l := abs_sub_abs_le_abs_sub (R.input (large pos)) (R.input s)
    rw [abs_sub_comm] at l
    rcases lt_abs.mp g with g|g <;>
      linarith [abs_sub (R.input s) (R.input (large pos)),
        show |R.input (large pos)| ≤ Hval from R.mem (large_mesh pos)]
  have near : Hval-26 ≤ |R.input (small pos)| := by
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)),
      le_abs_self (R.excGap pos),R.abs_excGap pos]
  obtain ⟨a,b⟩ := long_cut pos (by linarith) hl hy ho hg
  have cost (v : ℝ) (hv : Mesh v) (e : Qval ≤ |s-v|) :
      C.FoldCost R.idx v (R.input (small pos)) 20 := by
    apply C.fold_cost_prepend R.hi (R.mem (small_mesh pos)) (!pos)
    rw [← (cut_inverse pos (by linarith) hl).1]
    have l := abs_sub s v
    have m := hv.1.2
    rcases le_total 0 v with j|j
    · rw [abs_of_nonneg j] at l m
      exact C.fold_cost_weaken (C.fold_cost_shift a (s:=v) (D:=4)
        (by rw [abs_le];constructor <;>linarith)) (by linarith [C.f_lt])
    rw [abs_of_nonpos j] at l m
    exact C.fold_cost_weaken (C.fold_cost_shift b (s:=v) (D:=4)
      (by rw [abs_le];constructor <;>linarith)) (by linarith [C.f_lt])
  exact ⟨_,R.mem (small_mesh pos),by linarith,cost _ ht et.ge,cost _ hu (by linarith)⟩

/-- A trial near zero at an outer anchor pushes the input of the
large exceptional label to an edge. In one orientation we test the
small label directly. In the other, we use the opposite small label. -/
private theorem high_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {s t u : ℝ} (hs : Mesh s) (ht : |t| ≤ 8) (hu : |u| ≤ 8)
    (h : 40 ≤ |s|) (p : |R.input s| < tau R.row-16) : R.FoldBoundary t u 20 := by
  have high : 16 < tau R.row := by linarith [abs_nonneg (R.input s)]
  have pp : |R.input s| < 2 := by linarith [B.exit_eighteen hexit]
  have hh : Hval+16 < R.row.size := by unfold tau at high;linarith
  obtain ⟨pos,hl,_⟩ := B.exit_decrease (R:=R) hexit hh
  obtain ⟨z,y,hy,ho,hg,hd⟩ := B.extra_strip hexit hh pos hl
  have low : R.row.size+Qval-10 < R.excGap pos := by
    by_contra! o
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hg hd
  have near : Hval-26 ≤ |R.input (large pos)| := by
    have ms := R.mem (small_mesh pos)
    have mt := R.mem (small_mesh (!pos))
    have ls := (face_strip pos ms).bounds
    have lt := (face_strip pos mt).bounds
    have mx := hs.1.2
    rw [← face_abs pos s] at h mx
    rw [← face_abs pos]
    apply le_trans _ (le_abs_self _)
    unfold RowMark.excGap at low
    rcases le_abs.mp h with e|e
    · have cross : small pos*s ≤ 0 := by
        cases pos <;>norm_num [small,face] at e ⊢ <;>linarith
      have rho₀ : 42 ≤ rho (small pos - s) := by
        rw [rho_eq_abs,← face_abs_sub pos,face_small,abs_of_neg (by linarith : -2-face pos s < 0)]
        · linarith
        rw [←face_abs_sub pos,face_small,abs_of_neg (by linarith : -2-face pos s < 0)]
        linarith [le_abs_self (face pos s)]
      have hc := C.opposite_bridge R.hi C.main_valid (R.controlled hs)
        (R.controlled (small_mesh pos)) (C.main_budget (small_mesh pos).1) (C.main_budget hs.1) cross
      change _ < |(|R.input s - R.input (small pos)| - R.row.size)| at hc
      have b : |R.input s-R.input (small pos)| < R.row.size-34 := by
        rcases lt_abs.mp hc with d|d <;>linarith [abs_sub (R.input s) (R.input (small pos)),
          show |R.input (small pos)| ≤ Hval from ms]
      have g := abs_sub_abs_le_abs_sub (R.input (small pos)) (R.input s)
      rw [abs_sub_comm] at g
      linarith [neg_le_abs (face pos (R.input (small pos))),face_abs pos (R.input (small pos))]
    have rho₀ : 42 ≤ rho (small (!pos) - s) := by
      rw [rho_eq_abs,← face_abs_sub pos,face_other,abs_of_pos (by linarith : 0 < 2-face pos s)]
      · linarith
      rw [←face_abs_sub pos,face_other,abs_of_pos (by linarith : 0 < 2-face pos s)]
      linarith [neg_le_abs (face pos s)]
    have g : rho (small (!pos)-s)-8 < |R.input (small (!pos))-R.input s| :=
      (C.fixed_main R.hi.le (small_mesh _) hs).1
    have a := R.anti_exit hh (!pos)
    rw [Bool.not_not,←face_abs_sub pos] at a
    have h₀ : 32 < |face pos (R.input (small (!pos)))| := by
      rw [face_abs]
      linarith [abs_sub (R.input (small (!pos))) (R.input s)]
    have d := B.exit_eighteen hexit
    unfold tau at d
    rcases lt_abs.mp h₀ with u|u <;>rcases lt_abs.mp a.1 with v|v <;>linarith [abs_lt.mp a.2]
  obtain ⟨x,hx,lo,e⟩ := R.follow_large pos hl hy ho hg hd
  have bounds : 42 < |x| ∧ |x| < 52 := by
    rw [← face_abs pos]
    rcases e with e|e
    · rw [← face_abs pos,face_add,face_large,abs_lt] at e
      rw [abs_of_pos (by linarith [C.r_lt] : 0 < face pos x)]
      constructor <;>linarith [C.r_lt]
    unfold Outer at e
    rw [← face_abs pos,face_add,face_large] at e
    rcases lt_abs.mp e with j|j
    · exfalso;linarith [C.f_lt,(face_strip pos hx.2).bounds]
    rw [abs_of_neg (by linarith [C.f_lt] : face pos x < 0)]
    constructor <;>linarith [C.f_lt]
  have cost (v : ℝ) (hv : |v| ≤ 8) : C.FoldCost R.idx v (R.input (large pos)) 20 := by
    apply C.fold_cost_prepend R.hi (R.mem (large_mesh pos)) pos
    apply C.fold_cost_plain hx
    rw [C.phi_eq_min,le_min_iff]
    have g := abs_sub_abs_le_abs_sub x (-v)
    rw [abs_neg,sub_neg_eq_add,add_comm x v] at g
    constructor <;>linarith [abs_add_le v x,C.r_lt,C.f_lt]
  exact ⟨_,R.mem (large_mesh pos),by linarith,cost t ht,cost u hu⟩

/-- Ordinary tests when neither trial has displacement at most 17. -/
theorem divide_all (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) : TrialDivision R := by
  intro s t u hs ht hu et eu _ hhi p
  have far : |s|+|u|=Qval+2 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval+2)] at eu
    rcases hs.1.cases with h|h <;>rcases hu.1.cases with g|g
    · rcases eu with e|e <;>linarith [abs_le.mp hs.1.2,abs_le.mp hu.1.2]
    · rw [abs_of_pos (by linarith : 0<s),abs_of_neg (by linarith : u<0)]
      rcases eu with e|e <;>linarith
    · rw [abs_of_neg (by linarith : s<0),abs_of_pos (by linarith : 0<u)]
      rcases eu with e|e <;>linarith
    rcases eu with e|e <;>linarith [abs_le.mp hs.1.2,abs_le.mp hu.1.2]
  have near := (fold_antipodes hs.1 ht.1 et).1
  rcases le_total |s| 6 with z|z
  · exact .inl (B.low_pair hexit hs ht hu et eu z p)
  rcases le_total 40 |s| with w|w
  · exact .inl (B.high_pair hexit hs (by linarith) (by linarith) w p)
  refine .inr ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  rcases le_or_gt (tau R.row-|R.input s|) 17 with e|e
  · exact .inl e
  right
  have p' : |R.input s| < tau R.row-17 := by linarith
  have spec : ∃ pos, face pos s=|s| ∧ face pos t=|s|-46-0 ∧ face pos u=|s|-46-2 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at et
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval+2)] at eu
    have mt := abs_le.mp ht.1.2
    have mu := abs_le.mp hu.1.2
    rcases hs.1.cases with h|h
    · refine ⟨false,?_⟩
      simp only [face,Bool.false_eq_true,ite_false,abs_of_pos (show 0<s by linarith)]
      rcases et with e|e <;>rcases eu with g|g <;>constructor <;>first
        | linarith
        | constructor <;>linarith
    refine ⟨true,?_⟩
    simp only [face,ite_true,abs_of_neg (show s<0 by linarith)]
    rcases et with e|e <;>rcases eu with g|g <;>constructor <;>first
      | linarith
      | constructor <;>linarith
  obtain ⟨pos,es,et',eu'⟩ := spec
  apply divide_labels R pos hd (B.exit_tuned hexit) hs ht hu ⟨by linarith,by linarith⟩ p' es et' eu'
  intro b mag
  exact double_end R pos b hd (B.exit_tuned hexit) hs ht hu mag p' es et' eu'

private theorem fold_clip {x : ℝ} (hx : ¬ InStrip x) (hb : |x| ≤ Hval+8) :
    ∃ y, InStrip y ∧ Hval-26 ≤ |y| ∧ |y-x| ≤ 8 := by
  have he : Hval < |x| := lt_of_not_ge hx
  rw [abs_le] at hb
  rcases lt_abs.mp he with h | h
  · exact ⟨Hval, by norm_num [InStrip,Hval], by norm_num [Hval],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨-Hval, by norm_num [InStrip,Hval], by norm_num [Hval],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- One anchor supplies both tests on the edge crossing the label cut. -/
theorem turn_gap_cut (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) :
    ∃ s : ℝ, (s = -2 ∨ s = 2) ∧ C.FoldCost (R.idx+1) 44 (R.x s) (8+C.f) ∧
      C.FoldCost (R.idx+1) (-44) (R.x s) (8+C.f) ∧ ∀ b : Bool,
      B.FoldPair R.row.size 44 (-44) (R.x s - R.row.step b) := by
  have ht : Mesh 44 := by
    rw [show (44 : ℝ) = Qval-2 by norm_num [Qval]]
    exact Half.right.mesh
  have hu : Mesh (-44) := by
    refine ⟨by norm_num [Label,Qval], ?_⟩
    simpa using OnMesh.int (-44)
  have fp := C.f_lt
  have ec : C.edgeBudget 44 (-44)=17 := by norm_num [edgeBudget]
  have ha : ∃ s, (s = -2 ∨ s = 2) ∧ C.FoldCost (R.idx+1) 44 (R.x s) (8+C.f) ∧
      C.FoldCost (R.idx+1) (-44) (R.x s) (8+C.f) ∧
      ((∀ c, InStrip (R.x s-R.row.step c)) ∨
        ((∀ c, |R.x s-R.row.step c| ≤ Hval+8) ∧ C.FoldCost (R.idx+1) (-44) (R.x s) 8) ∨ R.CutPair) := by
    obtain ⟨s,e,hs,hp,hm⟩ := R.cut_tails hd
    rcases le_or_gt (tau R.row) 8 with low|high
    · by_cases hc : ∀ c, |R.x s-R.row.step c| ≤ Hval+8
      · exact ⟨_,e,hp,C.fold_cost_weaken hm (by linarith [C.f_pos]),.inr (.inl ⟨hc,hm⟩)⟩
      push Not at hc
      obtain ⟨c,ho⟩ := hc
      exact ⟨_,e,hp,C.fold_cost_weaken hm (by linarith [C.f_pos]),.inr (.inr (R.short_cut hd low hs (by rcases e with rfl|rfl <;>norm_num) c ho))⟩
    have hh : Hval+8 < R.row.size := by unfold tau at high;linarith
    obtain ⟨pos,hl,_⟩ := B.exit_decrease8 hexit hh
    rcases B.alternative8 hexit hh (!pos) with h|h
    · refine ⟨_,e,hp,C.fold_cost_weaken hm (by linarith [C.f_pos]),.inl (fun c => ?_)⟩
      have m : s=small pos ∨ s=small (!pos) := by cases pos <;>simp [small] <;>tauto
      rcases m with rfl|rfl
      · exact (cut_inverse pos high hl).2 c
      exact (cut_inverse (!pos) high h.1).2 c
    obtain ⟨z,y,hy,ho,hg⟩ := R.extra_tracked8 hh pos hl h.1 (B.ent_inc _ h.2.2).1
    obtain ⟨a,b⟩ := long_cut pos high hl hy ho hg
    exact ⟨small pos,by cases pos <;>norm_num [small],a,b,
      .inl (fun c => (cut_inverse pos high hl).2 c)⟩

  obtain ⟨s,e,hp,hm,hc⟩ := ha
  refine ⟨s, e, hp, hm, fun b => ?_⟩
  have ft := B.formal_far hexit ht b hp (by linarith [hFormal_max R.row.size])
  have fu := B.formal_far hexit hu b hm (by linarith [hFormal_max R.row.size])
  by_cases hx : InStrip (R.x s - R.row.step b)
  · exact B.equal_test ft fu (B.folded_post hexit ht b hx hp (by rw [sub_self,abs_zero,ec];linarith))
      (B.folded_post hexit hu b hx hm (by rw [sub_self,abs_zero,ec];linarith))
  rcases hc with h|⟨h,cheap⟩|⟨y,P,Q,hy,hnear,cp,cq,pq,c₁,c₂⟩
  · exact (hx (h b)).elim
  · obtain ⟨y,hy,hnear,hclip⟩ := fold_clip hx (h b)
    exact B.folded_replace (P:=18) (Q:=16) ht hu ft fu hx
        (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by rw [ec];norm_num)
        (by linarith) (by linarith) (B.folded_post hexit ht b hy hp (by linarith))
        (B.folded_post hexit hu b hy cheap (by linarith))
  exact B.folded_replace (P:=P) (Q:=Q) ht hu ft fu hx
      (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by rw [ec];linarith)
      (by linarith) (by linarith) (B.folded_pre hexit ht hy c₁) (B.folded_pre hexit hu hy c₂)

end BlockContext
end C95.TwoRefContext
