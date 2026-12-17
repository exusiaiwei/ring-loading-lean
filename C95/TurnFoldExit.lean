module

public import C95.Sec3_4_Lift
public import C95.TurnFoldLarge
public import C95.TurnFoldSmall

/-! A test at a strip endpoint and the fallback at a reference input.
Only the difference of the indicators will be used. -/
@[expose] public section
noncomputable section
namespace C95.TwoRefContext

variable {C : TwoRefContext} {s t p z : ℝ}

def foldEdge (b : Bool) : ℝ := if b then Hval else -Hval
def foldOut (a : Row) (b : Bool) := foldEdge b + a.step (!b)

private theorem fold_proj_geometry (_C : TwoRefContext) (a : Row) (hd : k a ≤ 20) (hp : InStrip p) (c : Bool)
    (h : ¬ InStrip (projVal a p - a.step c)) :
    |p| ≤ tau a ∧
      (tau a ≤ 8 → Hval + 9 < |projVal a p - a.step c| → Hval ≤ |a.step (decide (p ≤ 0))|) := by
  have hneg : p0 a < 0 → Hval < a.v := by
    intro h'
    rcases min_lt_iff.mp h' with e | e
    · linarith
    · linarith [le_max_left (0:ℝ) (a.u-Hval)]
  have hpos : 0 < p0 a → Hval < a.u := by
    intro h'
    have g := lt_of_lt_of_le h' (min_le_right (Hval-a.v) (max 0 (a.u-Hval)))
    rcases lt_max_iff.mp g with e|e <;> linarith
  have hb := abs_le.mp (p0_abs a)
  have hu : tau a ≤ 20 := (le_abs_self _).trans hd
  have he : tau a = a.u+a.v-Hval := rfl
  have hv := hp.bounds
  have hn := a.hu
  have hn' := a.hv
  have he' : Hval < |projVal a p - a.step c| := lt_of_not_ge h
  unfold projVal at he' ⊢
  cases e : projBit a p <;> cases c <;> rw [e] at he' <;>
    simp only [Row.step_up, Row.step_down, add_sub_cancel_right] at he' ⊢
  · exact False.elim (he'.not_ge hp)
  · have hbit : p0 a ≤ p := by simpa [projBit] using e
    have hl : p < tau a := by rcases lt_abs.mp he' with g|g <;> linarith
    have ht : 0 ≤ tau a := by
      by_contra! t
      rw [max_eq_right t.le] at hb
      linarith
    rw [max_eq_left ht] at hb
    refine ⟨abs_le.mpr ⟨by linarith, hl.le⟩, ?_⟩
    intro ht18 hg
    unfold tau Row.size at ht18
    have h' : p < 0 := by
      rcases lt_abs.mp hg with g|g <;> linarith
    rw [decide_eq_true h'.le, Row.step_up, abs_of_nonneg hn']
    exact (hneg (by linarith)).le
  · have hbit : p < p0 a := by simpa [projBit] using e
    have hl : -tau a < p := by rcases lt_abs.mp he' with g|g <;> linarith
    have ht : 0 ≤ tau a := by
      by_contra! t
      rw [max_eq_right t.le] at hb
      linarith
    rw [max_eq_left ht] at hb
    refine ⟨abs_le.mpr ⟨hl.le, by linarith⟩, ?_⟩
    intro ht18 hg
    unfold tau Row.size at ht18
    have h' : 0 < p := by
      rcases lt_abs.mp hg with g|g <;> linarith
    rw [decide_eq_false h'.not_ge, Row.step_down, abs_neg, abs_of_nonneg hn]
    exact (hpos (by linarith)).le
  · exact False.elim (he'.not_ge hp)

private theorem fold_trial (a : Row) (hd : k a ≤ 20) (hp : |p| ≤ tau a) :
    let b := decide (p ≤ 0)
    InStrip (foldOut a b) ∧
    |p+a.step b-foldOut a b| ≤ 20-|p| ∧
    (if b then foldOut a b ≤ p+a.step b else p+a.step b ≤ foldOut a b) := by
  have hu : a.u+a.v-Hval ≤ 20 := (le_abs_self (tau a)).trans hd
  change |p| ≤ a.u+a.v-Hval at hp
  rw [abs_le] at hp
  dsimp only
  by_cases h : p ≤ 0
  · simp only [decide_eq_true h, foldOut, foldEdge, ite_true, Bool.not_true,
      Row.step_down, Row.step_up, InStrip, abs_le]
    rw [abs_of_nonpos h]
    exact ⟨⟨by linarith [a.hv], by linarith [a.hu]⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · simp only [decide_eq_false h, foldOut, foldEdge, Bool.false_eq_true, ite_false,
      Bool.not_false, Row.step_down, Row.step_up, InStrip, abs_le]
    rw [abs_of_pos (lt_of_not_ge h)]
    exact ⟨⟨by linarith [a.hv], by linarith [a.hu]⟩, ⟨by linarith, by linarith⟩, by linarith⟩

theorem fold_edge_mem (b : Bool) : InStrip (foldEdge b) ∧ Hval-27 ≤ |foldEdge b| := by
  cases b <;> norm_num [InStrip, foldEdge, Hval]

private theorem fold_fallback (a : Row) (hd : k a ≤ 20) (hp : InStrip p)
    (b c : Bool) (hg : Nval-27 < |foldOut a b - (p+a.step c)|) :
    Hval-27 ≤ |p| ∧ (Qval ≤ |a.step b| → |p+a.step b| ≤ Qval) := by
  have hs : |a.u+a.v-Hval| ≤ 20 := hd
  rw [abs_le] at hs
  have h := hp.bounds
  have hu := a.hu
  have hv := a.hv
  cases b <;> cases c <;>
    simp only [foldOut, foldEdge, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Row.step_down, Row.step_up, abs_neg,
      abs_of_nonneg hu, abs_of_nonneg hv] at hg ⊢ <;>
    rcases lt_abs.mp hg with hg|hg <;> try linarith
  · refine ⟨by linarith [le_abs_self p], ?_⟩
    intro h'
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨by linarith [neg_le_abs p], ?_⟩
    intro h'
    rw [abs_le]
    constructor <;> linarith

namespace RowMark
variable (R : C.RowMark)

/-- Cost of a legal projection with no charge for its formal preimage. -/
theorem fold_true_price {P : ℝ} (cap : P ≤ 24) (hd : k R.row ≤ 20) (hs : Mesh s) (ht : Mesh t)
    (ass : ∃ M : ℝ, 12 ≤ M ∧ tau R.row ≤ M-C.r ∧ Qval-P+M+C.f ≤ |s-t| ∧ Qval-P+4 ≤ Hval-|s-t|)
    (hdir : 0 ≤ s*(s-t)) :
    C.FoldCost (R.idx+1) t (R.x s) P := by
  have h := R.controlled hs
  have hc := h.control
  unfold Controlled at hc
  have he : |R.input s+(C.body[R.idx]'R.hi).step (projBit R.row (R.input s))-R.x s| = 0 := by
    change |R.x s-R.x s| = 0
    simp
  obtain ⟨M,hM,hm,e⟩ := ass
  exact C.fold_signed (by linarith : P ≤ 48) hM R.hi hs.1 h.path (projBit R.row (R.input s)) (R.legal hs)
    ⟨(abs_le.mp hd).1,by change tau R.row ≤ 46;linarith [abs_le.mp hd]⟩ hm (by rw [he]; norm_num) (by rw [he];linarith [abs_nonneg (0:ℝ),show |(0:ℝ)|=0 by simp])
    (by split <;> exact le_rfl)
    (by rw [he]; linarith [(C.kappa_bounds hs.1 C.main_valid).2.1,C.A_bounds s,C.f_lt,C.r_pos])
    (.inr rfl) ht.1 hdir (by rw [he,add_zero];exact e)


theorem fold_true_cost (hd : k R.row ≤ 20) (hdp : tau R.row ≤ 18) (hs : Mesh s) (ht : Mesh t)
    (hr : Qval-4 ≤ rho (s-t))
    (hsmall : (Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2) ∨ tau R.row ≤ 14) (hdir : 0 ≤ s*(s-t)) :
    C.FoldCost (R.idx+1) t (R.x s) (Qval-hFormal R.row.size) := by
  apply R.fold_true_price (by linarith [hFormal_min R.row.size]) hd hs ht _ hdir
  rcases le_or_gt R.row.size Hval with hh|hh
  · have max := hFormal_max R.row.size
    rw [rho_eq_min (hs.1.dist ht.1),le_min_iff] at hr
    exact ⟨12,by norm_num,by unfold tau;linarith [C.r_lt],by constructor <;>linarith [C.f_lt]⟩
  have max := hFormal_pos hh.le hdp
  rcases hsmall with k|k
  · exact ⟨18+C.r,by linarith [C.r_pos],by linarith,by constructor <;> linarith [C.f_add_r]⟩
  rw [rho_eq_min (hs.1.dist ht.1),le_min_iff] at hr
  have max' := hFormal_tiny hh.le k
  exact ⟨14+C.r,by linarith [C.r_pos],by linarith,by constructor <;>linarith [C.f_add_r]⟩

theorem fold_ref_near (hd : k R.row ≤ 20) (b : Bool)
    (hg : Nval-27 < C.gap (R.idx+1) t (foldOut R.row b)) :
    Hval-27 ≤ |C.own t R.idx| ∧
    (Qval ≤ |R.row.step b| → |C.own t R.idx + R.row.step b| ≤ Qval) := by
  rw [gap, C.ref_step t R.hi] at hg
  exact fold_fallback R.row hd ((C.own t).mem R.idx R.hi.le) b (C.refBit t R.idx R.hi) hg

/-- Ordinary edges use one fixed endpoint of the strip or a nearby
input of the desired reference. -/
def FoldBoundary (t u : ℝ) (P : ℝ := C.trialBudget) : Prop :=
  ∃ y, InStrip y ∧ Hval-27 ≤ |y| ∧ C.FoldCost R.idx t y P ∧ C.FoldCost R.idx u y P

theorem fold_outside {u : ℝ} (hd : k R.row ≤ 20) (hdp : tau R.row ≤ (17+C.f/2)) (discount : tau R.row-|R.input s| ≤ 17) (hs : Mesh s) (ht : Mesh t)
    (hu : Mesh u) (he : |s-t| = Qval) (he' : Qval ≤ |s-u| ∧ |s-u| ≤ Qval+2)
    (hs4 : 4 ≤ |s|)
    (hhi : 15 < tau R.row → |R.input s| < 3 → |s| ≤ Qval-4)
    (c : Bool) (ho : ¬ InStrip (R.x s - R.row.step c)) : R.FoldBoundary t u := by
  have eq : C.trialBudget = 21+0*C.f := rfl
  let b := decide (R.input s ≤ 0)
  have hp := (R.controlled hs).path
  have hp' := (fold_proj_geometry C R.row hd hp.2 c ho).1
  obtain ⟨hm, _, hdir⟩ := fold_trial R.row hd hp'
  have hdist : |R.input s + R.row.step b-foldOut R.row b| ≤ tau R.row-|R.input s| := by
    change |R.input s| ≤ R.row.u+R.row.v-Hval at hp'
    rw [abs_le] at hp' ⊢
    unfold b tau Row.size
    by_cases h : R.input s ≤ 0
    · simp only [decide_eq_true h,foldOut,foldEdge,ite_true,Bool.not_true,Row.step_down,Row.step_up]
      rw [abs_of_nonpos h]; constructor <;>linarith
    simp only [decide_eq_false h,foldOut,foldEdge,Bool.false_eq_true,ite_false,Bool.not_false,Row.step_down,Row.step_up]
    rw [abs_of_pos (lt_of_not_ge h)]; constructor <;>linarith
  let z := foldOut R.row b
  have hdist' := hdist.trans (sub_le_self _ (abs_nonneg _))
  have herr := hdist.trans discount
  have finish (h : C.FoldCost (R.idx+1) t z C.trialBudget)
      (h' : C.FoldCost (R.idx+1) u z C.trialBudget) : R.FoldBoundary t u :=
    ⟨_, (fold_edge_mem b).1, (fold_edge_mem b).2,
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) h,
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) h'⟩
  have e : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2 := by rw [he]; constructor <;>linarith
  rcases le_total 19 |s| with ha|ha
  · have hgap : C.gap R.idx s (R.input s) ≤ Hval+20 := by
      have hp20 := hp'.trans ((le_abs_self _).trans hd)
      exact (abs_sub _ _).trans (by
        have hm' : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
        linarith)
    have high : |s| ≤ Qval-4 ∨ C.A s ≤ 5/2 ∨ |R.input s+R.row.step b-foldOut R.row b| ≤ 15 := by
      by_cases he : |R.input s+R.row.step b-foldOut R.row b| ≤ 15
      · exact .inr (.inr he)
      exact .inl (hhi (by linarith) (by linarith [C.f_lt]))
    have big (v : ℝ) (hv : Mesh v) (ev : Qval ≤ |s-v| ∧ |s-v| ≤ Qval+2) :
        C.FoldCost (R.idx+1) v z C.trialBudget :=
      C.side_large R.hi hs.1 hv.1 ev hp b hm hd hdp herr hdist' hdir
        (by linarith [hs.1.2,C.A_bounds s,C.f_lt,C.f_pos]) ha high
    exact finish (big _ ht e) (big _ hu he')
  have same : C.own u = C.own t ∧ C.A u = C.A t := by
    unfold own A
    rcases hs.1.cases with a|a
    · have neg (v : ℝ) (hv : Mesh v) (g : Qval ≤ |s-v|) : ¬0<v := by
        rcases le_abs.mp g with m|m <;>linarith [abs_le.mp hv.1.2]
      simp only [ite_eq_right (neg u hu he'.1),ite_eq_right (neg t ht e.1),and_self]
    have pos (v : ℝ) (hv : Mesh v) (g : Qval ≤ |s-v|) : 0<v := by
      rcases le_abs.mp g with m|m <;>linarith [abs_le.mp hv.1.2]
    simp only [ite_eq_left (pos u hu he'.1),ite_eq_left (pos t ht e.1),and_self]
  rcases le_or_gt (C.gap (R.idx+1) t z) (Nval-(17+C.f+C.A t-|s|)) with hc|hc
  · have hc' : C.gap (R.idx+1) u z ≤ Nval-(17+C.f+C.A u-|s|) := by
      rw [gap,same.1,same.2]
      exact hc
    exact finish (C.side_small R.hi hs.1 ht.1 e hs4 ha (C.bridge_step R.hi hp b) hm herr hc)
      (C.side_small R.hi hs.1 hu.1 he' hs4 ha (C.bridge_step R.hi hp b) hm herr hc')
  have hbig : Nval-27 < C.gap (R.idx+1) t z := by linarith [C.A_bounds t,C.f_lt]
  have hy := (R.fold_ref_near hd b hbig).1
  have charge (v : ℝ) (hv : Mesh v) (ev : Qval ≤ |s-v| ∧ |s-v| ≤ Qval+2) :
      C.FoldCost R.idx v (C.own v R.idx) C.trialBudget := by
    apply C.fold_cost_plain ((C.own v).drop R.idx R.hi.le)
    have h' := C.side_ref hs.1 hv.1 ev hs4
    rcases le_total |s| (17+C.f+C.A v) with sm|lg
    · linarith
    rw [C.phi_eq_min,C.own_end hv.1,le_min_iff]
    have step : |v| ≤ Qval+2-|s| := by
      rcases hs.1.cases with h|h <;>rcases hv.1.cases with a|a
      · rcases le_abs.mp ev.1 with l|l <;>linarith
      · rw [abs_of_pos (by linarith : 0<s),abs_of_neg (by linarith : v<0)]
        linarith [(abs_le.mp ev.2).2]
      · rw [abs_of_neg (by linarith : s<0),abs_of_pos (by linarith : 0<v)]
        linarith [(abs_le.mp ev.2).1]
      rcases le_abs.mp ev.1 with l|l <;>linarith
    unfold trialBudget
    constructor <;>linarith [C.A_bounds v,C.f_add_r,C.f_lt,C.f_pos,abs_sub s v]
  have a := charge u hu he'
  rw [same.1] at a
  exact ⟨_,(C.own t).mem _ R.hi.le,hy,charge t ht e,a⟩

/-- An outside threshold has nonnegative size excess. -/
theorem fold_nonneg (hd : k R.row ≤ 20) (hs : Mesh s) (c : Bool)
    (ho : ¬ InStrip (R.x s - R.row.step c)) : 0 ≤ tau R.row :=
  (abs_nonneg _).trans (fold_proj_geometry C R.row hd (R.controlled hs).path.2 c ho).1

/-- If a large antipode is at least four away from zero before
the row, the displacement toward a boundary is at most twelve. -/
theorem zero_big (hd : k R.row ≤ 20) (hdp : tau R.row ≤ 11) (hs : Mesh s) (he : |s| = 46)
    (hp4 : 4 ≤ |R.input s|) (c : Bool)
    (ho : ¬ InStrip (R.x s - R.row.step c)) : R.FoldBoundary (-2) 2 19 := by
  have hf := C.f_lt
  have hp₀ := C.f_pos
  let b := decide (R.input s ≤ 0)
  have hp := (R.controlled hs).path
  have hp' := (fold_proj_geometry C R.row hd hp.2 c ho).1
  obtain ⟨hm, herr, hdir⟩ := fold_trial R.row hd hp'
  have he' : |R.input s+R.row.step b-foldOut R.row b| ≤ 8 := by
    change R.row.u+R.row.v-Hval ≤ 11 at hdp
    change |R.input s| ≤ R.row.u+R.row.v-Hval at hp'
    rw [abs_le] at hp' ⊢
    unfold b
    by_cases h : R.input s ≤ 0
    · simp only [decide_eq_true h,foldOut,foldEdge,ite_true,Bool.not_true,Row.step_down,Row.step_up]
      rw [abs_of_nonpos h] at hp4
      constructor <;> linarith
    simp only [decide_eq_false h,foldOut,foldEdge,Bool.false_eq_true,ite_false,Bool.not_false,Row.step_down,Row.step_up]
    rw [abs_of_pos (by linarith : 0<R.input s)] at hp4
    constructor <;> linarith
  let z := foldOut R.row b
  have hgap : C.gap R.idx s (R.input s) ≤ Hval + 20 := by
    have hp20 := hp'.trans ((le_abs_self _).trans hd)
    exact (abs_sub _ _).trans (by
      have hm' : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
      linarith)
  have finish (t : ℝ) (ht : |t| = 2) :
      C.FoldCost R.idx t (foldEdge b) 19 := by
    have hlabel : Label t := by unfold Label; rw [ht]; norm_num [Qval]
    apply C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b)
    exact C.fold_signed (M:=12+C.r) (by norm_num : (19:ℝ) ≤ 48) (by linarith [C.r_pos]) R.hi hs.1 hp b hm ⟨(abs_le.mp hd).1,by change tau R.row ≤ 46;linarith [abs_le.mp hd]⟩
      (by change R.row.size-Hval ≤ 11 at hdp; linarith) (he'.trans (by norm_num)) (by change |R.input s+R.row.step b-foldOut R.row b|+4 ≤ 12+C.r;linarith [C.r_pos]) hdir
      (by change C.gap R.idx s (R.input s) + |R.input s + R.row.step b - foldOut R.row b| ≤ _
          unfold b
          linarith [hs.1.2, C.A_bounds s, C.f_lt, C.r_pos]) (.inl (by linarith))
      hlabel (hs.1.direction (by linarith))
      (by constructor <;> linarith [abs_sub_abs_le_abs_sub s t, abs_sub s t,C.f_add_r,show |R.input s+R.row.step b-(foldEdge b+R.row.step (!b))| ≤ 8 from he'])
  exact ⟨_,(fold_edge_mem b).1,(fold_edge_mem b).2,
    finish (-2) (by norm_num),finish 2 (by norm_num)⟩

theorem fold_out_mem (hd : k R.row ≤ 20) (b : Bool) : InStrip (foldOut R.row b) := by
  have h : R.row.u + R.row.v - Hval ≤ 20 := (le_abs_self (tau R.row)).trans hd
  cases b <;>
    simp only [InStrip, foldOut, foldEdge, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Row.step_down, Row.step_up, abs_le] <;>
    constructor <;> linarith [R.row.hu, R.row.hv]

private theorem fold_tiny (hd : k R.row ≤ 20) (hdp : tau R.row ≤ 11) (hn : 0 ≤ tau R.row) (hs : Mesh s)
    (hp : |R.input s| ≤ 4) (b : Bool) {y : ℝ}
    (hy : C.Suffix (R.idx+1) (foldOut R.row b) y) : C.Phi (s+y) < 15 := by
  have hf := C.f_pos
  have hb := C.bridge_step R.hi (R.controlled hs).path b
  apply (C.splice hb hy).trans_le
  change |R.input s+R.row.step b-foldOut R.row b| ≤ 15
  change R.row.u+R.row.v-Hval ≤ 11 at hdp
  have h : |R.row.u+R.row.v-Hval| ≤ 20 := hd
  rw [abs_le] at h hp
  change 0 ≤ R.row.u+R.row.v-Hval at hn
  cases b <;>
    simp only [foldOut, foldEdge, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Row.step_down, Row.step_up, abs_le] <;> constructor <;> linarith

/-- At the zero edge the large antipodes constrain the same unbroken
suffix when both tracked inputs are near zero. -/
theorem fold_zero (hd : k R.row ≤ 20) (hdp : tau R.row ≤ 11) (hn : 0 ≤ tau R.row)
    (hp : |R.input 46| ≤ 4) (hm : |R.input (-46)| ≤ 4) : R.FoldBoundary (-2) 2 19 := by
  have sp : Mesh 46 := by
    rw [show (46 : ℝ) = Qval-2 by norm_num [Qval]]
    exact Half.right.mesh
  have sm : Mesh (-46) := by
    refine ⟨by norm_num [Label,Qval], ?_⟩
    simpa using OnMesh.int (-46)
  obtain ⟨y, _, h⟩ := Cuts.exists_fwd [] (r := C.body.drop (R.idx+1))
    (fun a ha => (C.normalized.sizes a (List.mem_append_left _ (List.mem_of_mem_drop ha))).2)
    (R.fold_out_mem hd true)
  have hy := h.strip
  have p := R.fold_tiny hd hdp hn sp hp true hy
  have m := R.fold_tiny hd hdp hn sm hm true hy
  have finish (t : ℝ) (ht : |t| ≤ 2) : C.FoldCost R.idx t (foldEdge true) 19 :=
    C.fold_cost_prepend R.hi (fold_edge_mem true).1 false
      (C.fold_cost_plain hy (C.fold_zero_both hy.2 p m ht))
  exact ⟨_, (fold_edge_mem true).1, (fold_edge_mem true).2,
    finish (-2) (by norm_num), finish 2 (by norm_num)⟩

private theorem fold_cut_trial (hd : k R.row ≤ 20) (b : Bool) (hb : Qval ≤ |R.row.step b|)
    (hc : ∀ y, C.Suffix (R.idx+1) (foldOut R.row b) y → |y| < (15-C.f) ∨ Hval-(15-C.f) < |y|) :
    R.FoldBoundary 46 (-46) 19 := by
  have ht : Label 46 := by norm_num [Label,Qval]
  have hu : Label (-46) := by norm_num [Label,Qval]
  have de : (19:ℝ) = (15-C.f)+4+C.f := by ring
  have dl : 4 ≤ (15-C.f) := by linarith [C.f_lt]
  have dh : (15-C.f) ≤ 22 := by linarith [C.f_pos]
  let z := foldOut R.row b
  have hm := R.fold_out_mem hd b
  by_cases hlow : C.gap (R.idx+1) 46 z ≤ Nval-27 ∧ C.gap (R.idx+1) (-46) z ≤ Nval-27
  · have finish (t : ℝ) (h : Label t) (e : |t| = 46) (hg : C.gap (R.idx+1) t z ≤ Nval-27) :
        C.FoldCost R.idx t (foldEdge b) (19:ℝ) := by
      apply C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b)
      rw [de]
      exact C.fold_cut_cost R.hi dl dh h e hm hc
        (hg.trans (by linarith [C.A_bounds t,C.f_lt]))
    exact ⟨_, (fold_edge_mem b).1, (fold_edge_mem b).2,
      finish 46 ht (by norm_num) hlow.1, finish (-46) hu (by norm_num) hlow.2⟩
  have hex : ∃ a, Nval-27 < C.gap (R.idx+1) a z := by
    by_contra! h
    exact hlow ⟨h _, h _⟩
  obtain ⟨a, ha⟩ := hex
  obtain ⟨hne, hstep⟩ := R.fold_ref_near hd b ha
  have hs' := hstep hb
  have hy : InStrip (C.own a R.idx + R.row.step b) := hs'.trans (by norm_num [Hval,Qval])
  have hgap (r : ℝ) : C.gap (R.idx+1) r (C.own a R.idx + R.row.step b) ≤ Nval-27 := by
    have h : |C.own r (R.idx+1)| ≤ Hval := (C.own r).mem _ R.hi
    exact (abs_sub _ _).trans (by linarith)
  have hw := C.bridge_step R.hi (C.own_prefix a R.hi.le) b
  have me := (C.own a).mem R.idx R.hi.le
  have finish (t : ℝ) (h : Label t) (e : |t| = 46) :
      C.FoldCost R.idx t (C.own a R.idx) (19:ℝ) := by
    apply C.fold_cost_prepend R.hi me b
    rw [de]
    apply C.fold_cut_cost R.hi dl dh h e hy _ (by linarith [hgap t,C.A_bounds t,C.f_lt])
    intro y htail
    apply C.fold_corridor (C.offset_lt a).le hw _ htail
    change |C.own a R.idx + R.row.step b - (C.own a R.idx + R.row.step b)| ≤ _
    rw [sub_self, abs_zero]
    linarith
  exact ⟨_, me, hne, finish 46 ht (by norm_num), finish (-46) hu (by norm_num)⟩

/-- On the short side an excess of ten forces a step which reaches
at least half the strip. The trial costs at most eight. -/
theorem short_cut (hd : k R.row ≤ 20) (hu : tau R.row ≤ 8)
    (hs : Mesh s) (he : |s| ≤ 2) (c : Bool)
    (ho : Hval+9 < |R.x s-R.row.step c|) : R.FoldBoundary 46 (-46) 19 := by
  let b := decide (R.input s ≤ 0)
  have hp := (R.controlled hs).path
  have h : ¬ InStrip (R.x s-R.row.step c) := by unfold InStrip;linarith
  obtain ⟨hl,hb⟩ := fold_proj_geometry C R.row hd hp.2 c h
  have hw : Qval ≤ |R.row.step b| :=
    (show Qval ≤ Hval by norm_num [Qval,Hval]).trans (hb hu ho)
  apply R.fold_cut_trial hd b hw
  intro y hy
  apply C.fold_corridor he (C.bridge_step R.hi hp b) _ hy
  have hdist : |R.input s + R.row.step b-foldOut R.row b| ≤ 8 := by
    change |R.input s| ≤ R.row.u+R.row.v-Hval at hl
    change R.row.u+R.row.v-Hval ≤ 8 at hu
    rw [abs_le] at hl ⊢
    unfold b
    by_cases e : R.input s ≤ 0
    · simp only [decide_eq_true e,foldOut,foldEdge,ite_true,Bool.not_true,Row.step_down,Row.step_up]
      constructor <;>linarith
    simp only [decide_eq_false e,foldOut,foldEdge,Bool.false_eq_true,ite_false,Bool.not_false,Row.step_down,Row.step_up]
    constructor <;>linarith
  exact hdist.trans (by linarith [C.f_lt])

end RowMark
end C95.TwoRefContext
