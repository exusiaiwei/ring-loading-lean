module

public import C95.TurnFoldWalk

/-! Local translation for a true or a folded post-row height. -/
@[expose] public section
noncomputable section
namespace C95.TwoRefContext

variable (C : TwoRefContext) {i : ℕ} {p s t z y K : ℝ}

/-- A large gap after a slightly displaced move forces the opposite
reference move. The displacement is toward the reference. -/
private theorem fold_motion {a : Row} {P z p K : ℝ} {b c : Bool}
    (hk : K ≤ Qval) (hd : -20 ≤ a.size-Hval ∧ a.size-Hval ≤ 46)
    (he : |p+a.step b-z| ≤ 20)
    (hs : if b then z ≤ p+a.step b else p+a.step b ≤ z)
    (hp : |p-P| + |p+a.step b-z| ≤ Nval-K)
    (hg : Nval-K < |z-(P+a.step c)|)
    (hh : |z-(P+a.step c)| ≤ Nval) :
    ((0 ≤ p-P ∧ P+a.step c ≤ z) ∨ (p-P ≤ 0 ∧ z ≤ P+a.step c)) ∧
    |p-P| ≤ Hval + 40 ∧ |z-(P+a.step c)| ≤ |p-P|+a.size := by
  have h₁ := le_abs_self (p-P)
  have h₂ := neg_le_abs (p-P)
  have h₃ := le_abs_self (p+a.step b-z)
  have h₄ := neg_le_abs (p+a.step b-z)
  rw [Row.size] at hd
  rw [abs_le] at he hh
  unfold Row.size
  rcases lt_abs.mp hg with hg | hg
  · have hf : P+a.step c ≤ z := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hf)]
    cases b <;> cases c <;>
      simp only [Row.step_up, Row.step_down, Bool.false_eq_true, ite_true, ite_false] at * <;>
      try linarith
    have h : 0 ≤ p-P := by linarith
    rw [abs_of_nonneg h]
    exact ⟨.inl ⟨h,hf⟩, by linarith, by linarith⟩
  · have hf : z ≤ P+a.step c := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hf)]
    cases b <;> cases c <;>
      simp only [Row.step_up, Row.step_down, Bool.false_eq_true, ite_true, ite_false] at * <;>
      try linarith
    have h : p-P ≤ 0 := by linarith
    rw [abs_of_nonpos h]
    exact ⟨.inr ⟨h,hf⟩, by linarith, by linarith⟩

/-- A genuine path translated by at most half the width plus forty
cannot end on the outer interval opposite its own reference. -/
private theorem fold_translated_center (hs : Label s) (hw : Strip C.body (C.w+s) y)
    (hd : |y - C.own s C.n| ≤ Hval + 40) :
    |y - C.own s C.n| ≤ Hval - |s| - C.A s + C.r := by
  have he := C.endpoint_alternative hw
  have hcent : |s+y| < C.r := by
    rcases he with a | a
    · exact a
    rw [abs_le, own] at hd
    have ha := (C.A_bounds s).2
    rw [A] at ha
    rcases hs.cases with h | h
    · have h' : 0 < s := by linarith
      rw [ite_eq_left h'] at hd ha
      rcases lt_abs.mp a with a | a <;> linarith [hw.2.bounds, C.f_lt]
    · have h' : ¬0 < s := by linarith
      rw [ite_eq_right h'] at hd ha
      rcases lt_abs.mp a with a | a <;> linarith [hw.2.bounds, C.f_lt]
  have h := abs_sub (s+y) (s+C.own s C.n)
  rw [add_sub_add_left_eq_sub, C.own_end hs] at h
  linarith [C.r_lt]

theorem fold_translated_sharp {M : ℝ} (hM : 12 ≤ M) (hi : i < C.n) (hs : Label s)
    (hp : C.Prefix i s p) (b : Bool) (hz : InStrip z)
    (hd : -20 ≤ C.body[i].size-Hval ∧ C.body[i].size-Hval ≤ 46)
    (hdp : C.body[i].size-Hval ≤ M-C.r)
    (he : |p+C.body[i].step b-z| ≤ 20)
    (hdir : if b then z ≤ p+C.body[i].step b else p+C.body[i].step b ≤ z)
    (hc : C.gap i s p + |p+C.body[i].step b-z| ≤ Nval-(|s|+C.A s-M))
    (hg : Nval-(|s|+C.A s-M) < C.gap (i+1) s z)
    (ht : C.FoldTranslate (i+1) z s (|s|+C.A s-M))
    (hy : C.gap C.n s y ≤ C.gap (i+1) s z) :
    C.gap C.n s y ≤ Nval-(|s|+C.A s-M) := by
  have hmax := strip_distance hz ((C.own s).mem (i+1) hi)
  rw [gap, C.ref_step s hi] at hg
  rw [C.ref_step s hi] at hmax
  obtain ⟨hsi, hm, hh⟩ := fold_motion (K:=|s|+C.A s-M) (by linarith [hs.2, C.A_bounds s, C.f_lt,C.r_pos])
    hd he hdir hc hg hmax
  rw [← C.ref_step s hi] at hsi hh
  have ht' := ht (p-C.own s i) (by linarith [hs.2, C.A_bounds s, C.f_lt,C.r_pos]) hsi
  have hw : Strip C.body (C.w+s) (C.own s C.n + (p-C.own s i)) := by
    have htail : C.Suffix i p (C.own s C.n + (p-C.own s i)) := by
      rw [Suffix, List.drop_eq_getElem_cons hi]
      refine Run.cons hp.2 (C.refBit s i hi) ?_
      rwa [C.ref_step s hi,
        show C.own s i+C.body[i].step (C.refBit s i hi)+(p-C.own s i) =
        p+C.body[i].step (C.refBit s i hi) by ring] at ht'
    simpa using hp.append htail
  have h := C.fold_translated_center hs hw (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left] at h
  change C.gap (i+1) s z ≤ _ at hh
  linarith [hd, (C.A_bounds s).1,C.r_lt,C.f_add_r]

/-- Preserve the signed error. A displacement of at most 12 leaves
the negative side bounded by 12+f. Translation costs M on the
positive side, whose final test loses f, with f+r=2. -/
theorem fold_signed {M P : ℝ} (cap : P ≤ 48) (hM : 12 ≤ M) (hi : i < C.n) (hs : Label s)
    (hp : C.Prefix i s p) (b : Bool) (hz : InStrip z)
    (hd : -20 ≤ C.body[i].size-Hval ∧ C.body[i].size-Hval ≤ 46)
    (hdp : C.body[i].size-Hval ≤ M-C.r)
    (he : |p+C.body[i].step b-z| ≤ 12)
    (hed : |p+C.body[i].step b-z|+4 ≤ M)
    (hdir : if b then z ≤ p+C.body[i].step b else p+C.body[i].step b ≤ z)
    (hc : C.gap i s p + |p+C.body[i].step b-z| ≤ Nval-(|s|+C.A s-M))
    (hno : 22 ≤ |s| ∨ p+C.body[i].step b = z)
    (ht : Label t) (hside : 0 ≤ s*(s-t)) (hr : Qval-P+M+C.f ≤ |s-t| ∧ Qval-P+|p+C.body[i].step b-z|+4 ≤ Hval-|s-t|) :
    C.FoldCost (i+1) t z P := by
  have eq := C.f_add_r
  have hv := C.f_lt
  have h₀ := C.f_pos
  have hw := C.bridge_step hi hp b
  have finish (y : ℝ) (hy : C.Suffix (i+1) z y)
      (hu : C.gap C.n s y ≤ Nval-(|s|+C.A s-M)) : C.FoldCost (i+1) t z P := by
    apply C.fold_cost_plain hy
    have h := C.splice hw hy
    have small := h
    have hb := hy.2.bounds
    have hsign : 22 ≤ |s| ∨ C.Phi (s+y) < 0 := by
      rcases hno with a|a
      · exact .inl a
      · rw [a,sub_self,abs_zero] at h; exact .inr h
    rw [C.phi_eq_min, min_lt_iff] at small
    rcases small with e|e
    · have g : Qval-P+|s+y|+2 ≤ rho (s-t) := by
        rw [rho_eq_min (hs.dist ht),le_min_iff]
        constructor <;> linarith [C.r_lt]
      linarith [C.central_test (hs.dist ht) (show |s+y| ≤ |s+y| from le_rfl)]
    have strong : Hval - |s| < |s+y| := by
      rcases hsign with a|a
      · linarith [C.f_lt]
      rw [C.phi_eq_min, min_lt_iff] at a
      rcases a with a|a <;> linarith [C.f_lt,C.r_lt,hs.1]
    rw [C.phi_eq_min, le_min_iff]
    rw [gap,abs_le] at hu
    rcases hs.cases with a|a
    · have hpos : 0 < s := by linarith
      have hst := nonneg_of_mul_nonneg_right hside hpos
      rw [abs_of_nonneg hst] at hr
      rw [abs_of_pos hpos] at strong
      have h' : 0 < s+y := by rcases lt_abs.mp strong with x|x <;> linarith
      rw [abs_of_pos h'] at e
      simp only [own,A,ite_eq_left hpos,abs_of_pos hpos] at hu
      rw [abs_of_pos (by linarith [C.f_lt] : 0 < t+y)]
      constructor <;> linarith [C.f_add_r]
    · have hneg : s < 0 := by linarith
      have hst : s-t ≤ 0 := by
        by_contra! u
        exact (mul_neg_of_neg_of_pos hneg u).not_ge hside
      rw [abs_of_nonpos hst] at hr
      rw [abs_of_neg hneg] at strong
      have h' : s+y < 0 := by rcases lt_abs.mp strong with x|x <;> linarith
      rw [abs_of_neg h'] at e
      simp only [own,A,ite_eq_right hneg.not_gt,abs_of_neg hneg] at hu
      rw [abs_of_neg (by linarith [C.f_lt] : t+y < 0)]
      constructor <;> linarith [C.f_add_r]
  have hk : |s| + C.A s - M ≤ Qval := by
    linarith [hs.2, C.A_bounds s, C.f_lt,C.r_pos]
  rcases C.fold_walk hi s hz hk with hm | ⟨y,hy,hu⟩ | ⟨hg,ht',y,hy,hu⟩
  · have h := C.fold_bridge hw hm
    rw [C.phi_eq_min,C.own_end hs,min_lt_iff] at h
    rcases h with a|a <;> exfalso <;> linarith [hs.2,C.A_bounds s,C.f_add_r,C.f_lt,C.r_pos]
  · exact finish y hy hu
  · exact finish y hy (C.fold_translated_sharp hM hi hs hp b hz hd hdp (by linarith) hdir hc hg ht' hu)

/-- The ordinary pair has one endpoint at the antipode and can be
oriented so the second distance is no smaller. -/
def SidePrice (s t : ℝ) : Prop :=
  Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2

theorem side_cost (hs : Label s) (ht : Label t) (hd : SidePrice s t)
    (he : |s+y| ≤ 17+C.r ∨
      (Hval-17-C.f ≤ sgn s*(s+y) ∧ sgn s*(s+y) ≤ Hval+C.trialBudget-C.f+(|s-t|-Qval))) :
    Qval-C.trialBudget ≤ C.Phi (t+y) := by
  have hf := C.f_lt
  have hp := C.f_pos
  have ha := C.f_add_r
  have eq : C.trialBudget = 21+0*C.f := rfl
  obtain ⟨a,b⟩ := hd
  rw [C.phi_eq_min,le_min_iff]
  rcases he with h|⟨l,u⟩
  · have e := abs_sub_abs_le_abs_sub (s-t) (-(t+y))
    rw [abs_neg, show (s-t) - -(t+y) = s+y by ring] at e
    have g := abs_sub_abs_le_abs_sub (-(t+y)) (s-t)
    rw [abs_neg,abs_sub_comm (-(t+y)) (s-t),show (s-t) - -(t+y) = s+y by ring] at g
    constructor <;>linarith
  rcases hs.cases with h|h
  · have pos : 0<s := by linarith
    have st : 0 ≤ s-t := by
      rcases le_abs.mp a with e|e <;>linarith [abs_le.mp ht.2]
    simp only [sgn,ite_eq_left pos,one_mul,abs_of_nonneg st] at l u a b
    rw [abs_of_pos (by linarith : 0<t+y)]
    constructor <;> linarith
  have neg : s<0 := by linarith
  have st : s-t ≤ 0 := by
    rcases le_abs.mp a with e|e <;>linarith [abs_le.mp ht.2]
  simp only [sgn,ite_eq_right neg.not_gt,ite_eq_left neg,neg_one_mul,abs_of_nonpos st] at l u a b
  rw [abs_of_neg (by linarith : t+y<0)]
  constructor <;>linarith

theorem side_large (hi : i < C.n) (hs : Label s) (ht : Label t) (side : SidePrice s t)
    (hp : C.Prefix i s p) (b : Bool) (hz : InStrip z)
    (hd : |C.body[i].size-Hval| ≤ 20)
    (hdp : C.body[i].size-Hval ≤ (17+C.f/2))
    (he : |p+C.body[i].step b-z| ≤ 17)
    (_hdist : |p+C.body[i].step b-z| ≤ C.body[i].size-Hval)
    (hdir : if b then z ≤ p+C.body[i].step b else p+C.body[i].step b ≤ z)
    (hc : C.gap i s p + |p+C.body[i].step b-z| ≤ Nval-(|s|+C.A s-(C.trialBudget-C.f)))
    (hlo : 19 ≤ |s|) (hhi : |s| ≤ Qval-4 ∨ C.A s ≤ 5/2 ∨ |p+C.body[i].step b-z| ≤ 15) :
    C.FoldCost (i+1) t z C.trialBudget := by
  have eq : C.trialBudget = 21+0*C.f := rfl
  have hf := C.f_lt
  have hb := C.bridge_step hi hp b
  have finish (y : ℝ) (hy : C.Suffix (i+1) z y)
      (hu : C.gap C.n s y ≤ Nval-(|s|+C.A s-(C.trialBudget-C.f))) : C.FoldCost (i+1) t z C.trialBudget := by
    apply C.fold_cost_plain hy
    apply C.side_cost hs ht side
    have h := (C.splice hb hy).trans_le he
    rw [C.phi_eq_min,min_lt_iff] at h
    rcases h with h|h
    · exact .inl (by linarith [C.f_add_r])
    right
    have a := side.1
    have e := hy.2.bounds
    rw [gap,abs_le] at hu
    rcases hs.cases with c|c
    · have pos : 0<s := by linarith
      simp only [own,A,sgn,ite_eq_left pos,one_mul,abs_of_pos pos] at hu hlo ⊢
      rcases lt_abs.mp (show Hval-17-C.f < |s+y| by linarith) with u|u <;>
        constructor <;>linarith
    have neg : s<0 := by linarith
    simp only [own,A,sgn,ite_eq_right neg.not_gt,ite_eq_left neg,neg_one_mul,abs_of_neg neg] at hu hlo ⊢
    rcases lt_abs.mp (show Hval-17-C.f < |s+y| by linarith) with u|u <;>
      constructor <;>linarith
  rcases C.fold_walk hi s hz (K:=|s|+C.A s-(C.trialBudget-C.f)) (by linarith [hs.2,C.A_bounds s]) with
    hm|⟨y,hy,hu⟩|⟨hg,hw,y,hy,hu⟩
  · have h := C.fold_bridge hb hm
    rw [C.phi_eq_min,C.own_end hs,min_lt_iff] at h
    rcases h with h|h <;>rcases hhi with e|e|e <;> exfalso <;>
      linarith [hs.2,C.A_bounds s,C.f_add_r]
  · exact finish y hy hu
  exact finish y hy (C.fold_translated_sharp (M:=C.trialBudget-C.f) (by linarith [C.f_lt]) hi hs hp b hz ⟨(abs_le.mp hd).1,by linarith [abs_le.mp hd]⟩
    (by linarith [C.f_add_r,C.f_pos]) (by linarith) hdir hc hg hw hu)

theorem side_ref (hs : Label s) (ht : Label t) (h : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2)
    (hl : 4 ≤ |s|) :
    Qval-C.trialBudget+(17+C.f+C.A t-|s|) ≤ C.Phi (t+C.own t C.n) := by
  unfold trialBudget
  rw [C.phi_eq_min,C.own_end ht,le_min_iff]
  have he : |s|+|t|=|s-t| := by
    rcases hs.cases with a|a <;>rcases ht.cases with b|b
    · rcases le_abs.mp h.1 with w|w <;>linarith [abs_le.mp hs.2,abs_le.mp ht.2]
    · rw [abs_of_pos (by linarith : 0<s),abs_of_neg (by linarith : t<0),abs_of_pos (by linarith : 0<s-t)]
      ring
    · rw [abs_of_neg (by linarith : s<0),abs_of_pos (by linarith : 0<t),abs_of_neg (by linarith : s-t<0)]
      ring
    rcases le_abs.mp h.1 with w|w <;>linarith [abs_le.mp hs.2,abs_le.mp ht.2]
  constructor <;>linarith [C.A_bounds t,C.f_lt,C.f_add_r,C.f_pos]

theorem side_small (hi : i ≤ C.n) (hs : Label s) (ht : Label t) (h : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2)
    (hl : 4 ≤ |s|) (hu : |s| ≤ 19) (hp : C.Bridged i s p) (hz : InStrip z) (herr : |p-z| ≤ 17)
    (hg : C.gap i t z ≤ Nval-(17+C.f+C.A t-|s|)) : C.FoldCost i t z C.trialBudget := by
  have hf := C.f_lt
  rcases C.fold_walk hi t hz (K:=17+C.f+C.A t-|s|) (by linarith [C.A_bounds t]) with
    hm|⟨y,hy,hg'⟩|⟨hbad,_⟩
  · exact ⟨_,_,hm,C.side_ref hs ht h hl⟩
  · apply C.fold_cost_plain hy
    apply C.side_cost hs ht ⟨h.1,h.2⟩
    have he := (C.splice hp hy).trans_le herr
    rw [C.phi_eq_min,min_lt_iff] at he
    rcases he with he|he
    · exact .inl (by linarith [C.f_add_r])
    right
    have e := hy.2.bounds
    rw [gap,abs_le] at hg'
    rcases hs.cases with c|c
    · have pos : 0<s := by linarith
      have neg : ¬0<t := by rcases le_abs.mp h.1 with n|n <;>linarith [abs_le.mp ht.2]
      simp only [own,A,sgn,ite_eq_right neg,ite_eq_left pos,one_mul,abs_of_pos pos] at hg' hu ⊢
      rcases lt_abs.mp (show Hval-17-C.f < |s+y| by linarith) with u|u <;>
        constructor <;>linarith
    have neg : s<0 := by linarith
    have pos : 0<t := by rcases le_abs.mp h.1 with n|n <;>linarith [abs_le.mp ht.2]
    simp only [own,A,sgn,ite_eq_left pos,ite_eq_right neg.not_gt,ite_eq_left neg,neg_one_mul,abs_of_neg neg] at hg' hu ⊢
    rcases lt_abs.mp (show Hval-17-C.f < |s+y| by linarith) with u|u <;>
      constructor <;>linarith
  · exact False.elim (hbad.not_ge hg)

end C95.TwoRefContext
