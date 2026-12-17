module

public import C95.TurnFoldWalk
public import C95.Sec3_4_Lift

/-! A displaced true projection can be tested using its neighbor. If
folding against the reference fails to give a precise continuation,
the reference can be translated all the way to the neighbor. -/
@[expose] public section
noncomputable section
namespace C95.TwoRefContext
variable {C : TwoRefContext} {s a t z y p q : ℝ} {i : ℕ}

private theorem neighbor_bounds (hp : InStrip p) (hq : InStrip q) (hz : InStrip z)
    (far : 140 < |p-z|) (diff : 56 ≤ |p-q| ∧ |p-q| ≤ 86) :
    (0 ≤ q-z ∧ z ≤ p ∨ q-z ≤ 0 ∧ p ≤ z) ∧ |q-z| ≤ 128 := by
  have mx := strip_distance hp hz
  obtain ⟨hl,hu⟩ := diff
  rw [abs_le] at mx hu
  rcases lt_abs.mp far with a|a
  · have m : 56 ≤ p-q := by rcases le_abs.mp hl with b|b <;>linarith [hq.bounds,hz.bounds]
    exact ⟨.inl ⟨by linarith, by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have m : 56 ≤ -(p-q) := by rcases le_abs.mp hl with b|b <;>linarith [hq.bounds,hz.bounds]
  exact ⟨.inr ⟨by linarith, by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem forbidden (hs : Label s) (ha : Label a)
    (adj : |a-s| ≤ 4 ∨ |a-s| = 88)
    (hz : |y-C.own s C.n| ≤ 128)
    (low : 102 < |s| + C.A s + |y-C.own s C.n|)
    (p : Strip C.body (C.w+a) y) : False := by
  have m := C.endpoint_alternative p
  have k := C.A_bounds s
  have b := p.2.bounds
  have h := C.f_lt
  have r := C.r_lt
  have ta := abs_le.mp ha.2
  rw [abs_le] at hz
  have bad : 2 ≤ |a+y| ∧ |a+y| ≤ 90 := by
    rcases hs.cases with u|u
    · have l : 0 < s := by linarith
      simp only [A,own,ite_eq_left l,abs_of_pos l] at low k hz
      rw [abs_of_pos (by rcases lt_abs.mp (show 54 < |y-C.P_neg C.n| by linarith) with g|g <;>linarith : 0 < y-C.P_neg C.n)] at low
      rcases adj with e|e
      · rw [abs_le] at e
        rw [abs_of_pos (by linarith : 0 < a+y)]
        constructor <;>linarith
      rw [abs_eq (by norm_num : (0:ℝ) ≤ 88)] at e
      have n : a = -44 := by rcases e with e|e <;>linarith
      rw [abs_of_neg (by linarith : a+y<0)]
      constructor <;>linarith
    have l : s < 0 := by linarith
    simp only [A,own,ite_eq_right l.not_gt,abs_of_neg l] at low k hz
    rw [abs_of_neg (by rcases lt_abs.mp (show 54 < |y-C.P_pos C.n| by linarith) with g|g <;>linarith : y-C.P_pos C.n<0)] at low
    rcases adj with e|e
    · rw [abs_le] at e
      rw [abs_of_neg (by linarith : a+y < 0)]
      constructor <;>linarith
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 88)] at e
    have n : a = 44 := by rcases e with e|e <;>linarith
    rw [abs_of_pos (by linarith : 0<a+y)]
    constructor <;>linarith
  rcases m with m|m <;>linarith

theorem neighbor_suffix (hi : i ≤ C.n) (hs : Label s) (ha : Label a)
    (adj : |a-s| ≤ 4 ∨ |a-s| = 88)
    (hp : C.Prefix i s p) (hq : C.Prefix i a q)
    (diff : 56 ≤ |p-q| ∧ |p-q| ≤ 86) :
    ∃ Y, C.Suffix i p Y ∧ Accurate s Y 4 := by
  let K := |s|+C.A s-4
  have m := C.A_bounds s
  have hk : K ≤ 44 := by unfold K;linarith [hs.2,C.f_lt]
  rcases C.fold_walk hi s hp.2 (K:=K) (by linarith) with h|⟨Y,hY,g⟩|⟨hg,tr,_⟩
  · have e := C.fold_bridge hp.bridge h
    rw [C.phi_eq_min,C.own_end hs,min_lt_iff,sub_self,abs_zero] at e
    unfold K at e
    rcases e with e|e <;>exfalso <;>linarith [C.f_lt,C.f_add_r,hs.2]
  · exact ⟨Y,hY,C.accurate_end hs (by simpa using hp.append hY) g (by norm_num)
      (by unfold K;linarith)⟩
  rw [gap] at hg
  have b := neighbor_bounds hp.2 hq.2 ((C.own s).mem i hi) (by linarith) diff
  have g := tr (q-C.own s i) (by linarith [b.2]) b.1
  rw [add_sub_cancel] at g
  exfalso
  apply forbidden hs ha adj (y:=C.own s C.n+(q-C.own s i))
  · rw [add_sub_cancel_left];exact b.2
  · rw [add_sub_cancel_left]
    unfold K at hg
    linarith [abs_sub_le p q (C.own s i)]
  simpa using hq.append g

theorem RowMark.neighbor_price (R : C.RowMark) (hs : Mesh s) (ha : Mesh a)
    (adj : |a-s| ≤ 4 ∨ |a-s| = 88)
    (diff : 56 ≤ |R.x s-R.x a| ∧ |R.x s-R.x a| ≤ 86)
    (ht : Mesh t) (dt : 42 ≤ rho (s-t)) (dir : 0 ≤ s*(s-t)) :
    C.FoldCost (R.idx+1) t (R.x s) 10 := by
  obtain ⟨Y,hY,c⟩ := neighbor_suffix R.hi hs.1 ha.1 adj (R.prefix_x hs) (R.prefix_x ha) diff
  apply C.fold_cost_plain hY
  rcases c with c|c
  · linarith [C.central_test (hs.1.dist ht.1) c]
  linarith [C.outer_test hs.1 (hs.1.dist ht.1) dir c]

end C95.TwoRefContext
