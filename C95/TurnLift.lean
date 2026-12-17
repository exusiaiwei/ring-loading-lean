module

public import C95.TurnGrid
public import C95.TurnWalk

/-! Integer lifts of the projected entrance and exit. -/
@[expose] public section
noncomputable section

namespace C95
open Turn
namespace TwoRefContext
variable {C : TwoRefContext}

namespace RowMark
variable (R : C.RowMark)

def phase (i : ℤ) := R.VPeriod (lab i) (period i)

theorem phase_mod (i : ℤ) :
    ModW (W R.row) (R.phase i) (R.x (lab i)) :=
  R.VPeriod_mod _ _

theorem phase_next_turn (i : ℤ) :
    R.phase (i+46) = R.phase i + R.markSign * W R.row := by
  simp only [phase, lab_period, period_succ, VPeriod_succ]

theorem phase_anti (i : ℤ) :
    |R.phase (i+23) - R.phase i - R.markSign * W R.row / 2| ≤ k R.row / 2 + 8 := by
  rcases lab_split i with ⟨s, hs, hi, hj, hp⟩ | ⟨s, hs, hi, hj, hp⟩
  · have b := R.paired (.full hs)
    norm_num [liftErr, loss] at b
    rw [abs_sub_comm] at b
    rw [phase, phase, VPeriod, VPeriod, hi, hj, hp, R.V_neg hs, R.V_pos hs, Int.cast_add,
      Int.cast_one]
    convert b using 2
    ring
  · have b := R.paired (.full hs)
    norm_num [liftErr, loss] at b
    rw [phase, phase, VPeriod, VPeriod, hi, hj, hp, R.V_neg hs, R.V_pos hs]
    convert b using 2
    ring

theorem phase_decline (h : R.markSign = -1) (i : ℤ) :
    Qval - 8 ≤ R.phase i - R.phase (i+23) ∧
    R.phase i - R.phase (i+23) ≤ Qval + k R.row + 8 := by
  have b := R.phase_anti i
  rw [h, neg_one_mul, abs_le] at b
  unfold W at b
  constructor <;> linarith

theorem phase_advance (h : R.markSign = 1) (i : ℤ) :
    Qval - 8 ≤ R.phase (i+23) - R.phase i ∧
    R.phase (i+23) - R.phase i ≤ Qval + k R.row + 8 := by
  have b := R.phase_anti i
  rw [h, one_mul, abs_le] at b
  unfold W at b
  constructor <;> linarith

theorem x_anti (i : ℤ) :
    Qval - 8 < |R.x (lab (i+23)) - R.x (lab i)| ∧
    |R.x (lab (i+23)) - R.x (lab i)| < Qval + k R.row + 8 := by
  rcases lab_split i with ⟨s, hs, hi, hj, _⟩ | ⟨s, hs, hi, hj, _⟩
  · rw [hi, hj, abs_sub_comm]
    have a := R.antipodal (.full hs)
    unfold W at a
    norm_num [loss] at a
    constructor <;> linarith
  · rw [hi, hj]
    have a := R.antipodal (.full hs)
    unfold W at a
    norm_num [loss] at a
    constructor <;> linarith

def EdgeBounds : Prop :=
  |R.V 2 - R.V (-2)| ≤ min (k R.row + 20) 58 ∧
    |R.V (-46) + R.markSign * W R.row - R.V 46| ≤ min (k R.row + 20) 58

theorem phase_step (h : R.EdgeBounds) (i : ℤ) :
    |R.phase (i+1) - R.phase i| ≤ k R.row + 20 := by
  by_cases hc : i % 46 = 45
  · obtain ⟨ha, hb, _, _⟩ := lab_cut hc
    rw [phase, phase, VPeriod, VPeriod, ha, hb, period_cut hc, Int.cast_add, Int.cast_one]
    convert (le_min_iff.mp h.2).1 using 2
    ring
  have e := lab_next hc
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub]
  rcases (lab_mesh i).1.cases with hi | hi
  · have sa := Half.of_pos (lab_mesh i) (by linarith)
    have sb := Half.of_pos (lab_mesh (i+1)) (by linarith)
    rw [R.V_pos sa, R.V_pos sb]
    have b := R.F_bound (.full sb) (.full sa)
    rw [abs_of_nonneg (show 0 ≤ lab (i+1) - lab i by linarith)] at b
    norm_num [liftErr, loss] at b
    linarith
  · rcases (lab_mesh (i+1)).1.cases with hj | hj
    · rw [show lab i = -2 by linarith, show lab (i+1) = 2 by linarith]
      exact (le_min_iff.mp h.1).1
    · have sa := Half.of_neg (lab_mesh i) (by linarith)
      have sb := Half.of_neg (lab_mesh (i+1)) (by linarith)
      have ea := R.V_neg sa
      have eb := R.V_neg sb
      rw [add_sub_cancel_right] at ea eb
      rw [ea, eb, sub_sub_sub_cancel_right]
      have b := R.G_bound (.full sb) (.full sa)
      rw [abs_of_nonneg (show 0 ≤ lab (i+1) + Qval - (lab i + Qval) by linarith)] at b
      norm_num [liftErr, loss] at b
      linarith

/-- A two-unit ordinary edge can use an intermediate label of
modulus at most Q-4, where the suffix budget is four. -/
private theorem pivot6 (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (a : s ≤ Qval-4) (b : 4 ≤ t) (h : |s-t| ≤ 2) :
    |R.F s-R.G t| ≤ |s-t|+(k R.row/2+6) := by
  have low {v : ℝ} (hv : |v| ≤ Qval-4) : C.Budget C.U_main v 4 := by
    rw [Budget,kappa,U_main,sub_le_comm,le_min_iff,le_min_iff]
    refine ⟨by norm_num,?_,?_,?_⟩ <;> linarith [C.f_lt,C.f_add_r,C.A_bounds v]
  have h₁ := R.opposite hs.mesh ht.other
    (mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith [ht.1]))
    (low (by rw [abs_of_pos hs.pos];exact a))
    (low (by rw [abs_of_nonpos (by linarith [ht.1] : t-Qval ≤ 0)];linarith))
  rw [Window.cross_rho (.full hs) (.full ht)] at h₁
  obtain ⟨z,q,hz⟩ : ∃ z, ModW (W R.row) (R.x s-R.shifted t) z ∧
      |z| ≤ |s-t|+(k R.row/2+6) := by
    unfold RowMark.shifted W at *
    rcases le_total (R.x s) (R.x (t-Qval)) with e|e
    · refine ⟨_,ModW.refl _,?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr e)] at h₁
      rw [abs_le];constructor <;> linarith
    refine ⟨R.x s-(R.x (t-Qval)-(Hval+k R.row)/2)-(Hval+k R.row),
      ⟨1,by rw [Int.cast_one];ring⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h₁
    rw [abs_le];constructor <;> linarith
  have z' := R.nearby (.full hs) (.full ht) (by linarith)
  norm_num [liftErr,loss] at z'
  apply (((R.F_mod s).sub (R.G_mod t)).trans q).unwrap hz
  unfold W
  linarith

theorem stepFsharp (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (d : t=s+2) (a : 6 ≤ s) : |R.F t-R.F s| ≤ k R.row+10 := by

  · have u : Half (s-2) := ⟨⟨by linarith,by linarith [hs.1]⟩,
      hs.2.sub (by simpa using OnMesh.int 2)⟩
    have h := R.pivot_margin hs u (by linarith) (by linarith [ht.1]) (by linarith)
    have g := R.pivot2 ht u (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ t-(s-2))] at g
    have l := abs_sub_le (R.F t) (R.G (s-2)) (R.F s)
    rw [abs_sub_comm (R.G _) (R.F s)] at l
    linarith
theorem stepGsharp (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (d : t=s+2) (a : t ≤ Qval-6) : |R.G t-R.G s| ≤ k R.row+10 := by

  · have u : Half (t+2) := ⟨⟨by linarith [ht.1],by linarith⟩,
      ht.2.add (by simpa using OnMesh.int 2)⟩
    have h := R.pivot2 u hs (by linarith) (by rw [abs_le];constructor <;>linarith)
    have g := R.pivot_margin u ht (by linarith) (by linarith) (by linarith [hs.1])
    rw [abs_of_nonneg (by linarith : 0 ≤ (t+2)-s)] at h
    have l := abs_sub_le (R.G t) (R.F (t+2)) (R.G s)
    rw [abs_sub_comm (R.G t) (R.F _)] at l
    linarith
theorem stepF (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (d : t=s+2) : |R.F t-R.F s| ≤ k R.row+14 := by
  rcases le_total 6 s with a|a
  · have u : Half (s-4) := ⟨⟨by linarith,by linarith [hs.1]⟩,
      hs.2.sub (by simpa using OnMesh.int 4)⟩
    have h := R.pivot2 hs u (by linarith) (by rw [abs_le];constructor <;>linarith)
    have g := R.pivot2 ht u (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ s-(s-4))] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ t-(s-4))] at g
    have l := abs_sub_le (R.F t) (R.G (s-4)) (R.F s)
    rw [abs_sub_comm (R.G _) (R.F s)] at l
    linarith
  have h := pivot6 R hs ht (by linarith) (by linarith [hs.1]) (by rw [abs_le];constructor <;>linarith)
  have g := pivot6 R ht ht (by linarith) (by linarith [hs.1]) (by simp)
  rw [abs_of_nonpos (by linarith : s-t ≤ 0)] at h
  rw [sub_self,abs_zero] at g
  have l := abs_sub_le (R.F t) (R.G t) (R.F s)
  rw [abs_sub_comm (R.G t) (R.F s)] at l
  linarith

theorem stepG (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (d : t=s+2) : |R.G t-R.G s| ≤ k R.row+14 := by
  rcases le_total t (Qval-6) with a|a
  · have u : Half (t+4) := ⟨⟨by linarith [ht.1],by linarith⟩,
      ht.2.add (by simpa using OnMesh.int 4)⟩
    have h := R.pivot2 u hs (by linarith) (by rw [abs_le];constructor <;>linarith)
    have g := R.pivot2 u ht (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ (t+4)-s)] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ (t+4)-t)] at g
    have l := abs_sub_le (R.G t) (R.F (t+4)) (R.G s)
    rw [abs_sub_comm (R.G t) (R.F _)] at l
    linarith
  have h := pivot6 R hs ht (by linarith [ht.1]) (by linarith) (by rw [abs_le];constructor <;>linarith)
  have g := pivot6 R hs hs (by linarith [ht.1]) (by linarith) (by simp)
  rw [abs_of_nonpos (by linarith : s-t ≤ 0)] at h
  rw [sub_self,abs_zero] at g
  have l := abs_sub_le (R.G t) (R.F s) (R.G s)
  rw [abs_sub_comm (R.G t) (R.F s)] at l
  linarith

theorem substepF (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (a : s ≤ t) (d : t ≤ s+2) : |R.F t-R.F s| ≤ 54 := by
  by_cases h : 5 ≤ s
  · have u : Half (s-3) := ⟨⟨by linarith,by linarith [hs.1]⟩,trivial⟩
    have v := R.pivot2 hs u (by linarith) (by rw [abs_le];constructor <;>linarith)
    have w := R.pivot2 ht u (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ s-(s-3))] at v
    rw [abs_of_nonneg (by linarith : 0 ≤ t-(s-3))] at w
    have e := abs_sub_le (R.F t) (R.G (s-3)) (R.F s)
    rw [abs_sub_comm (R.G _) (R.F s)] at e
    linarith [R.k_le]
  exact R.end_substep_F hs ht a d (by linarith)

theorem substepG (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (a : s ≤ t) (d : t ≤ s+2) : |R.G t-R.G s| ≤ 54 := by
  by_cases h : t ≤ Qval-5
  · have u : Half (t+3) := ⟨⟨by linarith [ht.1],by linarith⟩,trivial⟩
    have v := R.pivot2 u hs (by linarith) (by rw [abs_le];constructor <;>linarith)
    have w := R.pivot2 u ht (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ (t+3)-s)] at v
    rw [abs_of_nonneg (by linarith : 0 ≤ (t+3)-t)] at w
    have e := abs_sub_le (R.G t) (R.F (t+3)) (R.G s)
    rw [abs_sub_comm (R.G t) (R.F _)] at e
    linarith [R.k_le]
  exact R.end_substep_G hs ht a d (by linarith)

theorem substepV (R : C.RowMark) {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (a : s ≤ t) (d : t ≤ s+2) : |R.V t-R.V s| ≤ 54 := by
  rcases hs.1.cases with h|h
  · have u := Half.of_pos hs (by linarith)
    have v := Half.of_pos ht (by linarith)
    rw [R.V_pos u,R.V_pos v]
    linarith [R.substepF u v a d,R.k_le]
  have u := Half.of_neg hs (by linarith)
  have v := Half.of_neg ht (by rcases ht.1.cases with j|j <;>linarith)
  have x := R.V_neg u
  have y := R.V_neg v
  rw [add_sub_cancel_right] at x y
  rw [x,y,sub_sub_sub_cancel_right]
  linarith [R.substepG u v (by linarith) (by linarith),R.k_le]

theorem phase_inner (i : ℤ) (short : |lab i-lab (i+1)| ≤ 2) :
    |R.phase (i+1)-R.phase i| ≤ k R.row+14 := by
  have hc : i%46 ≠ 45 := by
    intro h
    obtain ⟨l,r,_⟩ := lab_cut h
    rw [l,r] at short
    norm_num at short
  have he := lab_next hc
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub]
  rw [abs_le] at short
  rcases (lab_mesh i).1.cases with hi|hi
  · have sa := Half.of_pos (lab_mesh i) (by linarith)
    have sb := Half.of_pos (lab_mesh (i+1)) (by linarith)
    rw [R.V_pos sa,R.V_pos sb]
    exact R.stepF sa sb (by linarith)
  have sa := Half.of_neg (lab_mesh i) (by linarith)
  have sb := Half.of_neg (lab_mesh (i+1)) (by rcases (lab_mesh (i+1)).1.cases with h|h <;>linarith)
  have a := R.V_neg sa
  have b := R.V_neg sb
  rw [add_sub_cancel_right] at a b
  rw [a,b,sub_sub_sub_cancel_right]
  exact R.stepG sa sb (by linarith)

theorem phase_smooth (i : ℤ) (short : |lab i-lab (i+1)| ≤ 2) :
    |R.phase (i+1)-R.phase i| ≤ 54 := by
  have hc : i%46 ≠ 45 := by
    intro h
    obtain ⟨l,r,_⟩ := lab_cut h
    rw [l,r] at short
    norm_num at short
  have he := lab_next hc
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub]
  rw [abs_le] at short
  rcases (lab_mesh i).1.cases with hi|hi
  · have sa := Half.of_pos (lab_mesh i) (by linarith)
    have sb := Half.of_pos (lab_mesh (i+1)) (by linarith)
    rw [R.V_pos sa,R.V_pos sb]
    exact R.substepF sa sb (by linarith) (by linarith)
  have sa := Half.of_neg (lab_mesh i) (by linarith)
  have sb := Half.of_neg (lab_mesh (i+1)) (by rcases (lab_mesh (i+1)).1.cases with h|h <;>linarith)
  have a := R.V_neg sa
  have b := R.V_neg sb
  rw [add_sub_cancel_right] at a b
  rw [a,b,sub_sub_sub_cancel_right]
  exact R.substepG sa sb (by linarith) (by linarith)

theorem phase_bound (h : R.EdgeBounds) (i : ℤ) :
    |R.phase (i+1)-R.phase i| ≤ 58 := by
  by_cases hc : i % 46 = 45
  · obtain ⟨ha, hb, _, _⟩ := lab_cut hc
    rw [phase, phase, VPeriod, VPeriod, ha, hb, period_cut hc, Int.cast_add, Int.cast_one]
    convert (le_min_iff.mp h.2).2 using 2
    ring
  by_cases small : |lab i-lab (i+1)| ≤ 2
  · linarith [R.phase_smooth i small]
  have e := lab_space hc
  rw [abs_le] at small
  have pair : lab i = -2 ∧ lab (i+1) = 2 := by
    rcases e with e|e
    · exact (small (by constructor <;>linarith)).elim
    exact e
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub,pair.1,pair.2]
  exact (le_min_iff.mp h.1).2

def Rise : Prop := ∀ {s t : ℝ}, Half s → Half t → Qval - 4 ≤ t - s →
    (R.F s < R.F t ∨ (R.F t-R.F s = R.x t-R.x s ∧ -6 ≤ R.F t-R.F s)) ∧
    (R.G s < R.G t ∨ (R.G t-R.G s = R.x (t-Qval)-R.x (s-Qval) ∧ -6 ≤ R.G t-R.G s))

theorem phase_rising (hp : R.markSign = 1) (hr : R.Rise)
    {i j : ℤ} (lo : i+22 ≤ j) (hi : j ≤ i+23) :
    R.phase i < R.phase j ∨ (R.phase j-R.phase i=R.x (lab j)-R.x (lab i) ∧ -6 ≤ R.phase j-R.phase i) := by
  have d := loc_near lo hi
  have ei := lab_unroll i
  have ej := lab_unroll j
  rw [phase, phase, VPeriod, VPeriod, hp, mul_one, mul_one]
  have hk := R.k_le
  have h0 := R.k_nonneg
  by_cases a : period j = period i
  · rw [a] at ej ⊢
    rw [add_lt_add_iff_right]
    have b : Qval - 4 ≤ lab j - lab i ∧ lab j - lab i ≤ Qval := by
      constructor <;> linarith
    rcases (lab_mesh i).1.cases with si | si
    · have h₁ := Half.of_pos (lab_mesh i) (by linarith)
      have h₂ := Half.of_pos (lab_mesh j) (by linarith)
      rw [R.V_pos h₁, R.V_pos h₂]
      rcases (hr h₁ h₂ b.1).1 with g|g
      · exact .inl g
      right;constructor <;>linarith
    · have h₁ := Half.of_neg (lab_mesh i) (by linarith)
      have e₁ := R.V_neg h₁
      rw [add_sub_cancel_right] at e₁
      rw [e₁]
      rcases (lab_mesh j).1.cases with sj | sj
      · have h₂ := Half.of_pos (lab_mesh j) (by linarith)
        rw [R.V_pos h₂, hp, one_mul]
        have e := R.nearby (.full h₂) (.full h₁) (abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [abs_of_nonpos (show lab j - (lab i + Qval) ≤ 0 by linarith), abs_le] at e
        norm_num [liftErr, loss] at e
        left;unfold W
        linarith
      · have h₂ := Half.of_neg (lab_mesh j) (by linarith)
        have e₂ := R.V_neg h₂
        rw [add_sub_cancel_right] at e₂
        rw [e₂]
        rcases (hr h₁ h₂ (by linarith)).2 with g|g
        · exact .inl (sub_lt_sub_right g _)
        rw [add_sub_cancel_right,add_sub_cancel_right] at g
        right;constructor <;>linarith
  · have a' : period j = period i + 1 := by unfold period at *; omega
    rw [a', Int.cast_add, Int.cast_one] at ej ⊢
    have b : lab j + Qval ≤ lab i := by linarith
    have h₁ := Half.of_pos (lab_mesh i) (by
      rcases (lab_mesh j).1.cases with sj | sj <;> linarith)
    have h₂ := Half.of_neg (lab_mesh j) (by
      rcases (lab_mesh i).1.cases with si | si <;> linarith)
    have e₂ := R.V_neg h₂
    rw [add_sub_cancel_right] at e₂
    rw [R.V_pos h₁, e₂, hp, one_mul]
    have e := R.nearby (.full h₁) (.full h₂) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg (show 0 ≤ lab i - (lab j + Qval) by linarith), abs_le] at e
    norm_num [liftErr, loss] at e
    left;unfold W
    linarith

end RowMark
end TwoRefContext
end C95
