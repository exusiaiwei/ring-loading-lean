module

public import C95.TurnLift
public import C95.TurnSpan

/-! A short interval beyond the antipode. The second unwrapping
uses the coarse real cross comparison already proved on the mesh. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext.RowMark
open Turn
variable {C : TwoRefContext} (R : C.RowMark)

/-- For ordered parameters only the backward increment matters.
Use opposite lifts near each end of a long interval. -/
theorem mixed_forward (hp : R.markSign = 1) {s t : ℝ}
    (hs : Half s) (ht : Half t) (h : s ≤ t) :
    R.F s - R.G t < W R.row / 2 ∧ R.G s - R.F t < W R.row / 2 := by
  by_cases small : t-s ≤ 20
  · have a := R.nearby (.full hs) (.full ht)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    have b := R.nearby (.full ht) (.full hs)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le] at a
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le] at b
    norm_num [W,liftErr,loss] at a b ⊢
    constructor <;> linarith
  have a : |s-2| = s-2 := abs_of_nonneg (sub_nonneg.mpr hs.1.1)
  have b : |Qval-2-t| = Qval-2-t := abs_of_nonneg (sub_nonneg.mpr ht.1.2)
  have c : |s-2| ≤ 22 := by rw [a]; linarith [ht.1]
  have d : |Qval-2-t| ≤ 22 := by rw [b]; linarith [hs.1]
  have f₁ := R.F_bound (.full hs) (.full .left)
  have f₂ := R.F_bound (.full .right) (.full ht)
  have g₁ := R.G_bound (.full hs) (.full .left)
  have g₂ := R.G_bound (.full .right) (.full ht)
  obtain ⟨p,hm⟩ := R.strong_full
  rw [hp, one_mul] at hm
  simp only [a,b,abs_le,liftErr,loss,Bool.false_eq_true,ite_false,W]
    at f₁ f₂ g₁ g₂ ⊢
  have hsep : 20 < t-s := lt_of_not_ge small
  have hk := R.k_le
  have q0 : Qval = 46 := rfl
  have h0 : Hval = 92 := rfl
  have t0 : Tval = 42 := rfl
  have st := hs.1
  have tu := ht.1
  have u10 : Half 10 := ⟨by norm_num [Qval],by simpa using OnMesh.int 10⟩
  have u38 : Half 36 := ⟨by norm_num [Qval],by simpa using OnMesh.int 36⟩
  have upper₁ : R.F s-R.F 2 ≤ 24+k R.row ∨ R.F s-R.F 2 ≤ 6+s+k R.row := by
    have u := R.pivot4 Half.left u10 (by norm_num [Qval]) (by norm_num) (by norm_num)
    have v := R.pivot4 hs u10 (by linarith) (by norm_num) (by rw [abs_le];constructor <;>linarith)
    norm_num at u
    rcases le_total 0 (s-10) with e|e
    · rw [abs_of_nonneg e] at v
      right;norm_num [Qval] at u v ⊢;linarith [abs_le.mp u,abs_le.mp v,st.1,tu.2]
    rw [abs_of_nonpos e] at v
    left;norm_num [Qval] at u v ⊢;linarith [abs_le.mp u,abs_le.mp v,st.1,tu.2]
  have upper₂ : R.G (Qval-2)-R.G t ≤ 24+k R.row ∨ R.G (Qval-2)-R.G t ≤ 52-t+k R.row := by
    have u := R.pivot4 u38 Half.right (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
    have v := R.pivot4 u38 ht (by norm_num [Qval]) (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonpos (by norm_num [Qval] : (36:ℝ)-(Qval-2) ≤ 0)] at u
    rcases le_total 0 (36-t) with e|e
    · rw [abs_of_nonneg e] at v
      right;norm_num [Qval] at u v ⊢;linarith [abs_le.mp u,abs_le.mp v,st.1,tu.2]
    rw [abs_of_nonpos e] at v
    left;norm_num [Qval] at u v ⊢;linarith [abs_le.mp u,abs_le.mp v,st.1,tu.2]
  constructor
  · cases p <;>simp only [inc,lift,Bool.false_eq_true,ite_false,ite_true] at hm
    · by_cases h₁ : 3 ≤ s-2
      · have x := R.pivot2 hs Half.left h₁ c
        rw [a] at x
        rcases le_total 42 t with w|w
        · have e := R.end_substep_G ht Half.right (by linarith) (by linarith) (K:=82) (.inl le_rfl)
          norm_num [Qval,Hval,Tval,abs_le] at e hm x st tu ⊢;linarith only [x.2,e.2,hm,hsep,st,tu]
        have h42 : Half 42 := ⟨by norm_num [Qval],trivial⟩
        have v := R.pivot6 h42 Half.right (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
        have u := R.pivot6 h42 ht (by linarith) (by linarith) (by rw [abs_le];constructor <;>linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ 42-t)] at u
        rw [abs_of_nonpos (by linarith : (42:ℝ)-(Qval-2)≤0)] at v
        norm_num [Qval,Hval,Tval,abs_le] at u v hm x hk ⊢;linarith only [x.2,u.1,u.2,v.1,v.2,hm,hsep,hk]
      have x := R.nearby (.full hs) (.full .left) (by linarith)
      rw [a,abs_le] at x
      simp only [liftErr,loss,Bool.false_eq_true,ite_false] at x
      rcases upper₂ with u|u <;>linarith
    by_cases h₂ : 3 ≤ Qval-2-t
    · have x := R.pivot2 Half.right ht h₂ d
      rw [b] at x
      rcases le_total s 4 with w|w
      · have e := R.end_substep_F Half.left hs (by linarith) (by linarith) (K:=82) (.inl le_rfl)
        norm_num [Qval,Hval,Tval,abs_le] at e hm x st tu ⊢;linarith only [x.2,e.2,hm,hsep,st,tu]
      have h4 : Half 4 := ⟨by norm_num [Qval],trivial⟩
      have v := R.pivot6 Half.left h4 (by norm_num [Qval]) (by norm_num) (by norm_num)
      have u := R.pivot6 hs h4 (by linarith) (by linarith) (by rw [abs_le];constructor <;>linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ s-4)] at u
      rw [abs_of_nonpos (by norm_num : (2:ℝ)-4≤0)] at v
      norm_num [Qval,Hval,Tval,abs_le] at u v hm x hk ⊢;linarith only [x.2,u.1,u.2,v.1,v.2,hm,hsep,hk]
    have x := R.nearby (.full .right) (.full ht) (by linarith)
    rw [b,abs_le] at x
    simp only [liftErr,loss,Bool.false_eq_true,ite_false] at x
    rcases upper₁ with u|u <;>norm_num [Qval,Hval,Tval] at * <;>linarith
  by_cases e : t-s ≤ 22
  · have x := R.pivot2 ht hs (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ t-s)] at x
    linarith [abs_le.mp x]
  have t₁ := R.nearby (.full .left) (.full hs) (by rw [abs_sub_comm,a]; linarith [ht.1])
  have t₂ := R.nearby (.full ht) (.full .right) (by rw [abs_sub_comm,b]; linarith [hs.1])
  rw [abs_sub_comm (2:ℝ) s,a] at t₁
  rw [abs_sub_comm t (Qval-2),b] at t₂
  simp only [liftErr,loss,Bool.false_eq_true,ite_false,abs_le] at t₁ t₂
  have edgeG : R.G s-R.G 2 ≤ s-2+k R.row+10 := by
    by_cases h' : s ≤ 21
    · have hp' : Half (s+3) := ⟨by constructor <;>linarith [st], trivial⟩
      have a' := R.pivot2 hp' hs (by linarith) (by rw [abs_le];constructor <;>linarith)
      have b' := R.pivot2 hp' Half.left (by linarith) (by rw [abs_le];constructor <;>linarith)
      rw [abs_of_pos (by linarith : 0 < s+3-s)] at a'
      rw [abs_of_pos (by linarith : 0 < s+3-2)] at b'
      norm_num [Qval,abs_le] at a' b' ⊢;linarith only [a',b']
    have hp' : Half (s+2) := ⟨by constructor <;>linarith [st],trivial⟩
    have a' := R.pivot_margin hp' hs (by linarith) (by linarith) (by linarith)
    have b' := R.pivot2 hp' Half.left (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_pos (by linarith : 0<s+2-2)] at b'
    norm_num [Qval,abs_le] at a' b' ⊢;linarith only [a',b']
  have edgeF : R.F (Qval-2)-R.F t ≤ Qval-2-t+k R.row+10 := by
    by_cases h' : 25 ≤ t
    · have hp' : Half (t-3) := ⟨by constructor <;>linarith [tu], trivial⟩
      have a' := R.pivot2 ht hp' (by linarith) (by rw [abs_le];constructor <;>linarith)
      have b' := R.pivot2 Half.right hp' (by linarith) (by rw [abs_le];constructor <;>linarith)
      rw [abs_of_pos (by linarith : 0 < t-(t-3))] at a'
      rw [abs_of_pos (by linarith : 0 < Qval-2-(t-3))] at b'
      have v := abs_sub_le (R.F (Qval-2)) (R.G (t-3)) (R.F t)
      rw [abs_sub_comm (R.G _) (R.F t)] at v
      norm_num [Qval] at a' b' v ⊢
      linarith [le_abs_self (R.F 44 -R.F t)]
    have hp' : Half (t-2) := ⟨by constructor <;>linarith [tu],trivial⟩
    have a' := R.pivot_margin ht hp' (by linarith) (by linarith) (by linarith)
    have b' := R.pivot2 Half.right hp' (by linarith) (by rw [abs_le];constructor <;>linarith)
    rw [abs_of_pos (by linarith : 0<Qval-2-(t-2))] at b'
    norm_num [Qval,abs_le] at a' b' ⊢;linarith only [a',b']
  cases p <;> simp only [inc,lift,Bool.false_eq_true,ite_false,ite_true] at hm <;>norm_num [Qval,Hval,Tval] at * <;>linarith

theorem beyond (hp : R.markSign = 1) {i j : ℤ} (lo : i+22 ≤ j) (hi : j ≤ i+41) :
    R.phase i < R.phase j := by
  have d := loc_far lo hi
  have ei := lab_unroll i
  have ej := lab_unroll j
  have hi₁ := abs_le.mp (lab_mesh i).1.2
  have hj₁ := abs_le.mp (lab_mesh j).1.2
  rw [phase, phase, VPeriod, VPeriod, hp, mul_one, mul_one]
  by_cases a : period j = period i
  · rw [a] at ej ⊢
    have h₁ := Half.of_neg (lab_mesh i) (by linarith)
    have h₂ := Half.of_pos (lab_mesh j) (by linarith)
    have e₁ := R.V_neg h₁
    rw [add_sub_cancel_right] at e₁
    rw [e₁, R.V_pos h₂, hp, one_mul]
    have r := (R.mixed_forward hp h₁ h₂ (by linarith)).2
    linarith
  have a' : period j = period i + 1 := by unfold period at *; omega
  rw [a', Int.cast_add, Int.cast_one] at ej ⊢
  rw [add_mul, one_mul]
  rcases (lab_mesh i).1.cases with si | si
  · have h₁ := Half.of_pos (lab_mesh i) (by linarith)
    rw [R.V_pos h₁]
    rcases (lab_mesh j).1.cases with sj | sj
    · have h₂ := Half.of_pos (lab_mesh j) (by linarith)
      rw [R.V_pos h₂]
      have u := R.F_bound (.full h₁) (.full h₂)
      rw [abs_of_nonneg (show 0 ≤ lab i - lab j by linarith), abs_le] at u
      norm_num [liftErr,loss] at u
      unfold W
      linarith
    · have h₂ := Half.of_neg (lab_mesh j) (by linarith)
      have e₂ := R.V_neg h₂
      rw [add_sub_cancel_right] at e₂
      rw [e₂, hp, one_mul]
      have r := (R.mixed_forward hp h₁ h₂ (by linarith)).1
      linarith
  · have h₁ := Half.of_neg (lab_mesh i) (by linarith)
    have h₂ := Half.of_neg (lab_mesh j) (by linarith)
    have e₁ := R.V_neg h₁
    have e₂ := R.V_neg h₂
    rw [add_sub_cancel_right] at e₁ e₂
    rw [e₁, e₂]
    have u := R.G_bound (.full h₁) (.full h₂)
    rw [add_sub_add_right_eq_sub, abs_of_nonneg (show 0 ≤ lab i - lab j by linarith), abs_le] at u
    norm_num [liftErr,loss] at u
    unfold W
    linarith

end C95.TwoRefContext.RowMark
