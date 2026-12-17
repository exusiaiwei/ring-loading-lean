module

public import C95.TurnAcross

/-! The entrance has degree one. Its projection determines the sheet on
which each point of the lift lies, including ties at either endpoint. -/
@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

def X (i : ℤ) : ℝ := B.entMark.projection (lab i)
def Z (i : ℤ) : ℝ := (B.trackPath (lab i)).z
def Kt (i : ℤ) : ℝ := ((B.trackPath (lab i)).K : ℝ)
def liftX (i : ℤ) : ℝ := B.entMark.liftAt (lab i) + (period i : ℝ) * B.entMark.width

def GoodMarks : Prop := ∀ R : C.RowMark, R.EdgeBounds ∧ (R.markSign = 1 → R.Rise)

theorem X_period (i : ℤ) : B.X (i+44) = B.X i := by simp only [X, lab_period]
theorem Z_period (i : ℤ) : B.Z (i+44) = B.Z i := by simp only [Z, lab_period]
theorem Kt_period (i : ℤ) : B.Kt (i+44) = B.Kt i := by simp only [Kt, lab_period]
theorem liftX_period (i : ℤ) :
    B.liftX (i+44) = B.liftX i + B.entMark.width := by
  rw [liftX, liftX, lab_period, period_succ, Int.cast_add, Int.cast_one]
  ring

theorem X_distance (i j : ℤ) :
    |B.X i - B.X j| ≤ B.entMark.width :=
  B.entrance_distance (lab_mesh i) (lab_mesh j)

theorem X_in (i : ℤ) : InStrip (B.X i) :=
  (B.entMark.prefix_projection (lab_mesh i)).2

theorem Z_in (i : ℤ) : InStrip (B.Z i) := (B.track_spec (lab_mesh i)).1 _ le_rfl

theorem X_anti (i : ℤ) :
    Qval-8 < |B.X (i+22) - B.X i| ∧
    |B.X (i+22) - B.X i| < B.entMark.width - (Qval-8) := by
  unfold X
  rcases B.entrance with e | ⟨j, hj, h, e⟩ <;> rw [e]
  · simp only [Mark.projection, Mark.width, add_sub_add_left_eq_sub, lab_anti]
    constructor <;> linarith
  · let R : C.RowMark := ⟨j, hj, h⟩
    have b := R.x_anti i
    change Qval - 8 < |R.x _ - R.x _| ∧ |R.x _ - R.x _| < W R.row - (Qval - 8)
    unfold W
    exact ⟨b.1, by linarith [b.2]⟩

theorem liftX_row {R : C.RowMark}
    (he : B.entMark = .row R.idx R.hi R.marked) (i : ℤ) :
    B.liftX i = R.phase i := by
  have hp := B.ent_pos
  rw [he] at hp
  change R.markSign = 1 at hp
  rw [liftX, he, RowMark.phase, RowMark.VPeriod, hp, mul_one]
  rfl

theorem liftX_initial (he : B.entMark = .init) (i : ℤ) :
    B.liftX i = C.w + loc i := by
  rw [liftX, he]
  change C.w + lab i + (period i : ℝ) * Hval = _
  rw [add_assoc, lab_unroll]

theorem liftX_step (hmarks : @GoodMarks C) (i : ℤ) :
    |B.liftX (i+1) - B.liftX i| ≤ 58 := by
  rcases B.entrance with he | ⟨j, hj, h, he⟩
  · rw [B.liftX_initial he, B.liftX_initial he, abs_le]
    constructor <;> linarith [loc_next i]
  · let R : C.RowMark := ⟨j, hj, h⟩
    rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
    exact R.phase_bound (hmarks R).1 i

theorem liftX_rising (hmarks : @GoodMarks C) {i j : ℤ} (ha : i+21 ≤ j) (hb : j ≤ i+22) :
    B.liftX i < B.liftX j ∨ B.liftX j-B.liftX i=B.X j-B.X i := by
  rcases B.entrance with he | ⟨p, hp, h, he⟩
  · rw [B.liftX_initial he, B.liftX_initial he, add_lt_add_iff_left]
    exact .inl (loc_strict (by omega))
  · let R : C.RowMark := ⟨p, hp, h⟩
    rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
    have he' := B.ent_pos
    rw [he] at he'
    unfold X;rw [he]
    exact (R.phase_rising he' ((hmarks R).2 he') ha hb).imp_right And.left

theorem X_mod (i : ℤ) :
    ∃ m : ℤ, B.liftX i - B.X i = (m : ℝ) * B.entMark.width := by
  obtain ⟨a, e⟩ := B.entrance_mod (lab i)
  refine ⟨a + period i, ?_⟩
  rw [liftX, X, Int.cast_add, add_mul, ← e]
  ring

def sheet (i : ℤ) : ℤ := Classical.choose (B.X_mod i)
theorem sheet_eq (i : ℤ) :
    B.liftX i - B.X i = (B.sheet i : ℝ) * B.entMark.width :=
  Classical.choose_spec (B.X_mod i)

theorem width_pos : 0 < B.entMark.width := by linarith [B.entrance_width.1]

theorem sheet_period (i : ℤ) : B.sheet (i+44) = B.sheet i + 1 := by
  have e := B.sheet_eq (i+44)
  rw [B.liftX_period, B.X_period] at e
  have h : (B.sheet (i+44) : ℝ) = (B.sheet i : ℝ) + 1 := by
    apply mul_right_cancel₀ B.width_pos.ne'
    rw [add_mul, one_mul]
    linarith [B.sheet_eq i]
  exact_mod_cast h

theorem step_eq (i : ℤ) :
    B.X (i+1) - B.X i = B.liftX (i+1) - B.liftX i +
      ((B.sheet i : ℝ) - (B.sheet (i+1) : ℝ)) * B.entMark.width := by
  rw [sub_mul]
  linarith [B.sheet_eq i, B.sheet_eq (i+1)]

theorem sheet_step (hmarks : @GoodMarks C) (i : ℤ) : |B.sheet (i+1) - B.sheet i| ≤ 1 := by
  have hu := abs_le.mp (B.X_distance (i+1) i)
  have hl := abs_le.mp (B.liftX_step hmarks i)
  have e := B.step_eq i
  have h : |(B.sheet (i+1) : ℝ) - (B.sheet i : ℝ)| < 2 := by
    rw [abs_lt]
    constructor
    · by_contra! hn
      have a := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤
        (B.sheet i : ℝ) - (B.sheet (i+1) : ℝ) by linarith) B.width_pos.le
      linarith [B.entrance_width.1]
    · by_contra! hn
      have a := mul_le_mul_of_nonneg_right (show
        (B.sheet i : ℝ) - (B.sheet (i+1) : ℝ) ≤ -2 by linarith) B.width_pos.le
      linarith [B.entrance_width.1]
  have ha : |B.sheet (i+1) - B.sheet i| < 2 := by exact_mod_cast h
  omega

theorem sheet_short (hmarks : @GoodMarks C) {i j : ℤ} (ha : i+21 ≤ j) (hb : j ≤ i+41) :
    B.sheet i ≤ B.sheet j := by
  by_contra! hn
  have a : (B.sheet j : ℝ) + 1 ≤ (B.sheet i : ℝ) := by
    exact_mod_cast (show B.sheet j + 1 ≤ B.sheet i by omega)
  have b := mul_le_mul_of_nonneg_right a B.width_pos.le
  rw [add_mul, one_mul] at b
  have hr : B.liftX i < B.liftX j := by
    by_cases m : j ≤ i+22
    · rcases B.liftX_rising hmarks ha m with h|h
      · exact h
      linarith [B.sheet_eq i,B.sheet_eq j,B.width_pos]
    rcases B.entrance with he | ⟨p,hp,h,he⟩
    · rw [B.liftX_initial he, B.liftX_initial he]
      exact add_lt_add_right (loc_strict (by omega)) _
    · let R : C.RowMark := ⟨p,hp,h⟩
      rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
      have he' := B.ent_pos
      rw [he] at he'
      exact R.beyond he' (by omega) hb
  linarith [hr, B.sheet_eq i, B.sheet_eq j,
    (abs_le.mp (B.X_distance j i)).2]

theorem sheet_mono (hmarks : @GoodMarks C) (i j : ℤ) (ha : i+21 ≤ j) :
    B.sheet i ≤ B.sheet j := by
  suffices ∀ n : ℕ, ∀ a b : ℤ, a+21 ≤ b → b-a ≤ (n:ℤ) → B.sheet a ≤ B.sheet b by
    exact this (j-i).toNat i j ha (by omega)
  intro n
  induction n with
  | zero => intro a b h h'; omega
  | succ n ih =>
    intro a b h h'
    by_cases m : b ≤ a+41
    · exact B.sheet_short hmarks h m
    exact le_trans (B.sheet_short hmarks (i:=a) (j:=a+21) le_rfl (by omega))
      (ih (a+21) b (by omega) (by omega))

theorem X_step (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) = B.sheet i) :
    |B.X (i+1) - B.X i| ≤ 58 := by
  rw [B.step_eq, h, sub_self, zero_mul, add_zero]
  exact B.liftX_step hmarks i

theorem X_smooth {i : ℤ} (h : B.sheet (i+1)=B.sheet i) (short : |lab i-lab (i+1)| ≤ 2)
    {K : ℝ} (mid : K ≤ 82 ∨ (K ≤ 84 ∧ 6 ≤ |lab i| ∧ |lab i| ≤ 42 ∧ 6 ≤ |lab (i+1)| ∧ |lab (i+1)| ≤ 42)) :
    |B.X (i+1)-B.X i| ≤ 134-K := by
  have cap : K ≤ 84 := by rcases mid with e|e <;>linarith
  rw [B.step_eq,h,sub_self,zero_mul,add_zero]
  rcases B.entrance with he | ⟨j,hj,m,he⟩
  · rw [B.liftX_initial he,B.liftX_initial he,abs_le]
    constructor <;>linarith [loc_next i]
  let R : C.RowMark := ⟨j,hj,m⟩
  rw [B.liftX_row (R:=R) he,B.liftX_row (R:=R) he]
  exact (R.phase_smooth i short mid).trans (by linarith [R.k_le])

theorem liftX_anti (i : ℤ) : B.liftX i < B.liftX (i+22) := by
  rcases B.entrance with he | ⟨p,hp,h',he⟩
  · rw [B.liftX_initial he, B.liftX_initial he]
    exact add_lt_add_right (loc_strict (by omega)) _
  let R : C.RowMark := ⟨p,hp,h'⟩
  rw [B.liftX_row (R:=R) he,B.liftX_row (R:=R) he]
  have hp' := B.ent_pos
  rw [he] at hp'
  linarith [(R.phase_advance hp' i).1]

theorem X_grows (_hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+22) = B.sheet i) :
    B.X i < B.X (i+22) := by
  have a := B.sheet_eq (i+22)
  rw [h] at a
  have rise := B.liftX_anti i
  linarith [B.sheet_eq i]


theorem sheet_constant {i j : ℤ} (hij : i ≤ j)
    (h : ∀ m : ℤ, i ≤ m → m < j → B.sheet (m+1) = B.sheet m) :
    B.sheet j = B.sheet i := by
  suffices ∀ a : ℕ, i+(a:ℤ) ≤ j → B.sheet (i+(a:ℤ)) = B.sheet i by
    have e := this (j-i).toNat (by omega)
    rwa [show i + ((j-i).toNat : ℤ) = j by omega] at e
  intro a
  induction a with
  | zero => simp
  | succ n ih =>
    intro h'
    rw [Nat.cast_succ, ← add_assoc, h _ (by omega) (by omega)]
    exact ih (by omega)

theorem X_drop (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) = B.sheet i + 1) :
    B.X (i+1) ≤ B.X i - B.entMark.width + 58 := by
  have e := B.step_eq i
  rw [h, Int.cast_add, Int.cast_one,
    show (B.sheet i:ℝ) - (B.sheet i + 1:ℝ) = -1 by ring, neg_one_mul] at e
  linarith [(abs_le.mp (B.liftX_step hmarks i)).2]

theorem X_rise (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) = B.sheet i - 1) :
    B.X i + B.entMark.width - 58 ≤ B.X (i+1) := by
  have e := B.step_eq i
  rw [h, Int.cast_sub, Int.cast_one,
    show (B.sheet i:ℝ) - (B.sheet i - 1:ℝ) = 1 by ring, one_mul] at e
  linarith [(abs_le.mp (B.liftX_step hmarks i)).1]

theorem jump_partner (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) ≠ B.sheet i) (far : 8 < |B.X (i+1)-B.X (i+22)|) :
    above (B.X (i+1)) (B.X (i+22)) - above (B.X i) (B.X (i+22)) =
      (B.sheet i : ℝ) - (B.sheet (i+1) : ℝ) := by
  have hs := abs_le.mp (B.sheet_step hmarks i)
  have a := B.liftX_anti i
  have b : B.liftX (i+1) < B.liftX (i+22) := by
    rcases B.liftX_rising hmarks (i:=i+1) (j:=i+22) (by omega) (by omega) with g|g
    · exact g
    have hh : -8 ≤ B.liftX (i+22)-B.liftX (i+1) := by
      rcases B.entrance with he | ⟨j,hj,r,he⟩
      · rw [B.liftX_initial he,B.liftX_initial he]
        linarith [loc_strict (show i+1 < i+22 by omega)]
      let R : C.RowMark := ⟨j,hj,r⟩
      rw [B.liftX_row (R:=R) he,B.liftX_row (R:=R) he]
      have h' := B.ent_pos
      rw [he] at h'
      exact (R.phase_rising h' ((hmarks R).2 h') (show i+1+21 ≤ i+22 by omega) (by omega)).elim
        (fun h => by linarith) (fun a => a.2)
    rcases lt_abs.mp far with j|j <;>linarith
  have c := B.liftX_anti (i+22)
  rw [show i+22+22=i+44 by omega] at c
  have d : B.liftX (i+22) < B.liftX (i+1+44) := by
    rcases B.entrance with he | ⟨j,hj,r,he⟩
    · rw [B.liftX_initial he, B.liftX_initial he]
      exact add_lt_add_right (loc_strict (by omega)) _
    · let R : C.RowMark := ⟨j,hj,r⟩
      rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
      have h' := B.ent_pos
      rw [he] at h'
      exact R.beyond h' (by omega) (by omega)
  rw [B.liftX_period] at c d
  have l := B.sheet_mono hmarks i (i+22) (by omega)
  have u := B.sheet_mono hmarks (i+22) (i+44) (by omega)
  have l' := B.sheet_mono hmarks (i+1) (i+22) (by omega)
  have u' := B.sheet_mono hmarks (i+22) (i+1+44) (by omega)
  rw [B.sheet_period] at u u'
  have y := B.sheet_eq (i+1)
  have z := B.sheet_eq (i+22)
  rcases (show B.sheet (i+1) = B.sheet i + 1 ∨ B.sheet (i+1) = B.sheet i - 1 by omega) with e|e
  · rw [show B.sheet (i+22) = B.sheet i + 1 by omega,Int.cast_add,Int.cast_one,add_mul,one_mul] at z
    rw [e,Int.cast_add,Int.cast_one,add_mul,one_mul] at y
    have lo : B.X (i+1) ≤ B.X (i+22) := by linarith
    have hi : B.X (i+22) < B.X i := by linarith [B.sheet_eq i]
    simp only [above,Cuts.ind,ite_eq_right (not_lt.mpr lo),ite_eq_left hi,e,Int.cast_add,Int.cast_one]
    ring
  · rw [show B.sheet (i+22) = B.sheet i by omega] at z
    rw [e,Int.cast_sub,Int.cast_one,sub_mul,one_mul] at y
    have lo : B.X (i+22) < B.X (i+1) := by linarith
    have hi : B.X i ≤ B.X (i+22) := by linarith [B.sheet_eq i]
    simp only [above,Cuts.ind,ite_eq_left lo,ite_eq_right (not_lt.mpr hi),e,Int.cast_sub,Int.cast_one]
    ring

end C95.TwoRefContext.BlockContext
