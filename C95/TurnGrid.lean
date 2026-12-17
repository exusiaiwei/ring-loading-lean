module

public import C95.Sec3_4_Lift

/-! An integer indexing of the 46 labels used to compare the two orientations.
The mesh on which Qian's initial tracking is defined contains these labels. -/
@[expose] public section
noncomputable section
namespace C95.Turn

/-- Steps have length two except at zero and the cut. -/
def g (i : ℤ) := 2*i-46+i/23+(i/23)
def lab (i : ℤ) : ℝ := g (i%46)
def period (i : ℤ) : ℤ := i / 46
def loc (i : ℤ) : ℝ := g i

private theorem step (i : ℤ) : g i + 2 ≤ g (i+1) ∧ g (i+1) ≤ g i + 4 := by
  have d : i/23 ≤ (i+1)/23 ∧ (i+1)/23 ≤ i/23+1 := by omega
  have e : (i)/23 ≤ ((i+1))/23 ∧ ((i+1))/23 ≤ (i)/23+1 := by omega
  unfold g
  constructor <;> linarith

private theorem inc {i j : ℤ} (h : i ≤ j) : g i + 2*(j-i) ≤ g j := by
  have d : i/23 ≤ j/23 := by omega
  have e : (i)/23 ≤ (j)/23 := by omega
  unfold g
  linarith

private theorem anti (i : ℤ) : g (i+23) = g i + 48 := by
  have d : (i+23)/23 = i/23+1 := by omega
  have e : ((i+23))/23 = (i)/23+1 := by omega
  unfold g
  linarith

private theorem edge {i : ℤ} (h : i % 46 ≠ 45) :
    (g (i%46)+2 ≤ g ((i+1)%46) ∧ g ((i+1)%46) ≤ g (i%46)+2) ∨
    (g (i%46) = -2 ∧ g ((i+1)%46) = 2) := by
  rw [show (i+1)%46=i%46+1 by omega]
  by_cases d : i%46 = 22
  · right; norm_num [d,g]
  have a : (i%46+1)/23 = (i%46)/23 := by omega
  have b := step (i%46)
  left
  refine ⟨b.1,?_⟩
  have e : ((i%46+1))/23 ≤ ((i%46))/23+1 := by omega
  unfold g
  linarith

theorem lab_mesh (i : ℤ) : Mesh (lab i) := by
  have h : 2 ≤ |g (i%46)| ∧ |g (i%46)| ≤ 46 := by
    have a : g 0 = -46 ∧ g 22 = -2 ∧ g 23 = 2 ∧ g 45 = 46 := by norm_num [g]
    have hm : 0 ≤ i%46 ∧ i%46 ≤ 45 := by omega
    have u := inc hm.1
    have v := inc (show i%46 ≤ 45 by omega)
    rw [le_abs,abs_le]
    rcases le_or_gt (i%46) 22 with h|h
    · have y := inc h
      exact ⟨.inr (by linarith),by constructor <;> linarith⟩
    have y := inc (show 23 ≤ i%46 by omega)
    exact ⟨.inl (by linarith),by constructor <;> linarith⟩
  refine ⟨?_, OnMesh.int _⟩
  change 2 ≤ |lab i| ∧ |lab i| ≤ Qval - 2
  unfold lab Qval
  norm_num
  exact_mod_cast h

theorem lab_extreme (i : ℤ) : |lab i| ≤ Qval-4 ∨ |lab i|=Qval-2 := by
  have h : |g (i%46)| ≤ 44 ∨ |g (i%46)|=46 := by
    have v : 0 ≤ i%46 ∧ i%46 ≤ 45 := by omega
    rw [abs_le,abs_eq (by norm_num : (0:ℤ) ≤ 46)]
    unfold g
    omega
  unfold lab Qval
  norm_num
  exact_mod_cast h

theorem lab_unroll (i : ℤ) : lab i + (period i : ℝ) * Hval = loc i := by
  have h : g (i%46) + (i/46)*96 = g i := by
    have u : i/23 = (i%46)/23+2*(i/46) := by omega
    have v : (i)/23 = ((i%46))/23+2*(i/46) := by omega
    have e : i = i%46+46*(i/46) := by omega
    unfold g
    linarith
  unfold lab period Hval loc
  exact_mod_cast h

@[simp] theorem lab_period (i : ℤ) : lab (i + 46) = lab i := by
  unfold lab
  rw [show (i + 46) % 46 = i % 46 by omega]

@[simp] theorem period_succ (i : ℤ) : period (i + 46) = period i + 1 := by
  unfold period
  omega

theorem lab_next {i : ℤ} (h : i % 46 ≠ 45) :
    lab i + 2 ≤ lab (i+1) ∧ lab (i+1) ≤ lab i + 4 := by
  have e : g (i%46)+2 ≤ g ((i+1)%46) ∧ g ((i+1)%46) ≤ g (i%46)+4 := by
    rw [show (i+1)%46=i%46+1 by omega]
    exact step _
  unfold lab
  exact_mod_cast e

theorem lab_cut {i : ℤ} (h : i % 46 = 45) :
    lab i = 46 ∧ lab (i+1) = -46 ∧ lab (i+23) = -2 ∧ lab (i+1+23) = 2 := by
  have h1 : (i+1) % 46 = 0 := by omega
  have h2 : (i+23) % 46 = 22 := by omega
  have h3 : (i+1+23) % 46 = 23 := by omega
  norm_num [lab,g,h,h1,h2,h3]

theorem period_next {i : ℤ} (h : i % 46 ≠ 45) : period (i+1) = period i := by
  unfold period
  omega

theorem period_cut {i : ℤ} (h : i % 46 = 45) : period (i+1) = period i + 1 := by
  unfold period
  omega

theorem loc_next (i : ℤ) : loc i+2 ≤ loc (i+1) ∧ loc (i+1) ≤ loc i+4 := by
  have h : g i+2 ≤ g (i+1) ∧ g (i+1) ≤ g i+4 := step i
  unfold loc
  exact_mod_cast h

theorem loc_strict {i j : ℤ} (h : i < j) : loc i < loc j := by
  have e : g i < g j := by linarith [inc h.le]
  unfold loc
  exact_mod_cast e

theorem loc_near {i j : ℤ} (h : i+22 ≤ j) (e : j ≤ i+23) :
    Qval-4 ≤ loc j - loc i ∧ loc j - loc i ≤ Qval := by
  have a : 44 ≤ g j - g i ∧ g j - g i ≤ 48 := by
    have u := inc e
    have v := inc h
    have z := step (i+22)
    rw [show i+22+1=i+23 by ring] at z
    constructor <;> linarith [anti i]
  rw [show Qval-4=(44:ℝ) by norm_num [Qval]]
  unfold loc Qval
  exact_mod_cast a

theorem loc_far {i j : ℤ} (h : i+23 ≤ j) (e : j ≤ i+43) :
    Qval ≤ loc j - loc i ∧ loc j - loc i ≤ 90 := by
  have a : 48 ≤ g j - g i ∧ g j - g i ≤ 90 := by
    have u := inc (show j ≤ i+23+23 by omega)
    constructor <;> linarith [inc h,anti i,anti (i+23)]
  unfold loc Qval
  exact_mod_cast a

theorem loc_anti (i : ℤ) : loc (i+23) = loc i + Qval := by
  have h : g (i+23) = g i + 48 := anti i
  unfold loc Qval
  exact_mod_cast h

theorem lab_anti (i : ℤ) : |lab (i+23) - lab i| = Qval := by
  have e : |g ((i+23)%46) - g (i%46)| = 48 := by
    rw [abs_eq (by norm_num : (0:ℤ) ≤ 48)]
    by_cases h : i%46 < 23
    · rw [show (i+23)%46=i%46+23 by omega,anti]
      left;ring
    rw [show i%46=(i+23)%46+23 by omega,anti]
    right; ring
  unfold lab Qval
  exact_mod_cast e

theorem lab_space {i : ℤ} (h : i % 46 ≠ 45) :
    (lab i + 2 ≤ lab (i+1) ∧ lab (i+1) ≤ lab i + 2) ∨ (lab i = -2 ∧ lab (i+1) = 2) := by
  have e : (g (i%46)+2 ≤ g ((i+1)%46) ∧ g ((i+1)%46) ≤ g (i%46)+2) ∨ (g (i%46) = -2 ∧ g ((i+1)%46) = 2) := by
    exact edge h
  unfold lab
  exact_mod_cast e

theorem lab_pair (i : ℤ) :
    (lab i > 0 ∧ lab (i+23) = lab i - Qval) ∨
      (lab i < 0 ∧ lab (i+23) = lab i + Qval) := by
  have a := (lab_mesh i).1
  have b := (lab_mesh (i+23)).1
  rcases a.cases with ha | ha
  · left
    rcases b.cases with hb | hb <;>
      rcases le_total (lab (i+23)) (lab i) with hc | hc
    all_goals
      have h := lab_anti i
      first | rw [abs_of_nonpos (sub_nonpos.mpr hc)] at h
            | rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
      constructor <;> linarith
  · right
    rcases b.cases with hb | hb <;>
      rcases le_total (lab (i+23)) (lab i) with hc | hc
    all_goals
      have h := lab_anti i
      first | rw [abs_of_nonpos (sub_nonpos.mpr hc)] at h
            | rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
      constructor <;> linarith

theorem lab_split (i : ℤ) :
    (∃ s : ℝ, Half s ∧ lab i = s ∧ lab (i+23) = s - Qval ∧ period (i+23) = period i + 1) ∨
    (∃ s : ℝ, Half s ∧ lab i = s - Qval ∧ lab (i+23) = s ∧ period (i+23) = period i) := by
  have a := lab_unroll i
  have b := lab_unroll (i+23)
  rw [loc_anti] at b
  rcases lab_pair i with ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    refine ⟨_, Half.of_pos (lab_mesh i) h, rfl, h', ?_⟩
    have ht : (period (i+23) : ℝ) = (period i : ℝ) + 1 := by linarith
    exact_mod_cast ht
  · right
    refine ⟨_, Half.of_neg (lab_mesh i) h, by ring, h', ?_⟩
    have ht : (period (i+23) : ℝ) = (period i : ℝ) := by linarith
    exact_mod_cast ht

end C95.Turn
