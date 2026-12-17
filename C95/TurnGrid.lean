module

public import C95.Sec3_4_Lift

/-! An integer indexing of the 44 labels used to compare the two orientations.
The mesh on which Qian's initial tracking is defined contains these labels. -/
@[expose] public section
noncomputable section
namespace C95.Turn

/-- Steps have length two except at zero and the cut. -/
def g (i : ℤ) := 2*i-44+i/22+(i/22)
def lab (i : ℤ) : ℝ := g (i%44)
def period (i : ℤ) : ℤ := i / 44
def loc (i : ℤ) : ℝ := g i

private theorem step (i : ℤ) : g i + 2 ≤ g (i+1) ∧ g (i+1) ≤ g i + 4 := by
  have d : i/22 ≤ (i+1)/22 ∧ (i+1)/22 ≤ i/22+1 := by omega
  have e : (i)/22 ≤ ((i+1))/22 ∧ ((i+1))/22 ≤ (i)/22+1 := by omega
  unfold g
  constructor <;> linarith

private theorem inc {i j : ℤ} (h : i ≤ j) : g i + 2*(j-i) ≤ g j := by
  have d : i/22 ≤ j/22 := by omega
  have e : (i)/22 ≤ (j)/22 := by omega
  unfold g
  linarith

private theorem anti (i : ℤ) : g (i+22) = g i + 46 := by
  have d : (i+22)/22 = i/22+1 := by omega
  have e : ((i+22))/22 = (i)/22+1 := by omega
  unfold g
  linarith

private theorem edge {i : ℤ} (h : i % 44 ≠ 43) :
    (g (i%44)+2 ≤ g ((i+1)%44) ∧ g ((i+1)%44) ≤ g (i%44)+2) ∨
    (g (i%44) = -2 ∧ g ((i+1)%44) = 2) := by
  rw [show (i+1)%44=i%44+1 by omega]
  by_cases d : i%44 = 21
  · right; norm_num [d,g]
  have a : (i%44+1)/22 = (i%44)/22 := by omega
  have b := step (i%44)
  left
  refine ⟨b.1,?_⟩
  have e : ((i%44+1))/22 ≤ ((i%44))/22+1 := by omega
  unfold g
  linarith

theorem lab_mesh (i : ℤ) : Mesh (lab i) := by
  have h : 2 ≤ |g (i%44)| ∧ |g (i%44)| ≤ 44 := by
    have a : g 0 = -44 ∧ g 21 = -2 ∧ g 22 = 2 ∧ g 43 = 44 := by norm_num [g]
    have hm : 0 ≤ i%44 ∧ i%44 ≤ 43 := by omega
    have u := inc hm.1
    have v := inc (show i%44 ≤ 43 by omega)
    rw [le_abs,abs_le]
    rcases le_or_gt (i%44) 21 with h|h
    · have y := inc h
      exact ⟨.inr (by linarith),by constructor <;> linarith⟩
    have y := inc (show 22 ≤ i%44 by omega)
    exact ⟨.inl (by linarith),by constructor <;> linarith⟩
  refine ⟨?_, OnMesh.int _⟩
  change 2 ≤ |lab i| ∧ |lab i| ≤ Qval - 2
  unfold lab Qval
  norm_num
  exact_mod_cast h

theorem lab_extreme (i : ℤ) : |lab i| ≤ Qval-4 ∨ |lab i|=Qval-2 := by
  have h : |g (i%44)| ≤ 42 ∨ |g (i%44)|=44 := by
    have v : 0 ≤ i%44 ∧ i%44 ≤ 43 := by omega
    rw [abs_le,abs_eq (by norm_num : (0:ℤ) ≤ 44)]
    unfold g
    omega
  unfold lab Qval
  norm_num
  exact_mod_cast h

theorem lab_unroll (i : ℤ) : lab i + (period i : ℝ) * Hval = loc i := by
  have h : g (i%44) + (i/44)*92 = g i := by
    have u : i/22 = (i%44)/22+2*(i/44) := by omega
    have v : (i)/22 = ((i%44))/22+2*(i/44) := by omega
    have e : i = i%44+44*(i/44) := by omega
    unfold g
    linarith
  unfold lab period Hval loc
  exact_mod_cast h

@[simp] theorem lab_period (i : ℤ) : lab (i + 44) = lab i := by
  unfold lab
  rw [show (i + 44) % 44 = i % 44 by omega]

@[simp] theorem period_succ (i : ℤ) : period (i + 44) = period i + 1 := by
  unfold period
  omega

theorem lab_next {i : ℤ} (h : i % 44 ≠ 43) :
    lab i + 2 ≤ lab (i+1) ∧ lab (i+1) ≤ lab i + 4 := by
  have e : g (i%44)+2 ≤ g ((i+1)%44) ∧ g ((i+1)%44) ≤ g (i%44)+4 := by
    rw [show (i+1)%44=i%44+1 by omega]
    exact step _
  unfold lab
  exact_mod_cast e

theorem lab_cut {i : ℤ} (h : i % 44 = 43) :
    lab i = 44 ∧ lab (i+1) = -44 ∧ lab (i+22) = -2 ∧ lab (i+1+22) = 2 := by
  have h1 : (i+1) % 44 = 0 := by omega
  have h2 : (i+22) % 44 = 21 := by omega
  have h3 : (i+1+22) % 44 = 22 := by omega
  norm_num [lab,g,h,h1,h2,h3]

theorem period_next {i : ℤ} (h : i % 44 ≠ 43) : period (i+1) = period i := by
  unfold period
  omega

theorem period_cut {i : ℤ} (h : i % 44 = 43) : period (i+1) = period i + 1 := by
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

theorem loc_near {i j : ℤ} (h : i+21 ≤ j) (e : j ≤ i+22) :
    Qval-4 ≤ loc j - loc i ∧ loc j - loc i ≤ Qval := by
  have a : 42 ≤ g j - g i ∧ g j - g i ≤ 46 := by
    have u := inc e
    have v := inc h
    have z := step (i+21)
    rw [show i+21+1=i+22 by ring] at z
    constructor <;> linarith [anti i]
  rw [show Qval-4=(42:ℝ) by norm_num [Qval]]
  unfold loc Qval
  exact_mod_cast a

theorem loc_far {i j : ℤ} (h : i+22 ≤ j) (e : j ≤ i+41) :
    Qval ≤ loc j - loc i ∧ loc j - loc i ≤ 86 := by
  have a : 46 ≤ g j - g i ∧ g j - g i ≤ 86 := by
    have u := inc (show j ≤ i+22+22 by omega)
    constructor <;> linarith [inc h,anti i,anti (i+22)]
  unfold loc Qval
  exact_mod_cast a

theorem loc_anti (i : ℤ) : loc (i+22) = loc i + Qval := by
  have h : g (i+22) = g i + 46 := anti i
  unfold loc Qval
  exact_mod_cast h

theorem lab_anti (i : ℤ) : |lab (i+22) - lab i| = Qval := by
  have e : |g ((i+22)%44) - g (i%44)| = 46 := by
    rw [abs_eq (by norm_num : (0:ℤ) ≤ 46)]
    by_cases h : i%44 < 22
    · rw [show (i+22)%44=i%44+22 by omega,anti]
      left;ring
    rw [show i%44=(i+22)%44+22 by omega,anti]
    right; ring
  unfold lab Qval
  exact_mod_cast e

theorem lab_space {i : ℤ} (h : i % 44 ≠ 43) :
    (lab i + 2 ≤ lab (i+1) ∧ lab (i+1) ≤ lab i + 2) ∨ (lab i = -2 ∧ lab (i+1) = 2) := by
  have e : (g (i%44)+2 ≤ g ((i+1)%44) ∧ g ((i+1)%44) ≤ g (i%44)+2) ∨ (g (i%44) = -2 ∧ g ((i+1)%44) = 2) := by
    exact edge h
  unfold lab
  exact_mod_cast e

theorem lab_pair (i : ℤ) :
    (lab i > 0 ∧ lab (i+22) = lab i - Qval) ∨
      (lab i < 0 ∧ lab (i+22) = lab i + Qval) := by
  have a := (lab_mesh i).1
  have b := (lab_mesh (i+22)).1
  rcases a.cases with ha | ha
  · left
    rcases b.cases with hb | hb <;>
      rcases le_total (lab (i+22)) (lab i) with hc | hc
    all_goals
      have h := lab_anti i
      first | rw [abs_of_nonpos (sub_nonpos.mpr hc)] at h
            | rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
      constructor <;> linarith
  · right
    rcases b.cases with hb | hb <;>
      rcases le_total (lab (i+22)) (lab i) with hc | hc
    all_goals
      have h := lab_anti i
      first | rw [abs_of_nonpos (sub_nonpos.mpr hc)] at h
            | rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
      constructor <;> linarith

theorem lab_split (i : ℤ) :
    (∃ s : ℝ, Half s ∧ lab i = s ∧ lab (i+22) = s - Qval ∧ period (i+22) = period i + 1) ∨
    (∃ s : ℝ, Half s ∧ lab i = s - Qval ∧ lab (i+22) = s ∧ period (i+22) = period i) := by
  have a := lab_unroll i
  have b := lab_unroll (i+22)
  rw [loc_anti] at b
  rcases lab_pair i with ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    refine ⟨_, Half.of_pos (lab_mesh i) h, rfl, h', ?_⟩
    have ht : (period (i+22) : ℝ) = (period i : ℝ) + 1 := by linarith
    exact_mod_cast ht
  · right
    refine ⟨_, Half.of_neg (lab_mesh i) h, by ring, h', ?_⟩
    have ht : (period (i+22) : ℝ) = (period i : ℝ) := by linarith
    exact_mod_cast ht

end C95.Turn
