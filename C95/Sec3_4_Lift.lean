/-
Derived from Jing Qian, C95 (2026), revision 0e56915.
MIT license, reproduced in LICENSE.
This adaptation changes the numerical calibration and replaces the span and orientation argument.
-/
module

public import C95.TurnFoldLarge

/-! §§3–4. The two odd cycles, a fixed mesh history, and the two lifts.
All comparisons of projected heights use the same history and the same lifts. -/
@[expose] public section
noncomputable section

namespace C95

-- The common choice uses existence of forcing witnesses and hence
-- supports the entire two intervals. No finite set of starting heights
-- is required. The winding argument later selects finitely many of them.
def OnMesh (_t : ℝ) : Prop := True
def Mesh (t : ℝ) : Prop := Label t ∧ OnMesh t
def InnerMesh (t : ℝ) : Prop := 10 ≤ |t| ∧ |t| ≤ Qval - 10

theorem OnMesh.int (j : ℤ) : OnMesh j := trivial
theorem OnMesh.sub {s t : ℝ} (_hs : OnMesh s) (_ht : OnMesh t) : OnMesh (s - t) := trivial
theorem OnMesh.add {s t : ℝ} (_hs : OnMesh s) (_ht : OnMesh t) : OnMesh (s + t) := trivial
theorem mesh_Q : OnMesh Qval := trivial

def MeshIdx := {t : ℝ // Label t}
namespace MeshIdx
def valR (j : MeshIdx) : ℝ := j.val
theorem mesh (j : MeshIdx) : Mesh j.valR := ⟨j.property,trivial⟩
theorem mem_iff {t : ℝ} : (∃ j : MeshIdx, j.valR = t) ↔ Mesh t := by
  constructor
  · rintro ⟨j,rfl⟩; exact j.mesh
  · exact fun h => ⟨⟨_,h.1⟩,rfl⟩
theorem injective : Function.Injective valR := fun _ _ e => Subtype.ext e
end MeshIdx

def Half (s : ℝ) : Prop := (2 ≤ s ∧ s ≤ Qval - 2) ∧ OnMesh s

namespace Half
variable {s : ℝ}
theorem pos (h : Half s) : 0 < s := by linarith [h.1]
theorem mesh (h : Half s) : Mesh s := ⟨by simpa [Label, abs_of_pos h.pos] using h.1, h.2⟩
theorem other (h : Half s) : Mesh (s - Qval) := by
  refine ⟨?_, h.2.sub mesh_Q⟩
  rw [Label, abs_of_neg (by linarith [h.1])]
  constructor <;> linarith [h.1]
theorem of_neg (h : Mesh s) (hn : s < 0) : Half (s + Qval) := by
  have ht := h.1
  rw [Label, abs_of_neg hn] at ht
  exact ⟨⟨by linarith, by linarith⟩, h.2.add mesh_Q⟩
theorem of_pos (h : Mesh s) (hp : 0 < s) : Half s :=
  ⟨by simpa [Label, abs_of_pos hp] using h.1, h.2⟩
theorem left : Half 2 := ⟨by norm_num [Qval], by simpa using OnMesh.int 2⟩
theorem right : Half (Qval - 2) := ⟨by norm_num [Qval], mesh_Q.sub left.2⟩
theorem mid : Half (Qval / 2) := ⟨by norm_num [Qval], by
  convert OnMesh.int 24 using 1; norm_num [Qval]⟩
end Half

theorem Mesh.antipode {t : ℝ} (ht : Mesh t) :
    Mesh (if 0 < t then t - Qval else t + Qval) := by
  split
  · exact (Half.of_pos ht ‹_›).other
  · exact (Half.of_neg ht (by rcases ht.1.cases with h | h <;> linarith)).mesh

/-! ### A common indexing of the reflected, reversed cycles -/

abbrev M : ℕ := 45
abbrev OddIdx := Fin M

def cycNext (i : OddIdx) : OddIdx :=
  if h : i.val + 1 < M then ⟨i.val + 1, h⟩ else 0

theorem cycNext_bijective : Function.Bijective cycNext := by
  suffices h : Function.Injective cycNext from ⟨h, Finite.surjective_of_injective h⟩
  intro i j e
  apply Fin.ext
  have h := congrArg Fin.val e
  simp only [cycNext] at h
  split at h <;> split at h <;> simp only [Fin.val_zero] at h <;> omega

theorem sum_next_sub (f : OddIdx → ℝ) : ∑ i, (f (cycNext i) - f i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_bijective _ cycNext_bijective (by simp) (fun _ _ => rfl)

/-- Index zero is the tail of the exceptional edge on each cycle.
`true` selects the positive cycle and `false` the negative cycle. -/
def oddInt (pos : Bool) (i : OddIdx) : ℤ :=
  if i.val = 0 then (if pos then 2 else -46)
  else if i.val % 2 = (if pos then 1 else 0) then (if pos then 47 else 48) - (i.val : ℤ)
  else (if pos then -2 else -1) - (i.val : ℤ)

def oddCycle (pos : Bool) (i : OddIdx) : ℝ := oddInt pos i
abbrev posCycle := oddCycle true
abbrev negCycle := oddCycle false

theorem odd_mesh (pos : Bool) (i : OddIdx) : Mesh (oddCycle pos i) := by
  have hi : i.val < 45 := i.isLt
  have h : 2 ≤ |oddInt pos i| ∧ |oddInt pos i| ≤ 46 := by
    rw [le_abs, abs_le]
    unfold oddInt
    cases pos <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      split_ifs <;> omega
  refine ⟨?_, OnMesh.int _⟩
  norm_num [Label, Qval, oddCycle]
  exact_mod_cast h

theorem odd_injective (pos : Bool) : Function.Injective (oddCycle pos) := by
  intro i j e
  apply Fin.ext
  have h : oddInt pos i = oddInt pos j := Int.cast_injective e
  have hi : i.val < 45 := i.isLt
  have hj : j.val < 45 := j.isLt
  unfold oddInt at h
  cases pos <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
    split_ifs at h <;> omega

def oddReverse (i : OddIdx) : OddIdx :=
  ⟨if i.val ≤ 1 then 1 - i.val else 46 - i.val, by unfold M; split <;> omega⟩

theorem neg_reflection (i : OddIdx) : negCycle i = -posCycle (oddReverse i) := by
  have hi : i.val < 45 := i.isLt
  suffices h : oddInt false i = -oddInt true (oddReverse i) by
    rw [negCycle, posCycle, oddCycle, oddCycle, h, Int.cast_neg]
  simp only [oddInt, oddReverse, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> omega

theorem oddReverse_next (i : OddIdx) : cycNext (oddReverse (cycNext i)) = oddReverse i := by
  have hi : i.val < 45 := i.isLt
  have hm : M = 45 := rfl
  have e (j : OddIdx) : (cycNext j).val = if j.val + 1 < M then j.val + 1 else 0 := by
    unfold cycNext; split <;> simp_all only [Fin.val_zero]
  have r (j : OddIdx) : (oddReverse j).val =
      if j.val ≤ 1 then 1 - j.val else 46 - j.val := rfl
  apply Fin.ext
  simp only [e, r]
  split_ifs <;> omega

theorem odd_exception :
    posCycle 0 = 2 ∧ posCycle (cycNext 0) = Qval - 2 ∧
    negCycle 0 = -Qval + 2 ∧ negCycle (cycNext 0) = -2 := by
  norm_num [oddCycle, posCycle, negCycle, oddInt, cycNext, M, Qval]

theorem cross_antipodes :
    posCycle 0 - negCycle 0 = Qval ∧ posCycle (cycNext 0) - negCycle (cycNext 0) = Qval := by
  obtain ⟨a, b, c, d⟩ := odd_exception
  constructor <;> linarith

/-- The nonexceptional steps are either a wrap or a step across zero. -/
def Across (x y : ℝ) : Prop :=
  (0 < x ∧ y < 0 ∧ y = x - Qval - 2) ∨ (x < 0 ∧ 0 < y ∧ y = x + Qval)

theorem odd_across (pos : Bool) {i : OddIdx} (hi : i ≠ 0) :
    Across (oddCycle pos i) (oddCycle pos (cycNext i)) := by
  have h : (0 < oddInt pos i ∧ oddInt pos (cycNext i) < 0 ∧
      oddInt pos (cycNext i) = oddInt pos i - 48 - 2) ∨
      (oddInt pos i < 0 ∧ 0 < oddInt pos (cycNext i) ∧
      oddInt pos (cycNext i) = oddInt pos i + 48) := by
    have hlt : i.val < 45 := i.isLt
    have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hm : M = 45 := rfl
    unfold cycNext
    split <;> cases pos <;>
      simp only [oddInt, Fin.val_zero, Bool.false_eq_true, ite_true, ite_false] <;>
      split_ifs <;> (first | contradiction | omega)
  unfold Across oddCycle Qval
  exact_mod_cast h

/-- The 22 pairs are indexed in decreasing order of their even label. -/
theorem posCycle_pair (j : Fin 22) :
    let i : OddIdx := ⟨2 * j.val + 1, by unfold M; omega⟩
    let p : ℝ := Qval - 2 - 2 * j.val
    posCycle i = p ∧ posCycle (cycNext i) = p - Qval - 2 ∧
      posCycle (cycNext (cycNext i)) = p - 2 := by
  intro i p
  have e : posCycle i = p := by
    have h : oddInt true i = 46 - 2 * (j.val : ℤ) := by
      simp only [i, oddInt, ite_true]
      split_ifs <;> first | contradiction | omega
    rw [posCycle, oddCycle, h]
    push_cast
    unfold p Qval
    ring
  have hp : 0 < p := by
    have hj : (j.val : ℝ) < 22 := by exact_mod_cast j.isLt
    unfold p
    linarith
  have he : i.val = 2 * j.val + 1 := rfl
  have hi : i.val + 1 < M := by unfold M; omega
  have hn : (cycNext i).val = i.val + 1 := by rw [cycNext, dite_eq_left hi]
  have h₁ : Across (posCycle i) (posCycle (cycNext i)) :=
    odd_across true (fun h => by have : i.val = 0 := congrArg Fin.val h; omega)
  have h₂ : Across (posCycle (cycNext i)) (posCycle (cycNext (cycNext i))) :=
    odd_across true (fun h => by have : (cycNext i).val = 0 := congrArg Fin.val h; omega)
  rw [e] at h₁
  obtain ⟨_, hn, h⟩ := h₁.resolve_right (fun h => hp.asymm h.1)
  obtain ⟨_, _, h'⟩ := h₂.resolve_left (fun h => hn.asymm h.1)
  exact ⟨e, h, by linarith⟩

theorem Across.spec {x y : ℝ} (h : Across x y) :
    x * y < 0 ∧ (|x| + |y| = Qval + 2 ∨ |x| + |y| = Qval) ∧ Qval - 2 ≤ rho (x - y) := by
  have hr : |x - y| = Qval + 2 ∨ |x - y| = Qval := by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · left; rw [abs_of_pos (by linarith)]; linarith
    · right; rw [abs_of_neg (by linarith)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩
    · exact mul_neg_of_pos_of_neg a b
    · exact mul_neg_of_neg_of_pos a b
  · rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · rw [abs_of_pos a, abs_of_neg b]; left; linarith
    · rw [abs_of_neg a, abs_of_pos b]; right; linarith
  · rw [rho_eq_min (by rcases hr with h | h <;> linarith)]
    rcases hr with h | h <;> rw [h] <;> norm_num [Hval, Qval]

theorem Across.dist {x y : ℝ} (h : Across x y) :
    Qval ≤ |x-y| ∧ |x-y| ≤ Qval+2 := by
  rcases h with ⟨_, _, e⟩ | ⟨_, _, e⟩
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith

def wrapBit (x y : ℝ) : ℤ := if 0 < x ∧ y < 0 then 1 else 0

def oddStep (pos : Bool) (i : OddIdx) : ℝ :=
  if i = 0 then qval else
  Qval - 2 * (wrapBit (oddCycle pos i) (oddCycle pos (cycNext i)) : ℝ)

theorem odd_step_bounds (pos : Bool) (i : OddIdx) :
    qval ≤ oddStep pos i ∧ oddStep pos i ≤ Qval := by
  unfold oddStep wrapBit
  split_ifs <;> norm_num [qval, Qval]

theorem odd_step_eq (pos : Bool) (i : OddIdx) :
    oddCycle pos (cycNext i) - oddCycle pos i +
      (wrapBit (oddCycle pos i) (oddCycle pos (cycNext i)) : ℝ) * Hval = oddStep pos i := by
  by_cases h : i = 0
  · subst i
    obtain ⟨a, b, c, d⟩ := odd_exception
    unfold posCycle at a b
    unfold negCycle at c d
    cases pos <;> norm_num [oddStep, wrapBit, a, b, c, d, Qval, Hval, qval]
  rw [oddStep, ite_eq_right h, wrapBit]
  rcases odd_across pos h with ⟨a, b, e⟩ | ⟨a, b, e⟩
  · rw [ite_eq_left ⟨a, b⟩, Int.cast_one]; linarith
  · rw [ite_eq_right (by simp [a.not_gt]), Int.cast_zero]; linarith

theorem sum_wrap (pos : Bool) :
    (∑ i, (wrapBit (oddCycle pos i) (oddCycle pos (cycNext i)) : ℝ)) = 22 := by
  let c (i : OddIdx) := (wrapBit (oddCycle pos i) (oddCycle pos (cycNext i)) : ℝ)
  have h : (∑ i, c i) * Hval = ∑ i, oddStep pos i := by
    simp_rw [← odd_step_eq pos]
    rw [Finset.sum_add_distrib, sum_next_sub, zero_add, ← Finset.sum_mul]
  have e (i : OddIdx) : oddStep pos i = Qval - 2 * c i + (if i = 0 then qval - Qval else 0) := by
    by_cases hi : i = 0
    · subst i
      have hz : c 0 = 0 := by
        cases pos <;> norm_num [c, wrapBit, oddCycle, oddInt, cycNext, M]
      rw [oddStep, ite_eq_left rfl, ite_eq_left rfl, hz]
      ring
    · simp [oddStep, hi, c]
  simp_rw [e] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, nsmul_eq_mul] at h
  change (∑ i, c i) = 22
  norm_num [M, Qval, qval, Hval] at h
  linarith

namespace TwoRefContext
variable (C : TwoRefContext) {i : ℕ} {s t p z : ℝ}

/-! ### Short side. The isomorphism reversing the cycle is not used on paths. -/

private def Apart (p z : ℝ) : Prop :=
  (p < -Qval + Tval + 6 ∧ Qval - Tval - 6 < z) ∨
  (Qval - Tval - 6 < p ∧ z < -Qval + Tval + 6)

private def Together (p z : ℝ) : Prop :=
  (p < -Qval + Tval + 6 ∧ z < -Qval + Tval + 6) ∨
  (Qval - Tval - 6 < p ∧ Qval - Tval - 6 < z)

private theorem alternate (X : OddIdx → ℝ) (h : ∀ i, i ≠ 0 → Apart (X i) (X (cycNext i))) :
    Together (X 0) (X (cycNext 0)) := by
  let j (m : ℕ) (hm : m ≤ 22) : OddIdx :=
    if he : 2 * m + 1 < M then ⟨2 * m + 1, he⟩ else 0
  have step (m : ℕ) (hm : m < 22) : Together (X (j (m + 1) hm)) (X (j m hm.le)) := by
    let k : OddIdx := ⟨2 * m + 2, by unfold M; omega⟩
    have e : cycNext (j m hm.le) = k := by
      simp [cycNext, j, k, show 2 * m + 1 < M by unfold M; omega,
        show 2 * m + 1 + 1 < M by unfold M; omega]
    have e' : cycNext k = j (m + 1) hm := by
      simp only [cycNext, j, k, Nat.mul_succ]
    have ha := h (j m hm.le) (by simp [j, show 2 * m + 1 < M by unfold M; omega, Fin.ext_iff])
    have hb := h k (by simp [k, Fin.ext_iff])
    rw [e] at ha
    rw [e'] at hb
    rcases ha with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hb with ⟨c, d⟩ | ⟨c, d⟩
    · exfalso; linarith
    · exact .inl ⟨d, a⟩
    · exact .inr ⟨d, a⟩
    · exfalso; linarith
  have chain (m : ℕ) (hm : m ≤ 22) : Together (X (j m hm)) (X (cycNext 0)) := by
    induction m with
    | zero =>
      rcases step 0 (by decide) with ⟨_, b⟩ | ⟨_, b⟩
      · exact .inl ⟨b, b⟩
      · exact .inr ⟨b, b⟩
    | succ m ih =>
      rcases step m hm with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases ih (by omega) with ⟨c, d⟩ | ⟨c, d⟩
      · exact .inl ⟨a, d⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact .inr ⟨a, d⟩
  exact chain 22 le_rfl

/-- For the short cap and a crossing of length Q to Q+2 the signed
error of an outer end is bounded by -f and 4, respectively. -/
private theorem short_cost (hi : i ≤ C.n) (hs : Label s) (_ht : Label t)
    (ho : s*t ≤ 0) (hd : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2)
    (hp : C.Prefix i s p) (hc : C.Controlled U_short i s p)
    (hz : C.Bridged i t z) :
    Qval-6 < |z-p| := by
  obtain ⟨y,hy,ce⟩ := C.controlled_continuation hi hs short_valid hp hc
  have whole : Strip C.body (C.w+s) y := by simpa using hp.append hy
  have h := C.splice hz hy
  have p₂ := C.f_add_r
  have p₃ := C.f_lt
  have p₄ := C.r_lt
  apply lt_of_le_of_lt _ h
  rw [C.phi_eq_min, le_min_iff]
  rcases C.endpoint_alternative whole with a|a
  · have b := abs_le.mp (abs_abs_sub_abs_le (t+y) (t-s))
    rw [show t+y-(t-s) = s+y by ring, abs_sub_comm t s] at b
    constructor <;> linarith
  have b := C.outer_accuracy hs hy.2 ce a
  have U := (C.short_budget hs).2
  rcases hs.cases with g|g
  · have pos : 0 < s := by linarith
    have neg : t ≤ 0 := nonpos_of_mul_nonpos_right ho pos
    simp only [sgn, ite_eq_left pos, one_mul] at b
    rw [abs_of_pos (by linarith : 0<s-t)] at hd
    rw [abs_of_pos (by linarith : 0<t+y)]
    constructor <;> linarith
  · have neg : s < 0 := by linarith
    have pos : 0 ≤ t := by
      by_contra! a
      exact ho.not_gt (mul_pos_of_neg_of_neg neg a)
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at b
    rw [abs_of_neg (by linarith : s-t < 0)] at hd
    rw [abs_of_neg (by linarith : t+y<0)]
    constructor <;> linarith

private theorem main_seven (hi : i ≤ C.n) (hs : Label s) (_ht : Label t)
    (ho : s*t ≤ 0) (hd : |s-t| = Qval) (hf : 0 < C.f)
    (hp : C.Prefix i s p) (hc : C.Controlled C.U_main i s p)
    (hz : C.Bridged i t z) :
    Qval-6-C.f < |z-p| := by
  obtain ⟨y,hy,ce⟩ := C.controlled_continuation hi hs C.main_valid hp hc
  have whole : Strip C.body (C.w+s) y := by simpa using hp.append hy
  have h := C.splice hz hy
  have p₂ := C.f_add_r
  have p₃ := C.f_lt
  have p₄ := C.r_lt
  apply lt_of_le_of_lt _ h
  rw [C.phi_eq_min, le_min_iff]
  rcases C.endpoint_alternative whole with a|a
  · have b := abs_le.mp (abs_abs_sub_abs_le (t+y) (t-s))
    rw [show t+y-(t-s) = s+y by ring, abs_sub_comm t s] at b
    constructor <;> linarith
  have b := C.outer_accuracy hs hy.2 ce a
  have U := (C.main_budget hs).2
  rcases hs.cases with g|g
  · have pos : 0 < s := by linarith
    have neg : t ≤ 0 := nonpos_of_mul_nonpos_right ho pos
    simp only [sgn, ite_eq_left pos, one_mul] at b
    rw [abs_of_pos (by linarith : 0<s-t)] at hd
    rw [abs_of_pos (by linarith : 0<t+y)]
    constructor <;> linarith
  · have neg : s < 0 := by linarith
    have pos : 0 ≤ t := by
      by_contra! a
      exact ho.not_gt (mul_pos_of_neg_of_neg neg a)
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at b
    rw [abs_of_neg (by linarith : s-t < 0)] at hd
    rw [abs_of_neg (by linarith : t+y<0)]
    constructor <;> linarith

private theorem short_apart (hi : i < C.n)
    (hd : 20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval)
    (hp : C.Track U_short i s p) (hz : C.Track U_short i t z)
    (ho : t * s ≤ 0) (hr : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2) : Apart p z := by
  have h := C.short_cost hi.le hp.label hz.label (by rwa [mul_comm]) hr hp.path hp.control hz.path.bridge
  rw [abs_sub_comm] at h
  have hb : Qval-6 < |(|p-z|-C.body[i].size)| := by
    rcases C.inward_choice hi short_valid hp hz with ⟨b,hin,hc⟩|⟨b,hin,hc⟩
    · rw [abs_sub_comm p z, ← bridge_distance _ hin]
      exact C.short_cost hi hp.label hz.label (by rwa [mul_comm]) hr
        (C.prefix_step hi hp.path hc.1) hc.2 (C.bridge_step hi hz.path (!b))
    rw [← bridge_distance _ hin]
    exact C.short_cost hi hz.label hp.label ho (by rwa [abs_sub_comm])
      (C.prefix_step hi hz.path hc.1) hc.2 (C.bridge_step hi hp.path (!b))
  have hg : C.body[i].size + Qval - 6 < |p - z| := by
    rcases lt_abs.mp hb with hb | hb <;> linarith
  have a := hp.path.2.bounds
  have b := hz.path.2.bounds
  rcases lt_abs.mp hg with hg | hg
  · right; constructor <;> linarith
  · left; constructor <;> linarith

/-- Follow the reference until control returns. If no control is
recovered, the reference translated by the original signed offset g
stays in the strip all the way to the terminal vertex. -/
private theorem translated_or_control {g : ℝ} (hi : i ≤ C.n) (ht : Label t)
    (hp : C.Prefix i t p) (hg : |g| ≤ Nval - C.kappa U_short t)
    (hs : (0 ≤ g ∧ C.own t i ≤ p) ∨ (g ≤ 0 ∧ p ≤ C.own t i)) :
    (∃ Y, C.Suffix i p Y ∧ C.Controlled U_short C.n t Y) ∨
    (∃ Y, C.Suffix i p Y ∧ C.Suffix i (C.own t i + g) (C.own t C.n + g) ∧
        C.gap C.n t Y ≤ C.gap i t p) := by
  have hk : C.kappa U_short t ≤ Qval - 2 := (min_le_right _ _).trans short_valid.2
  have shift {j : ℕ} (hj : j ≤ C.n) {z : ℝ} (hz : InStrip z)
      (hb : ¬ C.Controlled U_short j t z)
      (hd : (0 ≤ g ∧ C.own t j ≤ z) ∨ (g ≤ 0 ∧ z ≤ C.own t j)) :
      InStrip (C.own t j + g) := by
    have hl : Nval - C.kappa U_short t < |z - C.own t j| := lt_of_not_ge hb
    have hm := ((C.own t).mem j hj).bounds
    rw [InStrip, abs_le]
    rcases hd with h | h <;> rcases lt_abs.mp hl with h' | h' <;>
      constructor <;> linarith [hz.bounds, abs_le.mp hg]
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    by_cases hc : C.Controlled U_short C.n t p
    · exact .inl (C.controlled_continuation le_rfl ht short_valid hp hc)
    right
    refine ⟨p, ?_, ?_, le_rfl⟩
    · unfold Suffix n
      rw [List.drop_length]
      exact Run.nil hp.2
    · unfold Suffix n
      rw [List.drop_length]
      exact Run.nil (shift le_rfl hp.2 hc hs)
  | of_succ i hi ih =>
    by_cases hc : C.Controlled U_short i t p
    · exact .inl (C.controlled_continuation hi.le ht short_valid hp hc)
    have hl : Nval - C.kappa U_short t < C.gap i t p := lt_of_not_ge hc
    obtain ⟨b, hb, _, hgap⟩ := C.follow_step (t := t) (K := Nval - C.gap i t p) hi hp.2
      (by linarith) (by linarith)
    let z := p + C.body[i].step b
    have hpre : C.Prefix (i+1) t z := C.prefix_step hi hp hb
    have extend {y : ℝ} (hy : C.Suffix (i+1) z y) : C.Suffix i p y := by
      unfold Suffix
      rw [List.drop_eq_getElem_cons hi]
      exact Run.cons hp.2 b hy
    by_cases hn : C.Controlled U_short (i+1) t z
    · obtain ⟨Y, hY, ht'⟩ := C.controlled_continuation hi ht short_valid hpre hn
      exact .inl ⟨Y, extend hY, ht'⟩
    have hside : (0 ≤ g ∧ C.own t (i+1) ≤ z) ∨ (g ≤ 0 ∧ z ≤ C.own t (i+1)) := by
      have hv : Nval - C.kappa U_short t < |z - C.own t (i+1)| := lt_of_not_ge hn
      have bounds (c : Bool) : -C.body[i].u ≤ C.body[i].step c ∧
          C.body[i].step c ≤ C.body[i].v := by
        cases c <;> simp only [Row.step_down, Row.step_up] <;>
          constructor <;> linarith [C.body[i].hu, C.body[i].hv]
      have hu := bounds b
      have hr := bounds (C.refBit t i hi)
      have hd := (C.size_bounds i hi).2
      unfold Row.size at hd
      unfold gap at hl
      have hz : z = p + C.body[i].step b := rfl
      have he := C.ref_step t hi
      rcases hs with ⟨h, hs⟩ | ⟨h, hs⟩
      · left
        refine ⟨h, ?_⟩
        rcases lt_abs.mp hl with l | l <;> rcases lt_abs.mp hv with v | v <;> linarith
      · right
        refine ⟨h, ?_⟩
        rcases lt_abs.mp hl with l | l <;> rcases lt_abs.mp hv with v | v <;> linarith
    rcases ih hpre hside with ⟨Y,hY,e⟩ | ⟨Y,hY,hT,hg'⟩
    · exact .inl ⟨Y, extend hY, e⟩
    right
    refine ⟨Y, extend hY, ?_, hg'.trans ?_⟩
    · unfold Suffix
      rw [List.drop_eq_getElem_cons hi]
      apply Run.cons (shift hi.le hp.2 hc hs) (C.refBit t i hi)
      rw [add_right_comm, ← C.ref_step t hi]
      exact hT
    · unfold z
      linarith

private theorem translated_suffix {B : ℝ} (hi : i < C.n) (hm : Hval - Tval ≤ C.body[i].size)
    (hp : C.Track U_short i t p) (hd : C.body[i].size ≤ Hval - 20)
    (hb : C.Budget U_short t B) {c : Bool} (hl : C.body[i].Legal p c) :
    ∃ Y, C.Suffix (i+1) (p + C.body[i].step c) Y ∧
      Accurate t Y B := by
  have hB := hb.1
  let g := p - C.own t i
  let z := p + C.body[i].step c
  have hpre : C.Prefix (i+1) t z := C.prefix_step hi hp.path hl
  have finish {Y : ℝ} (hy : C.Suffix (i+1) z Y) (hc : C.Controlled U_short C.n t Y) :
      Accurate t Y B := by
    exact C.accurate_end hp.label (by simpa using hpre.append hy) hc hb.1 hb.2
  by_cases hc : C.Controlled U_short (i+1) t z
  · obtain ⟨Y, hy, he⟩ := C.controlled_continuation hi hp.label short_valid hpre hc
    exact ⟨Y, hy, finish hy he⟩
  obtain ⟨hbit, horder, hgap⟩ := C.outward hi
    (C.gap_gt_kappa hi.le hp.label short_valid hp.path.bridge) hp.control c (lt_of_not_ge hc)
  have side : (0 ≤ g ∧ C.own t (i+1) ≤ z) ∨ (g ≤ 0 ∧ z ≤ C.own t (i+1)) := by
    rw [C.ref_step t hi, hbit]
    unfold z g
    cases c
    · change p < C.own t i at horder
      right
      rw [Bool.not_false, Row.step_up, Row.step_down]
      constructor <;> linarith [C.body[i].hu,C.body[i].hv]
    · change C.own t i < p at horder
      left
      rw [Bool.not_true, Row.step_up, Row.step_down]
      constructor <;> linarith [C.body[i].hu,C.body[i].hv]
  rcases C.translated_or_control (g := g) hi hp.label hpre hp.control side with
    ⟨Y, hy, he⟩ | ⟨Y, hy, hT, he⟩
  · exact ⟨Y, hy, finish hy he⟩
  refine ⟨Y, hy, ?_⟩
  have hcopy : C.Suffix i p (C.own t C.n + g) := by
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    apply Run.cons hp.path.2 (C.refBit t i hi)
    rw [C.ref_step t hi] at hT
    rw [show p + C.body[i].step (C.refBit t i hi) =
        C.own t i + C.body[i].step (C.refBit t i hi) + g by unfold g; ring]
    exact hT
  have h₁ := C.endpoint_alternative (by simpa using hp.path.append hcopy :
    Strip C.body (C.w + t) (C.own t C.n + g))
  have h₂ := C.endpoint_alternative (by simpa using hpre.append hy :
    Strip C.body (C.w + t) Y)
  have h₃ : |g| + C.body[i].size ≤ Nval := by
    rw [show |g| = C.gap i t p from rfl, ← hgap]
    exact strip_distance hpre.2 ((C.own t).mem _ hi)
  have h₄ : |Y - C.own t C.n| ≤ |g| + C.body[i].size := he.trans_eq hgap
  have h₅ := (C.A_bounds t).2
  have h₆ := C.f_lt
  have h₇ := C.r_lt
  have h₈ := hcopy.2.bounds
  have h₉ := hy.2.bounds
  rcases h₂ with h₂ | h₂
  · exact .inl (by linarith)
  right
  rw [abs_le]
  rw [abs_le] at h₄
  rcases hp.label.cases with ht | ht
  · have hpos : 0 < t := by linarith
    simp only [own, A, sgn, ite_eq_left hpos, one_mul] at h₁ h₄ h₅ h₈ ⊢
    have cent : |t + (C.P_neg C.n + g)| < C.r := by
      rcases h₁ with h₁ | h₁
      · exact h₁
      rcases lt_abs.mp h₁ with h | h <;> linarith [le_abs_self g]
    rw [abs_lt] at cent
    rw [abs_of_pos (by linarith : 0 < g)] at h₄
    rcases lt_abs.mp h₂ with h | h <;> constructor <;> linarith
  · have hneg : t < 0 := by linarith
    simp only [own, A, sgn, ite_eq_right hneg.not_gt, ite_eq_left hneg, neg_one_mul] at h₁ h₄ h₅ h₈ ⊢
    have cent : |t + (C.P_pos C.n + g)| < C.r := by
      rcases h₁ with h₁ | h₁
      · exact h₁
      rcases lt_abs.mp h₁ with h | h <;> linarith [neg_le_abs g]
    rw [abs_lt] at cent
    rw [abs_of_neg (by linarith : g < 0)] at h₄
    rcases lt_abs.mp h₂ with h | h <;> constructor <;> linarith

/-- The suffix at the first track can test the other prefix both before
and after the row. The second prefix can cross the row without staying
in the strip. -/
private structure Tests (u v p z m : ℝ) : Prop where
  gap : m < |p - z|
  down : u - 96 ≤ p → m < |p - z - (u + v)|
  up : p ≤ 96 - v → m < |p - z + (u + v)|

private theorem Tests.neg {u v m : ℝ} (h : Tests u v p z m) :
    Tests v u (-p) (-z) m := by
  constructor
  · rw [show -p - -z = -(p - z) by ring, abs_neg]; exact h.gap
  · intro hn
    rw [show -p - -z - (v + u) = -(p - z + (u + v)) by ring, abs_neg]
    exact h.up (by linarith)
  · intro hn
    rw [show -p - -z + (v + u) = -(p - z - (u + v)) by ring, abs_neg]
    exact h.down (by linarith)

/-- A signed test at label distance 80 uses the sum of the two slacks,
rather than twice an upper bound for the larger slack. -/
private theorem short_far {y : ℝ} (ht : Label t) (h : Strip C.body (C.w + t) y)
    (hy : Accurate t y 2) (hd : |t - s| = 80) (hr : 0 ≤ t * (t - s)) :
    14 ≤ C.Phi (s+y) := by
  have hf := C.f_lt
  have he := C.f_add_r
  have h₁ := C.r_lt
  rw [C.phi_eq_min,le_min_iff]
  rcases C.endpoint_alternative h with hc|ho
  · have a := abs_le.mp (abs_abs_sub_abs_le (s+y) (s-t))
    rw [show s+y-(s-t)=t+y by ring, abs_sub_comm s t, hd] at a
    constructor <;> linarith
  rcases hy with hy|hy
  · linarith
  rw [abs_le] at hy
  rcases ht.cases with g|g
  · have pos : 0 < t := by linarith
    have d : 0 ≤ t-s := nonneg_of_mul_nonneg_right hr pos
    rw [abs_of_nonneg d] at hd
    simp only [sgn, ite_eq_left pos, one_mul] at hy
    rw [abs_of_pos (by linarith : 0 < s+y)]
    rw [abs_of_pos (by linarith : 0 < t+y)] at ho
    constructor <;>linarith
  · have neg : t < 0 := by linarith
    have d : t-s ≤ 0 := by
      by_contra! hpos
      exact (mul_neg_of_neg_of_pos neg hpos).not_ge hr
    rw [abs_of_nonpos d] at hd
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at hy
    rw [abs_of_neg (by linarith : s+y < 0)]
    rw [abs_of_neg (by linarith : t+y < 0)] at ho
    constructor <;>linarith

private theorem short_tests {m b : ℝ} (hi : i < C.n)
    (hd : 20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval)
    (hp : C.Track U_short i t p) (hz : C.Prefix i s z)
    (hb : C.Budget U_short t b) (hdir : 0 ≤ t * (t - s))
    (hw : |t - s| ≤ Hval)
    (hm : m ≤ min |t - s| (Hval - |t - s|) - b - 2 ∨
      (|t - s| = 80 ∧ b = 2 ∧ m = 14)) :
    Tests C.body[i].u C.body[i].v p z m := by
  have test {j : ℕ} {a d y : ℝ} (h₁ : C.Prefix j t a) (h₂ : C.Bridged j s d)
      (h₃ : C.Suffix j a y) (hy : Accurate t y b) : m < |a-d| := by
    rw [abs_sub_comm]
    rcases hm with hm|⟨he,hb',hm'⟩
    · rw [← rho_eq_min hw] at hm
      exact hm.trans_lt (C.suffix_test hp.label hw hdir h₂ h₃ hy)
    rw [hm']
    rw [hb'] at hy
    exact (C.short_far hp.label (by simpa using h₁.append h₃) hy he hdir).trans_lt
      (C.splice h₂ h₃)
  have both (c : Bool) (hc : C.body[i].Legal p c) :
      m < |p + C.body[i].step c - (z + C.body[i].step (!c))| := by
    obtain ⟨y,hy,he⟩ := C.translated_suffix hi (by linarith) hp (by linarith) hb hc
    exact test (C.prefix_step hi hp.path hc) (C.bridge_step hi hz _) hy he
  constructor
  · obtain ⟨y,hy,he⟩ := C.accurate_suffix hi.le hp.label short_valid hp.path hp.control hb
    exact test hp.path hz.bridge hy he
  · intro hu
    have he := both false ((Row.legal_down hp.path.2).mpr hu)
    rw [Bool.not_false, Row.step_up, Row.step_down] at he
    convert he using 2
    ring
  · intro hv
    have he := both true ((Row.legal_up hp.path.2).mpr hv)
    rw [Bool.not_true, Row.step_up, Row.step_down] at he
    convert he using 2
    ring

private theorem Tests.above {u v m : ℝ} (h : Tests u v p z m) (hp : p ≤ 96 - v)
    (hz : p ≤ z) (hm : u+v ≤ 2*m) : p + (u+v) + m < z := by
  rcases lt_abs.mp h.gap with g|g <;>rcases lt_abs.mp (h.up hp) with a|a <;>linarith

private theorem Tests.below {u v m : ℝ} (h : Tests u v p z m) (hp : u - 96 ≤ p)
    (hz : z ≤ p) (hm : u+v ≤ 2*m) : z + (u+v) + m < p := by
  rcases lt_abs.mp h.gap with g|g <;>rcases lt_abs.mp (h.down hp) with a|a <;>linarith

/-- Two antipodes, one intermediate label, and the zero prefix obstruct
a short mark. The label of modulus 46 at L has small terminal deficit. -/
private theorem short_obstruction {u v L S T A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 54 ≤ u+v ∧ u+v ≤ 76)
    (ll : -96 ≤ L) (ls : -96 ≤ S) (ma : A ≤ 96) (mt : T ≤ 96) (mb : B ≤ 96) (mz : InStrip z)
    (hL : L < 0) (hS : S < 0) (hT : 0 < T) (hA : 0 < A) (hB : 0 < B)
    (la : Tests u v L A 44) (st : Tests u v S T 44)
    (low : Tests u v L S 40) (high : Tests u v T A 38)
    (mid : Tests u v B A 28) (lb : Tests u v L B 14)
    (lz : Tests u v L z 42) (bz : Tests u v B z 30) : False := by
  have lu : L ≤ 96-v := by linarith
  have qa := la.above lu (by linarith) (by linarith)
  have qt := st.above (by linarith) (by linarith) (by linarith)
  have sl : S < L := by
    by_contra! h
    linarith [low.above lu h (by linarith)]
  have l : S + 40 < L := by rcases lt_abs.mp low.gap with g|g <;>linarith
  have ud : L < u - 96 := by
    by_contra! h
    linarith [low.below h sl.le (by linarith)]
  have ta : T < A := by
    by_contra! h
    linarith [high.below (by linarith) h (by linarith)]
  have t : T + 38 < A := by rcases lt_abs.mp high.gap with g|g <;>linarith
  have qa' := high.above (by linarith) ta.le (by linarith)
  have d : u+v < 55 := by linarith
  have ba : B + 28 < A := by rcases lt_abs.mp mid.gap with g|g <;>linarith
  have qb := mid.above (by linarith) (by linarith) (by linarith)
  have bl : L+(u+v)+14 < B := by rcases lt_abs.mp (lb.up lu) with g|g <;>linarith
  have zl : L ≤ z := by
    by_contra! h
    rcases lt_abs.mp lz.gap with g|g <;>linarith [mz.bounds]
  have zfar := lz.above lu zl (by linarith)
  linarith [bz.above (by linarith) (by linarith) (by linarith), mz.bounds]

private theorem short_both {u v L S T A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 54 ≤ u+v ∧ u+v ≤ 76)
    (ll : InStrip L) (ls : InStrip S) (ma : InStrip A) (mt : InStrip T) (mb : InStrip B) (mz : InStrip z)
    (sides : (L < 0 ∧ S < 0 ∧ 0 < T ∧ 0 < A ∧ 0 < B) ∨
             (0 < L ∧ 0 < S ∧ T < 0 ∧ A < 0 ∧ B < 0))
    (la : Tests u v L A 44) (st : Tests u v S T 44)
    (low : Tests u v L S 40) (high : Tests u v T A 38)
    (mid : Tests u v B A 28) (lb : Tests u v L B 14)
    (lz : Tests u v L z 42) (bz : Tests u v B z 30) : False := by
  rcases sides with ⟨hl,hs,ht,ha,hb⟩|⟨hl,hs,ht,ha,hb⟩
  · exact short_obstruction hu hv hd ll.bounds.1 ls.bounds.1 ma.bounds.2 mt.bounds.2 mb.bounds.2 mz
      hl hs ht ha hb la st low high mid lb lz bz
  · exact short_obstruction hv hu (by rw [add_comm];exact hd)
      ll.neg.bounds.1 ls.neg.bounds.1 ma.neg.bounds.2 mt.neg.bounds.2 mb.neg.bounds.2 mz.neg
      (neg_lt_zero.mpr hl) (neg_lt_zero.mpr hs) (neg_pos.mpr ht)
      (neg_pos.mpr ha) (neg_pos.mpr hb)
      la.neg st.neg low.neg high.neg mid.neg lb.neg lz.neg bz.neg

private theorem short_walk (hi : i < C.n)
    (hd : 20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval)
    (tr : ∀ t, Label t → ∃ p, C.Track U_short i t p)
    {e : ℝ} (he : e = 1 ∨ e = -1)
    (hp : C.Track U_short i (e*2) p) (n : ℕ) (hn : n ≤ 22)
    (hz : C.Track U_short i (e*(2+2*n)) z) :
    (p < 0 ∧ z < 0) ∨ (0 < p ∧ 0 < z) := by
  induction n generalizing z with
  | zero =>
    obtain ⟨q,hq⟩ := tr (e*(-46)) (by rcases he with h|h <;>norm_num [Label,h,Qval])
    have a := C.short_apart hi hd hp hq (by rcases he with h|h <;>norm_num [h])
      (by rcases he with h|h <;>norm_num [h,Qval])
    simp only [Nat.cast_zero, mul_zero, add_zero] at hz
    have b := C.short_apart hi hd hz hq (by rcases he with h|h <;>norm_num [h])
      (by rcases he with h|h <;>norm_num [h,Qval])
    norm_num [Apart, Qval,Tval] at a b
    grind
  | succ n ih =>
    have lo : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have up : (n : ℝ) ≤ 21 := by exact_mod_cast (show n ≤ 21 by omega)
    obtain ⟨x,hx⟩ := tr (e*(2+2*n)) (by
      rcases he with h|h <;> rw [Label,abs_mul,h] <;>norm_num [Qval,abs_of_pos (by linarith : 0 < 2+2*(n:ℝ))] <;>linarith)
    obtain ⟨q,hq⟩ := tr (e*(-46+2*n)) (by
      rcases he with h|h <;> rw [Label,abs_mul,h] <;>norm_num [Qval,abs_of_neg (by linarith : -46+2*(n:ℝ) < 0)] <;>linarith)
    have a := C.short_apart hi hd hx hq
      (by rcases he with h|h <;>rw [h] <;>
          first | exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
                | exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (by rw [show e*(2+2*(n:ℝ))-e*(-46+2*n) = e*48 by ring]
          rcases he with h|h <;> norm_num [h,Qval])
    rw [Nat.cast_succ] at hz
    have b := C.short_apart hi hd hz hq
      (by rcases he with h|h <;>rw [h] <;>
          first | exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
                | exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (by rw [show e*(2+2*((n:ℝ)+1))-e*(-46+2*n) = e*50 by ring]
          rcases he with h|h <;> norm_num [h,Qval])
    have c := ih (by omega) hx
    norm_num [Apart,Qval,Tval] at a b
    grind

private theorem zero_prefix (hi : i ≤ C.n) : ∃ z, C.Prefix i 0 z := by
  induction i with
  | zero =>
    have mem : InStrip (C.w + 0) := by
      rw [add_zero]
      have h : |C.w| ≤ C.R := C.lastRow.abs_mid
      unfold InStrip
      have hR : |C.R - Qval| < 1 := C.near
      linarith [(abs_lt.mp hR).2]
    exact ⟨_, by unfold Prefix; rw [List.take_zero]; exact Run.nil mem⟩
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih (by omega)
    have h := Row.greedy (C.size_bounds i hi).2 hz.2
    rcases le_total z C.body[i].mid with e|e
    · exact ⟨_,C.prefix_step hi hz (h.1 e)⟩
    exact ⟨_,C.prefix_step hi hz (h.2 e)⟩

set_option maxHeartbeats 1300000 in
theorem no_short_marked_row (i : ℕ) (hi : i < C.n) :
    ¬ (20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval) := by
  intro hd
  obtain ⟨Y, hy⟩ := C.build_common_history MeshIdx.valR short_valid (fun j => j.mesh.1)
  have tr (t : ℝ) (ht : Label t) : ∃ p, C.Track U_short i t p :=
    ⟨_,hy.tracks _ hi.le ⟨t,ht⟩⟩
  obtain ⟨e,he,hsmall⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ C.A (e*46) ≤ 2 := by
    by_cases h : C.A (1*46) ≤ 2
    · exact ⟨1, .inl rfl, h⟩
    refine ⟨-1,.inr rfl,?_⟩
    have m : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2*C.f := C.total_deficit
    norm_num [A] at h ⊢
    linarith [C.f_lt]
  obtain ⟨L,hl⟩ := tr (e*46) (by rcases he with h|h <;>norm_num [h, Label,Qval])
  obtain ⟨S,hs⟩ := tr (e*2) (by rcases he with h|h <;>norm_num [h, Label,Qval])
  obtain ⟨T,ht⟩ := tr (-e*46) (by rcases he with h|h <;>norm_num [h, Label,Qval])
  obtain ⟨A,ha⟩ := tr (-e*2) (by rcases he with h|h <;>norm_num [h, Label,Qval])
  obtain ⟨B,hb⟩ := tr (-e*34) (by rcases he with h|h <;>norm_num [h, Label,Qval])
  obtain ⟨z,hz⟩ := C.zero_prefix hi.le
  have bal {t : ℝ} (h : |t| + C.A t ≤ 48) : C.Budget U_short t 2 := by
    rw [Budget,kappa,sub_le_comm,le_min_iff]
    unfold U_short
    exact ⟨le_rfl,by linarith [C.f_lt],by linarith⟩
  have bl := bal (t:=e*46) (by
    rw [show |e*46|=46 by rcases he with h|h <;>norm_num [h]];linarith)
  have bs := bal (t:=e*2) (by
    rw [show |e*2|=2 by rcases he with h|h <;>norm_num [h]];linarith [C.A_bounds (e*2),C.f_lt])
  have bb := bal (t:=-e*34) (by
    rw [show |-e*34|=34 by rcases he with h|h <;>norm_num [h]];linarith [C.A_bounds (-e*34),C.f_lt])
  refine short_both C.body[i].hu C.body[i].hv (by unfold Row.size at hd; constructor <;>linarith)
    hl.path.2 hs.path.2 ha.path.2 ht.path.2 hb.path.2 hz.2 ?_
    (C.short_tests hi hd hl ha.path bl ?_ ?_ ?_)
    (C.short_tests hi hd hs ht.path bs ?_ ?_ ?_)
    (C.short_tests hi hd hl hs.path bl ?_ ?_ ?_)
    (C.short_tests hi hd ht ha.path (C.short_budget ht.label) ?_ ?_ ?_)
    (C.short_tests hi hd hb ha.path bb ?_ ?_ ?_)
    (C.short_tests hi hd hl hb.path bl ?_ ?_ ?_)
    (C.short_tests hi hd hl hz bl ?_ ?_ ?_)
    (C.short_tests hi hd hb hz bb ?_ ?_ ?_)
  · have hen : -e = 1 ∨ -e = -1 := by rcases he with h|h <;>norm_num [h]
    have a := C.short_apart hi hd hl ha (by rcases he with h|h <;>norm_num [h])
      (by rcases he with h|h <;>norm_num [h,Qval])
    have b := C.short_walk hi hd tr he hs 22 (by decide)
      (z:=L) (by rw [show (2+2*(↑(22:ℕ):ℝ))=46 by norm_num];exact hl)
    have c := C.short_walk hi hd tr hen ha 22 (by decide)
      (z:=T) (by rw [show (2+2*(↑(22:ℕ):ℝ))=46 by norm_num];exact ht)
    have d := C.short_walk hi hd tr hen ha 16 (by decide)
      (z:=B) (by rw [show (2+2*(↑(16:ℕ):ℝ))=34 by norm_num];exact hb)
    norm_num [Apart,Qval,Tval] at a
    clear * - a b c d
    grind
  all_goals rcases he with h|h <;> norm_num [h, Hval, min_def]
end TwoRefContext

/-! ### The auxiliary step and its containing interval -/

def tau (a : Row) := a.size - Hval
def k (a : Row) := |tau a|
def W (a : Row) := Hval + k a
def p0 (a : Row) := min (Hval - a.v) (max 0 (a.u - Hval))
def projBit (a : Row) (p : ℝ) := decide (p < p0 a)
def projVal (a : Row) (p : ℝ) := p + a.step (projBit a p)

def projLo (a : Row) := if 0 ≤ tau a then p0 a - a.u else -Hval + a.v
def projHi (a : Row) := if 0 ≤ tau a then p0 a + a.v else Hval - a.u

section Projection
variable {a : Row} {p z : ℝ}

theorem p0_bounds (hd : a.size ≤ Nval) :
    a.u - Hval ≤ p0 a ∧ p0 a ≤ Hval - a.v := by
  unfold Row.size at hd
  exact ⟨le_min (by linarith) (le_max_right _ _), min_le_left _ _⟩

theorem p0_abs (a : Row) : |p0 a| ≤ max (tau a) 0 := by
  have h := le_max_left (tau a) 0
  have h' := le_max_right (tau a) 0
  rw [abs_le, p0]
  unfold tau Row.size at *
  exact ⟨le_min (by linarith [a.hu]) (le_max_of_le_left (by linarith)),
    min_le_of_right_le (max_le h' (by linarith [a.hv]))⟩

theorem p0_zero (ht : tau a < 0) : p0 a = 0 :=
  abs_eq_zero.mp (le_antisymm ((p0_abs a).trans (max_le ht.le le_rfl)) (abs_nonneg _))

theorem projBit_mono (a : Row) : TwoRefContext.NonIncreasing (projBit a) := by
  intro p z h
  simp only [projBit, decide_eq_true_eq]
  exact h.trans_lt

theorem proj_legal (hd : a.size ≤ Nval) (hp : InStrip p) :
    a.Legal p (projBit a p) := by
  obtain ⟨l, r⟩ := p0_bounds hd
  by_cases h : p < p0 a
  · simp only [projBit, decide_eq_true h]; exact (Row.legal_up hp).mpr (h.le.trans r)
  · simp only [projBit, decide_eq_false h]; exact (Row.legal_down hp).mpr (l.trans (le_of_not_gt h))

theorem width_bounds (a : Row) :
    a.size ≤ W a ∧ Nval - a.size ≤ W a ∧ 2 * (Hval + max (tau a) 0) = a.size + W a := by
  unfold W k tau
  rcases le_total 0 (a.size - Hval) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; constructor <;> [skip; constructor] <;> linarith
  · rw [abs_of_nonpos h, max_eq_right h]; constructor <;> [skip; constructor] <;> linarith

theorem proj_width (a : Row) : projHi a - projLo a = W a := by
  unfold projHi projLo W k
  split
  · rw [abs_of_nonneg ‹_›]; unfold tau Row.size; ring
  · rw [abs_of_neg (lt_of_not_ge ‹_›)]; unfold tau Row.size; ring

theorem proj_contained (hp : InStrip p) (a : Row) :
    projLo a ≤ projVal a p ∧ projVal a p ≤ projHi a := by
  have hb := hp.bounds
  have ha := p0_abs a
  unfold projVal projBit projLo projHi
  split
  next h =>
    rw [max_eq_left h, abs_le] at ha
    unfold tau Row.size at ha h
    by_cases e : p < p0 a
    · rw [decide_eq_true e, Row.step_up]; constructor <;> linarith
    · rw [decide_eq_false e, Row.step_down]; constructor <;> linarith
  next h =>
    rw [p0_zero (lt_of_not_ge h)]
    unfold tau Row.size at h
    by_cases e : p < 0
    · rw [decide_eq_true e, Row.step_up]; constructor <;> linarith
    · rw [decide_eq_false e, Row.step_down]; constructor <;> linarith

theorem proj_distance (a : Row) (hp : InStrip p) (hz : InStrip z) :
    |projVal a p - projVal a z| ≤ W a := by
  rw [abs_le]
  constructor <;> linarith [proj_width a, proj_contained hp a, proj_contained hz a]

theorem proj_cases (a : Row) (hp : InStrip p) (hz : InStrip z) :
    (|projVal a p - projVal a z| = |p - z| ∧ 2 * |p - z| ≤ a.size + W a) ∨
    |projVal a p - projVal a z| = |(|p - z| - a.size)| := by
  have hb := abs_le.mp (p0_abs a)
  have h := hp.bounds
  have h' := hz.bounds
  unfold projVal
  by_cases e : projBit a p = projBit a z
  · left
    rw [e, add_sub_add_right_eq_sub, ← (width_bounds a).2.2]
    refine ⟨rfl, mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (by norm_num)⟩
    unfold projBit at e
    by_cases H : p < p0 a
    · rw [decide_eq_true H, eq_comm, decide_eq_true_eq] at e
      constructor <;> linarith
    · rw [decide_eq_false H, eq_comm, decide_eq_false_iff_not] at e
      constructor <;> linarith
  right
  have hn : projBit a z = (!projBit a p) := by
    cases h₁ : projBit a p <;> cases h₂ : projBit a z <;> simp_all
  rw [hn]
  apply TwoRefContext.inward_distance
  unfold TwoRefContext.Inward projBit at *
  simp only [decide_eq_true_eq]
  split
  · by_contra! hlt
    exact e (by rw [decide_eq_true ‹_›, decide_eq_true (hlt.trans ‹_›)])
  · by_contra! hlt
    exact e (by rw [decide_eq_false ‹_›, decide_eq_false (by linarith : ¬ z < p0 a)])

end Projection

namespace TwoRefContext
variable (C : TwoRefContext) {i : ℕ} {s t : ℝ}

structure FixedFamily where
  Y : ℕ → MeshIdx → ℝ
  hist : C.CommonHistory C.U_main MeshIdx.valR Y

/-- The only choice of a main history, before any marks or subfamilies are selected. -/
def fixedFamily : C.FixedFamily :=
  let h := C.build_common_history MeshIdx.valR C.main_valid (fun j => j.mesh.1)
  ⟨Classical.choose h, Classical.choose_spec h⟩

def fixedY := C.fixedFamily.Y

theorem fixedHist : C.CommonHistory C.U_main MeshIdx.valR C.fixedY := C.fixedFamily.hist

def firstIndex : MeshIdx := ⟨2,by norm_num [Label,Qval]⟩

/-- Indexing by real parameters keeps arithmetic on mesh points independent
of the proof of membership. Off the mesh the value is unused. -/
def indexOf (t : ℝ) : MeshIdx := by
  classical
  exact if h : Mesh t then Classical.choose (MeshIdx.mem_iff.mpr h) else firstIndex

theorem index_val (h : Mesh t) : (indexOf t).valR = t := by
  classical
  rw [indexOf, dite_eq_left h]
  exact Classical.choose_spec (MeshIdx.mem_iff.mpr h)

theorem index_odd (pos : Bool) (j : OddIdx) :
    (indexOf (oddCycle pos j)).valR = oddCycle pos j := index_val (odd_mesh pos j)

theorem index_antipode (ht : Mesh t) :
    let a := if 0 < t then t - Qval else t + Qval
    (indexOf a).valR = a := index_val ht.antipode

def height (i : ℕ) (t : ℝ) := C.fixedY i (indexOf t)

theorem height_start (ht : Mesh t) : C.height 0 t = C.w + t := by
  rw [height, C.fixedHist.start, index_val ht]

theorem track (hi : i ≤ C.n) (ht : Mesh t) : C.Track C.U_main i t (C.height i t) := by
  simpa only [height, index_val ht] using C.fixedHist.tracks i hi (indexOf t)

def rule (i : ℕ) (hi : i < C.n) := Classical.choose (C.fixedHist.rules i hi)

theorem rule_spec (hi : i < C.n) :
    C.CommonRule C.U_main i hi MeshIdx.valR (C.fixedY i) (C.rule i hi) :=
  (Classical.choose_spec (C.fixedHist.rules i hi)).1

theorem height_step (hi : i < C.n) (t : ℝ) :
    C.height (i + 1) t = C.height i t + C.body[i].step (C.rule i hi (C.height i t)) :=
  (Classical.choose_spec (C.fixedHist.rules i hi)).2 (indexOf t)

theorem fixed_suffix (hi : i ≤ C.n) (ht : Mesh t) :
    C.Suffix i (C.height i t) (C.height C.n t) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    unfold Suffix n
    rw [List.drop_length]
    exact .nil (C.track le_rfl ht).path.2
  | of_succ i hi ih =>
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    exact Run.cons (C.track hi.le ht).path.2 _ (by rw [← C.height_step hi]; exact ih)

theorem fixed_joint (hi : i ≤ C.n) (hs : Mesh s) (ht : Mesh t) {b : ℝ}
    (h₁ : C.Budget C.U_main s b) (h₂ : C.Budget C.U_main t b) :
    rho (s - t) - (b + 2) < |C.height i s - C.height i t| ∧
    |C.height i s - C.height i t| < Nval - rho (s - t) + (b + 2) := by
  have h := C.joint_separation (b := b) C.main_valid C.fixedHist hi (indexOf s) (indexOf t)
  rw [index_val hs, index_val ht, rho_sub_comm] at h
  exact h h₁ h₂

theorem fixed_main (hi : i ≤ C.n) (hs : Mesh s) (ht : Mesh t) :
    rho (s - t) - 8 < |C.height i s - C.height i t| ∧
    |C.height i s - C.height i t| < Nval - rho (s - t) + 8 := by
  have h := C.fixed_joint hi hs ht (C.main_budget hs.1) (C.main_budget ht.1)
  constructor <;> linarith

def IsMarked (i : ℕ) (hi : i < C.n) : Prop := |C.body[i].size - Hval| ≤ C.threshold

section JointFollow
variable {C : TwoRefContext} {p q t y : ℝ} {i : ℕ}
def FollowsStrip (m : ℝ) : List Row → ℝ → ℝ → ℝ → ℝ → Prop
  | [], p, q, x, y => p=x ∧ q=y ∧ m < |p - q| ∧ |p - q| < Nval - m
  | a :: rs, p, q, x, y => m < |p - q| ∧ |p - q| < Nval - m ∧
      ∃ b c, a.Legal p b ∧ a.Legal q c ∧ (a.Legal p c → b=c) ∧
        FollowsStrip m rs (p + a.step b) (q + a.step c) x y

theorem FollowsStrip.last {m x : ℝ} {rs : List Row} (h : FollowsStrip m rs p q x y) :
    m < |x - y| ∧ |x - y| < Nval - m := by
  induction rs generalizing p q with
  | nil => obtain ⟨rfl, rfl, h⟩ := h; exact h
  | cons _ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h
    exact ih h

theorem follow_other_step {a : Row} {m : ℝ} {c : Bool} (hd : a.size ≤ Nval)
    (hp : InStrip p) (hq : InStrip q) (hc : a.Legal q c)
    (hl : m < |p - q|) (hu : |p - q| < Nval - m) :
    ∃ b, a.Legal p b ∧ (a.Legal p c → b=c) ∧
      |p + a.step b - (q + a.step c)| < Nval - m := by
  by_cases h : a.Legal p c
  · exact ⟨c, h, fun _ => rfl, by rwa [add_sub_add_right_eq_sub]⟩
  have hi : a.Legal p (!c) ∧ Inward p q (!c) := by
    unfold Row.size at hd
    cases c
    · rw [Row.legal_down hp] at h
      rw [Row.legal_down hq] at hc
      exact ⟨(Row.legal_up hp).mpr (by linarith), show p ≤ q by linarith⟩
    · rw [Row.legal_up hp] at h
      rw [Row.legal_up hq] at hc
      exact ⟨(Row.legal_down hp).mpr (by linarith), show q ≤ p by linarith⟩
  refine ⟨!c, hi.1, fun e => (h e).elim, ?_⟩
  have e := inward_distance a hi.2
  rw [Bool.not_not] at e
  rw [e, abs_lt]; constructor <;> linarith [a.size_nonneg]

theorem follow_strip {m : ℝ} (hi : i ≤ C.n) (hp : C.Prefix i t p) (hq : C.Suffix i q y)
    (hm : m ≤ C.Phi (t + y)) (hu : |p - q| < Nval - m) :
    ∃ x, C.Suffix i p x ∧ FollowsStrip m (C.body.drop i) p q x y := by
  induction hi using Nat.decreasingInduction generalizing p q with
  | self =>
    have hl := hm.trans_lt (C.splice hp.bridge hq)
    unfold Suffix n at hq ⊢
    rw [List.drop_length] at hq ⊢
    exact ⟨p,.nil hp.2, rfl, hq.1, hl, hu⟩
  | of_succ i hi ih =>
    have hl := hm.trans_lt (C.splice hp.bridge hq)
    unfold Suffix at hq ⊢
    rw [List.drop_eq_getElem_cons hi] at hq ⊢
    obtain ⟨hq, c, hc⟩ := run_cons.mp hq
    obtain ⟨b, hb, hs, hd⟩ := follow_other_step (C.size_bounds i hi).2 hp.2 hq
      (show C.body[i].Legal q c from hc.start) hl hu
    obtain ⟨x, hx, hf⟩ := ih (C.prefix_step hi hp hb) hc hd
    exact ⟨x,.cons hp.2 b hx, hl, hu, b, c, hb, hc.start, hs, hf⟩

end JointFollow

private theorem frontier_continue {i : ℕ} {p : ℝ} (C : TwoRefContext) (hi : i ≤ C.n) (hp : InStrip p) :
    ∃ y, C.Suffix i p y := by
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    exact ⟨p, by unfold Suffix n; rw [List.drop_length]; exact Run.nil hp⟩
  | of_succ i hi ih =>
    have h := Row.greedy (C.size_bounds i hi).2 hp
    obtain ⟨b, hb⟩ : ∃ b, C.body[i].Legal p b := by
      rcases le_total p C.body[i].mid with e | e
      · exact ⟨true, h.1 e⟩
      · exact ⟨false, h.2 e⟩
    obtain ⟨y, hy⟩ := ih hb
    refine ⟨y, ?_⟩
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    exact Run.cons hp b hy

structure RowMark where
  idx : ℕ
  hi : idx < C.n
  marked : C.IsMarked idx hi

namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark)
abbrev row := C.body[R.idx]'R.hi
abbrev input := C.height R.idx
abbrev output := C.height (R.idx + 1)
def x (t : ℝ) := projVal R.row (R.input t)

theorem size_le : R.row.size ≤ Nval := (C.size_bounds _ R.hi).2
theorem k_fit : k R.row ≤ C.threshold := R.marked
theorem k_le : k R.row ≤ Tval := R.k_fit.trans C.threshold_le
theorem k_nonneg : 0 ≤ k R.row := abs_nonneg _
theorem tau_gt : -20 < tau R.row := by
  have h := abs_le.mp R.k_le; unfold k tau row at h
  by_contra! he
  apply C.no_short_marked_row R.idx R.hi
  unfold tau row at he
  constructor <;> linarith

theorem controlled (ht : Mesh t) : C.Track C.U_main R.idx t (R.input t) :=
  C.track R.hi.le ht
theorem legal (ht : Mesh t) : R.row.Legal (R.input t) (projBit R.row (R.input t)) :=
  proj_legal R.size_le (R.controlled ht).path.2
theorem prefix_x (ht : Mesh t) : C.Prefix (R.idx + 1) t (R.x t) :=
  C.prefix_step R.hi (R.controlled ht).path (R.legal ht)
theorem distance (hs : Mesh s) (ht : Mesh t) : |R.x s - R.x t| ≤ W R.row :=
  proj_distance _ (R.controlled hs).path.2 (R.controlled ht).path.2

theorem projected_lower (hs : Mesh s) (ht : Mesh t) :
    rho (s - t) - (2 * k R.row + 17) < |R.x s - R.x t| := by
  rw [rho_sub_comm]
  exact C.projection_separation_main R.hi (R.controlled hs) (R.controlled ht)
    (R.legal hs) (R.legal ht)

theorem projected_lower_inner (hs : Mesh s) (ht : Mesh t) (is : InnerMesh s) (it : InnerMesh t) :
    rho (s - t) - (2 * k R.row + 8) < |R.x s - R.x t| := by
  rw [rho_sub_comm]
  exact C.projection_separation_inner R.hi (R.controlled hs) (R.controlled ht)
    is it (R.legal hs) (R.legal ht)

/-- (8), parametrized by the two suffix budgets. -/
theorem opposite (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0) {b : ℝ}
    (h₁ : C.Budget C.U_main s b) (h₂ : C.Budget C.U_main t b) :
    rho (s - t) - (b + 2) < |R.x s - R.x t| ∧ |R.x s - R.x t| < W R.row - rho (s - t) + (b + 2) := by
  have hj := C.fixed_joint R.hi.le hs ht h₁ h₂
  have hb := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs) h₁ h₂ ho
  rw [abs_sub_comm (R.input t)] at hb
  obtain ⟨hd, hn, _⟩ := width_bounds R.row
  change rho _ - _ < |(|R.input s - R.input t| - R.row.size)| at hb
  change _ < |R.input s - R.input t| ∧ |R.input s - R.input t| < _ at hj
  unfold x
  rcases proj_cases R.row (R.controlled hs).path.2 (R.controlled ht).path.2 with ⟨e, h⟩ | e
  · rw [e]
    refine ⟨hj.1, ?_⟩
    rcases lt_abs.mp hb with hb | hb <;> linarith
  · rw [e]
    exact ⟨hb, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem opposite_main (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0) :
    rho (s - t) - 8 < |R.x s - R.x t| ∧ |R.x s - R.x t| < W R.row - rho (s - t) + 8 := by
  have h := R.opposite hs ht ho (C.main_budget hs.1) (C.main_budget ht.1)
  constructor <;> linarith

theorem opposite_inner (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0)
    (is : InnerMesh s) (it : InnerMesh t) :
    rho (s - t) - 4 < |R.x s - R.x t| ∧ |R.x s - R.x t| < W R.row - rho (s - t) + 4 := by
  have h := R.opposite hs ht ho (C.inner_budget is.2) (C.inner_budget it.2)
  constructor <;> linarith
end RowMark

end TwoRefContext

/-! ### Lifts modulo a variable positive period -/

/-- Congruence in coordinates, with a usable integer witness. -/
def ModW (w x y : ℝ) : Prop := ∃ m : ℤ, x - y = (m : ℝ) * w

namespace ModW
variable {w x y z u v : ℝ}
theorem refl (x : ℝ) : ModW w x x := ⟨0, by simp⟩
theorem symm (h : ModW w x y) : ModW w y x := by
  obtain ⟨m, h⟩ := h
  exact ⟨-m, by rw [Int.cast_neg, neg_mul, ← h]; ring⟩

theorem trans (h : ModW w x y) (h' : ModW w y z) : ModW w x z := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  exact ⟨m + n, by rw [Int.cast_add, add_mul, ← h, ← h']; ring⟩

theorem sub (h : ModW w x y) (h' : ModW w u v) : ModW w (x - u) (y - v) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  exact ⟨m - n, by rw [Int.cast_sub, sub_mul, ← h, ← h']; ring⟩

theorem eq_of_lt (h : ModW w x y) (hd : |x - y| < w) : x = y := by
  have hw := (abs_nonneg _).trans_lt hd
  obtain ⟨m, h⟩ := h
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, zero_mul] at h
    exact sub_eq_zero.mp h
  have hm' : 1 ≤ |(m : ℝ)| := by
    have he : 1 ≤ |m| := by rw [le_abs]; omega
    exact_mod_cast he
  rw [h, abs_mul, abs_of_pos hw] at hd
  exact False.elim (hd.not_ge (le_mul_of_one_le_left hw.le hm'))

/-- Within a period there is only one possible representative. -/
theorem unwrap {D : ℝ} (h : ModW w x y) (hy : |y| ≤ D) (hd : |x| + D < w) :
    |x| ≤ D := by
  rw [h.eq_of_lt ((abs_sub x y).trans_lt (by linarith))]; exact hy

end ModW

def nearest (w base x : ℝ) := x - (round ((x - base) / w) : ℝ) * w

theorem nearest_mod (w base x : ℝ) : ModW w (nearest w base x) x :=
  ⟨-round ((x - base) / w), by rw [Int.cast_neg, neg_mul]; unfold nearest; ring⟩

theorem nearest_best {w x y base : ℝ} (hw : 0 < w) (h : ModW w x y) :
    |nearest w base x - base| ≤ |y - base| := by
  obtain ⟨m, h⟩ := h
  have e (j : ℤ) : |(x - base) / w - (j : ℝ)| * w = |x - base - (j : ℝ) * w| := by
    rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, sub_mul, div_mul_cancel₀ _ hw.ne']
  have h' := mul_le_mul_of_nonneg_right (round_le ((x - base) / w) m) hw.le
  rw [e, e, ← h, show x - base - (x - y) = y - base by ring] at h'
  unfold nearest
  rw [sub_right_comm]
  exact h'

def loss (inner : Bool) : ℝ := if inner then 4 else 8
def penalty (inner : Bool) : ℝ := if inner then 8 else 17
def liftErr (a : Row) (inner : Bool) := k a / 2 + loss inner

/-- `Window false` is the entire positive half. `Window true` restricts both
the parameter and its antipode to the inner mesh. -/
def Window (inner : Bool) (s : ℝ) : Prop :=
  Half s ∧ (inner = true → 10 ≤ s ∧ s ≤ Qval - 10)

namespace Window
variable {s t : ℝ} {inner : Bool}

theorem full (h : Half s) : Window false s := ⟨h, by simp⟩
theorem mid (inner : Bool) : Window inner (Qval / 2) :=
  ⟨Half.mid, fun _ => by norm_num [Qval]⟩
theorem bounds (h : Window true s) : InnerMesh s ∧ InnerMesh (s - Qval) := by
  have hb := h.2 rfl
  simp only [InnerMesh, abs_of_pos h.1.pos, abs_of_neg (by linarith : s - Qval < 0)]
  exact ⟨hb, by constructor <;> linarith⟩

theorem dist (hs : Window inner s) (ht : Window inner t) : |s - t| ≤ Qval - 4 := by
  rw [abs_le]; constructor <;> linarith [hs.1.1, ht.1.1]
theorem cross_rho (hs : Window inner s) (ht : Window inner t) :
    rho (s - (t - Qval)) = Qval - |s - t| := by
  have := abs_le.mp (hs.dist ht)
  have h : 0 ≤ s - (t - Qval) := by linarith
  rw [rho_eq_min (by rw [abs_of_nonneg h]; linarith), abs_of_nonneg h]
  rcases le_total t s with e | e
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; linarith
end Window

namespace TwoRefContext
namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark) {inner : Bool} {s t : ℝ}

theorem width_pos : 0 < W R.row := by unfold W; linarith [R.k_nonneg]

theorem cross_distance (hs : Window inner s) (ht : Window inner t) :
    Qval - |s - t| - loss inner < |R.x s - R.x (t - Qval)| ∧
    |R.x s - R.x (t - Qval)| < W R.row - (Qval - |s - t|) + loss inner := by
  rw [← hs.cross_rho ht]
  have ho := mul_nonpos_of_nonneg_of_nonpos hs.1.pos.le (show t - Qval ≤ 0 by linarith [ht.1.1])
  cases inner
  · exact R.opposite_main hs.1.mesh ht.1.other ho
  · exact R.opposite_inner hs.1.mesh ht.1.other ho hs.bounds.1 ht.bounds.2

def shifted (s : ℝ) := R.x (s - Qval) - W R.row / 2

/-- (10). A short representative of the cross difference. -/
theorem cross_mod (hs : Window inner s) (ht : Window inner t) :
    ∃ z, ModW (W R.row) (R.x s - R.shifted t) z ∧ |z| < |s - t| + liftErr R.row inner := by
  have h := R.cross_distance hs ht
  rcases le_total (R.x s) (R.x (t - Qval)) with e | e
  · refine ⟨_, ModW.refl _, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    unfold shifted liftErr
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith
  · refine ⟨R.x s - R.shifted t - W R.row, ⟨1, by rw [Int.cast_one]; ring⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    unfold shifted liftErr
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith

/-- Two central lifts offset by one unit on either side. -/
def G (t : ℝ) := nearest (W R.row) (R.x 25) (R.shifted t)
def F (s : ℝ) := nearest (W R.row) (R.G 23) (R.x s)

theorem F_mod (s : ℝ) : ModW (W R.row) (R.F s) (R.x s) := nearest_mod _ _ _
theorem G_mod (s : ℝ) : ModW (W R.row) (R.G s) (R.shifted s) := nearest_mod _ _ _

private theorem recover_tighter {C : TwoRefContext} {i : ℕ} {t p U : ℝ} (hU : ValidCap U) (hi : i ≤ C.n) (ht : Label t) (hp : C.Prefix i t p)
    (side : if 0 < t then p ≤ C.own t i else C.own t i ≤ p) :
    ∃ Y, C.Suffix i p Y ∧ C.Controlled U C.n t Y := by
  have hk : C.kappa U t ≤ Qval - 2 :=
    (min_le_right _ _).trans hU.2
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    apply C.controlled_continuation le_rfl ht hU hp
    have ha : C.A t < 4 := by linarith [(C.A_bounds t).2, C.f_lt]
    rw [Controlled, gap, abs_le]
    unfold A at ha
    unfold own at side ⊢
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] at side ha ⊢ <;>
      constructor <;> linarith [hp.2.bounds]
  | of_succ i hi ih =>
    by_cases hc : C.Controlled U i t p
    · exact C.controlled_continuation hi.le ht hU hp hc
    have hg : Nval - C.kappa U t < |p - C.own t i| := lt_of_not_ge hc
    obtain ⟨b, hb, _, _⟩ := C.follow_step (t := t) (K := 0) hi hp.2
      (by change 0 < |p - _|; linarith)
      (by rw [sub_zero]; exact strip_distance hp.2 ((C.own t).mem _ hi.le))
    have hpre := C.prefix_step hi hp hb
    suffices ∃ Y, C.Suffix (i+1) (p + C.body[i].step b) Y ∧ C.Controlled U C.n t Y by
      obtain ⟨Y, hs, hY⟩ := this
      refine ⟨Y, ?_, hY⟩
      unfold Suffix
      rw [List.drop_eq_getElem_cons hi]
      exact .cons hp.2 b hs
    by_cases hn : C.Controlled U (i+1) t (p + C.body[i].step b)
    · exact C.controlled_continuation hi ht hU hpre hn
    apply ih hpre
    have hd := (C.size_bounds i hi).2
    have bounds (c : Bool) : -C.body[i].u ≤ C.body[i].step c ∧
        C.body[i].step c ≤ C.body[i].v := by
      cases c <;> simp only [Row.step_down, Row.step_up] <;>
        constructor <;> linarith [C.body[i].hu, C.body[i].hv]
    have h₁ := bounds b
    have h₂ := bounds (C.refBit t i hi)
    unfold Row.size at hd
    rw [Controlled, gap, C.ref_step t hi, abs_le] at hn
    rw [C.ref_step t hi]
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
      rcases lt_abs.mp hg with hg | hg <;> by_contra! hrev <;>
      apply hn <;> constructor <;> linarith

theorem cross_unwrap (hs : Window inner s) (ht : Window inner t)
    (hu : |R.F s - R.G t| + (|s - t| + liftErr R.row inner) ≤ W R.row) :
    |R.F s - R.G t| ≤ |s - t| + liftErr R.row inner := by
  obtain ⟨z, h, hz⟩ := R.cross_mod hs ht
  have a := ((R.F_mod s).sub (R.G_mod t)).trans h
  rw [a.eq_of_lt ((abs_sub _ _).trans_lt (by linarith))]
  exact hz.le

/-- Beyond the antipode a signed terminal error is paid on only one side
of the test. The other side costs f+r, hence just two units. -/
private theorem wide_tail {i : ℕ} {p z : ℝ} (hi : i ≤ C.n) (hs : Mesh s)
    (ht : Mesh t) (ho : s*t ≤ 0) (hm : Qval+3 ≤ |s-t| ∨ Qval+2 ≤ |s-t| ∧ |s| ≤ 44)
    (hp : C.Prefix i s p) (hc : C.Controlled C.U_main i s p)
    (hz : C.Bridged i t z) :
    rho (s-t) - 2 < |z-p| := by
  have hd : Qval+2 ≤ |s-t| := by rcases hm with hm|hm <;>linarith
  obtain ⟨y,hy,ce⟩ := C.controlled_continuation hi hs.1 C.main_valid hp hc
  have dist := hs.1.dist ht.1
  have whole : Strip C.body (C.w+s) y := by simpa using hp.append hy
  have h := C.splice hz hy
  have p₂ := C.f_add_r
  have p₃ := C.f_lt
  have p₄ := C.r_lt
  have hr : rho (s-t) = Hval - |s-t| := by
    rw [rho_eq_min dist, min_eq_right (by linarith)]
  rw [hr]
  apply lt_of_le_of_lt _ h
  rw [C.phi_eq_min, le_min_iff]
  rcases C.endpoint_alternative whole with a|a
  · have b := abs_le.mp (abs_abs_sub_abs_le (t+y) (t-s))
    rw [show t+y-(t-s) = s+y by ring, abs_sub_comm t s] at b
    constructor <;> linarith
  have b := C.outer_accuracy hs.1 hy.2 ce a
  have U : |s| + C.A s - C.kappa C.U_main s ≤ 2*(|s-t|-Qval) := by
    rcases hm with l|l
    · linarith [(C.main_budget hs.1).2]
    rw [kappa,U_main,sub_le_comm,le_min_iff,le_min_iff]
    refine ⟨?_,?_,?_⟩ <;>linarith [C.A_bounds s]

  rcases hs.1.cases with g|g
  · have pos : 0 < s := by linarith
    have neg : t ≤ 0 := nonpos_of_mul_nonpos_right ho pos
    simp only [sgn, ite_eq_left pos, one_mul] at b
    rw [abs_of_pos (by linarith : 0<s-t)] at dist hd U ⊢
    rw [abs_of_pos (by linarith [hs.1.2,ht.1.2,abs_le.mp hs.1.2,abs_le.mp ht.1.2] : 0<t+y)]
    constructor <;> linarith
  · have neg : s < 0 := by linarith
    have pos : 0 ≤ t := by
      by_contra! a
      exact ho.not_gt (mul_pos_of_neg_of_neg neg a)
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at b
    rw [abs_of_neg (by linarith : s-t < 0)] at dist hd U ⊢
    rw [abs_of_neg (by linarith [abs_le.mp hs.1.2,abs_le.mp ht.1.2] : t+y<0)]
    constructor <;> linarith

private theorem wide_cross (hs : Mesh s) (ht : Mesh t)
    (ho : s*t ≤ 0) (hd : Qval+3 ≤ |s-t| ∨ Qval+2 ≤ |s-t| ∧ |s| ≤ 44 ∧ |t| ≤ 44) :
    rho (s-t)-2 < |R.x s-R.x t| ∧ |R.x s-R.x t| < W R.row-rho (s-t)+2 := by
  have ds : Qval+3 ≤ |s-t| ∨ Qval+2 ≤ |s-t| ∧ |s| ≤ 44 := by rcases hd with h|h;exact .inl h;exact .inr ⟨h.1,h.2.1⟩
  have dt : Qval+3 ≤ |t-s| ∨ Qval+2 ≤ |t-s| ∧ |t| ≤ 44 := by rw [abs_sub_comm];rcases hd with h|h;exact .inl h;exact .inr ⟨h.1,h.2.2⟩
  have lower (j : ℕ) (hj : j ≤ C.n) :
      rho (s-t)-2 < |C.height j t - C.height j s| :=
    wide_tail hj hs ht ho ds (C.track hj hs).path (C.track hj hs).control (C.track hj ht).path.bridge
  have a := lower R.idx R.hi.le
  have b := C.joint_upper (P:=fun j => C.height j t) (Q:=fun j => C.height j s)
    (L:=2) R.hi.le (hs.1.dist ht.1) (by norm_num)
    (C.height_start ht) (C.height_start hs) (fun j h => lower j (h.trans R.hi).le)
    (fun j _ hj => ⟨C.rule j hj,(C.rule_spec hj).mono,C.height_step hj _,C.height_step hj _⟩)
  change _ < |R.input t-R.input s| at a
  change |R.input t-R.input s| < _ at b
  rw [abs_sub_comm (R.input t)] at a b
  have hb : rho (s-t)-2 < |(|R.input s-R.input t|-R.row.size)| := by
    rcases C.inward_choice R.hi C.main_valid (R.controlled hs) (R.controlled ht) with
      ⟨c,hin,hc⟩ | ⟨c,hin,hc⟩
    · rw [abs_sub_comm (R.input s), ← bridge_distance _ hin]
      exact wide_tail R.hi hs ht ho ds (C.prefix_step R.hi (R.controlled hs).path hc.1)
        hc.2 (C.bridge_step R.hi (R.controlled ht).path (!c))
    · rw [← bridge_distance _ hin, rho_sub_comm]
      exact wide_tail R.hi ht hs (by rwa [mul_comm]) dt
        (C.prefix_step R.hi (R.controlled ht).path hc.1) hc.2
        (C.bridge_step R.hi (R.controlled hs).path (!c))
  obtain ⟨h₁,h₂,_⟩ := width_bounds R.row
  unfold x
  rcases proj_cases R.row (R.controlled hs).path.2 (R.controlled ht).path.2 with ⟨e,h⟩|e
  · rw [e]
    refine ⟨a, ?_⟩
    rcases lt_abs.mp hb with u|u <;> linarith
  · rw [e]
    exact ⟨hb,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

private theorem wide_mod (hs : Half s) (ht : Half t) (d : 3 ≤ s-t ∨ 2 ≤ s-t ∧ s ≤ 44 ∧ 4 ≤ t) :
    ∃ z, ModW (W R.row) (R.x s - R.shifted t) z ∧ |z| < |s - t| + (k R.row / 2 + 2) := by
  have h := R.wide_cross hs.mesh ht.other
    (mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith [ht.1])) (by
      rcases d with d|d
      · left;linarith [le_abs_self (s-(t-Qval))]
      right
      rw [abs_of_pos hs.pos,abs_of_nonpos (by linarith [ht.1] : t-Qval ≤ 0)]
      exact ⟨by linarith [le_abs_self (s-(t-Qval))], d.2.1, by linarith⟩)
  rw [(Window.full hs).cross_rho (.full ht)] at h
  rcases le_total (R.x s) (R.x (t-Qval)) with e|e
  · refine ⟨_,ModW.refl _,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    unfold shifted
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith
  · refine ⟨R.x s-R.shifted t-W R.row,⟨1,by rw [Int.cast_one]; ring⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    unfold shifted
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith

private theorem directed_cross (hs : Half s) (ht : Half t)
    (is : s ≤ Qval-10) (it : 10 ≤ t) :
    ∃ z, ModW (W R.row) (R.x s - R.shifted t) z ∧ |z| < |s - t| + (k R.row / 2 + 4) := by
  have h := R.opposite hs.mesh ht.other
    (mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith [ht.1]))
    (C.inner_budget (by rw [abs_of_pos hs.pos]; exact is))
    (C.inner_budget (by rw [abs_of_neg (by linarith [ht.1] : t-Qval < 0)]; linarith))
  rw [(Window.full hs).cross_rho (.full ht)] at h
  rcases le_total (R.x s) (R.x (t - Qval)) with e | e
  · refine ⟨_, ModW.refl _, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    unfold shifted
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith
  · refine ⟨R.x s - R.shifted t - W R.row, ⟨1, by rw [Int.cast_one]; ring⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    unfold shifted
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith

/-- Around an inner antipodal pair the economical centre is one unit
past the antipode. Both signs of the terminal test pay at most three. -/
private theorem shift_tail {i : ℕ} {p z a : ℝ} (hi : i ≤ C.n) (hs : Mesh s)
    (_ht : Mesh t) (ho : s*t ≤ 0) (hd : |s-t| = Qval+a)
    (hm : |s| ≤ Qval-10)
    (hp : C.Prefix i s p) (hc : C.Controlled C.U_main i s p)
    (hz : C.Bridged i t z) :
    Qval - |a-1| - 3 < |z-p| := by
  obtain ⟨y,hy,ce⟩ := C.controlled_continuation hi hs.1 C.main_valid hp hc
  have whole : Strip C.body (C.w+s) y := by simpa using hp.append hy
  have h := C.splice hz hy
  have p₂ := C.f_add_r
  have p₃ := C.f_lt
  have p₄ := C.r_lt
  have e₀ := le_abs_self (a-1)
  have e₁ := neg_le_abs (a-1)
  apply lt_of_le_of_lt _ h
  rw [C.phi_eq_min, le_min_iff]
  rcases C.endpoint_alternative whole with e|e
  · have b := abs_le.mp (abs_abs_sub_abs_le (t+y) (t-s))
    rw [show t+y-(t-s) = s+y by ring, abs_sub_comm t s] at b
    constructor <;> linarith
  have b := C.outer_accuracy hs.1 hy.2 ce e
  have U := (C.inner_budget hm).2
  rcases hs.1.cases with g|g
  · have pos : 0 < s := by linarith
    have neg : t ≤ 0 := nonpos_of_mul_nonpos_right ho pos
    simp only [sgn, ite_eq_left pos, one_mul] at b
    rw [abs_of_pos (by linarith : 0<s-t)] at hd
    have sign : 0 < t+y := by linarith [abs_le.mp hm,abs_le.mp _ht.1.2]
    rw [abs_of_pos sign]
    constructor <;> linarith
  · have neg : s < 0 := by linarith
    have pos : 0 ≤ t := by
      by_contra! g
      exact ho.not_gt (mul_pos_of_neg_of_neg neg g)
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at b
    rw [abs_of_neg (by linarith : s-t < 0)] at hd
    have sign : t+y < 0 := by linarith [abs_le.mp hm,abs_le.mp _ht.1.2]
    rw [abs_of_neg sign]
    constructor <;> linarith

private theorem shift_cross {a : ℝ} (hs : Mesh s) (ht : Mesh t)
    (ho : s*t ≤ 0) (hd : |s-t| = Qval+a)
    (sm : |s| ≤ Qval-10) (tm : |t| ≤ Qval-10) :
    Qval-|a-1|-3 < |R.x s-R.x t| ∧ |R.x s-R.x t| < W R.row-(Qval-|a-1|-3) := by
  have lower (j : ℕ) (hj : j ≤ C.n) :
      Qval-|a-1|-3 < |C.height j t - C.height j s| :=
    shift_tail hj hs ht ho hd sm (C.track hj hs).path (C.track hj hs).control (C.track hj ht).path.bridge
  have x₀ := lower R.idx R.hi.le
  let L := rho (s-t)-(Qval-|a-1|-3)
  have hL : 0 ≤ L := by
    unfold L
    rw [rho_eq_min (hs.1.dist ht.1),hd,sub_nonneg,le_min_iff]
    constructor <;> linarith [le_abs_self (a-1),neg_le_abs (a-1)]
  have b := C.joint_upper (P:=fun j => C.height j t) (Q:=fun j => C.height j s)
    (L:=L) R.hi.le (hs.1.dist ht.1) hL
    (C.height_start ht) (C.height_start hs) (fun j h => by unfold L; linarith [lower j (h.trans R.hi).le])
    (fun j _ hj => ⟨C.rule j hj,(C.rule_spec hj).mono,C.height_step hj _,C.height_step hj _⟩)
  change _ < |R.input t-R.input s| at x₀
  change |R.input t-R.input s| < _ at b
  rw [abs_sub_comm (R.input t)] at x₀ b
  unfold L at b
  have hb : Qval-|a-1|-3 < |(|R.input s-R.input t|-R.row.size)| := by
    rcases C.inward_choice R.hi C.main_valid (R.controlled hs) (R.controlled ht) with
      ⟨c,hin,hc⟩ | ⟨c,hin,hc⟩
    · rw [abs_sub_comm (R.input s), ← bridge_distance _ hin]
      exact shift_tail R.hi hs ht ho hd sm (C.prefix_step R.hi (R.controlled hs).path hc.1)
        hc.2 (C.bridge_step R.hi (R.controlled ht).path (!c))
    · rw [← bridge_distance _ hin]
      exact shift_tail R.hi ht hs (by rwa [mul_comm]) (by rwa [abs_sub_comm]) tm
        (C.prefix_step R.hi (R.controlled ht).path hc.1) hc.2
        (C.bridge_step R.hi (R.controlled hs).path (!c))
  obtain ⟨h₁,h₂,_⟩ := width_bounds R.row
  unfold x
  rcases proj_cases R.row (R.controlled hs).path.2 (R.controlled ht).path.2 with ⟨e,h⟩|e
  · rw [e]
    refine ⟨x₀, ?_⟩
    rcases lt_abs.mp hb with u|u <;> linarith
  · rw [e]
    exact ⟨hb,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

private theorem shift_mod (hs : Half s) (ht : Half t)
    (sm : s ≤ Qval-10) (tm : 10 ≤ t) :
    ∃ z, ModW (W R.row) (R.x s - R.shifted t) z ∧ |z| < |s - t - 1| + (k R.row / 2 + 3) := by
  have h := R.shift_cross (a:=s-t) hs.mesh ht.other
    (mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith [ht.1]))
    (by rw [abs_of_pos (by linarith [ht.1,hs.1])]; ring)
    (by rw [abs_of_pos hs.pos]; exact sm)
    (by rw [abs_of_neg (by linarith [ht.1] : t-Qval<0)]; linarith)
  rcases le_total (R.x s) (R.x (t-Qval)) with e|e
  · refine ⟨_,ModW.refl _,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    unfold shifted
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith
  · refine ⟨R.x s-R.shifted t-W R.row,⟨1,by rw [Int.cast_one]; ring⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    unfold shifted
    unfold W at h ⊢
    rw [abs_lt]; constructor <;> linarith

/-- The displaced metric pays three units, including on the wide side. -/
private theorem tilted_mod (hs : Half s) (ht : Half t)
    (h : (s ≤ Qval-10 ∧ 10 ≤ t) ∨ 3 ≤ s-t) :
    ∃ z, ModW (W R.row) (R.x s-R.shifted t) z ∧
      |z| < |s-t-1|+(k R.row/2+3) := by
  rcases h with h|h
  · exact R.shift_mod hs ht h.1 h.2
  obtain ⟨z,hz,e⟩ := R.wide_mod hs ht (.inl h)
  refine ⟨z,hz,?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ s-t-1)]
  rw [abs_of_nonneg (by linarith : 0 ≤ s-t)] at e
  linarith

private theorem central_mid : Half 24 := ⟨by norm_num [Qval], by simpa using OnMesh.int 24⟩
private theorem left_mid : Half 23 := ⟨by norm_num [Qval], by simpa using OnMesh.int 23⟩
private theorem right_mid : Half 25 := ⟨by norm_num [Qval], by simpa using OnMesh.int 25⟩

theorem F_anchor (hs : Half s) : |R.F s - R.G 23| ≤ |s-24|+(k R.row/2+3) := by
  obtain ⟨z,h,hz⟩ := R.tilted_mod hs left_mid (by norm_num [Qval]; by_cases e : s ≤ 38 <;> first | left;linarith | right;linarith)
  have hm := R.G_mod 23
  obtain ⟨m,he⟩ := ((ModW.refl (R.x s)).sub hm).trans h
  have h' : ModW (W R.row) (R.x s) (z+R.G 23) := ⟨m,by rw [← he];ring⟩
  rw [show s-23-1=s-24 by ring] at hz
  exact (nearest_best (base:=R.G 23) R.width_pos h').trans (by simpa using hz.le)

private theorem G_raw (ht : Half t) : |R.G t - R.x 25| ≤ |t-24|+(k R.row/2+3) := by
  obtain ⟨z,h,hz⟩ := R.tilted_mod right_mid ht (by norm_num [Qval];by_cases e : 10 ≤ t <;>first | left;linarith | right;linarith)
  have he : ModW (W R.row) (R.shifted t) (R.x 25-z) := by
    obtain ⟨m,hm⟩ := h
    exact ⟨-m,by rw [Int.cast_neg, neg_mul, ← hm];ring⟩
  rw [show 25-t-1= -(t-24) by ring,abs_neg] at hz
  apply (nearest_best (base:=R.x 25) R.width_pos he).trans
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  exact hz.le

theorem G_anchor (ht : Half t) : |R.G t-R.F 25| ≤ |t-24|+(k R.row/2+3) := by
  have g := R.G_raw left_mid
  have f := R.F_anchor right_mid
  norm_num at g f
  have h := (R.F_mod 25).eq_of_lt (by unfold W;linarith [abs_sub_le (R.F 25) (R.G 23) (R.x 25)])
  rw [h]
  exact R.G_raw ht

/- A circular comparison near an extreme label. For the only possible
   wrap, two neighboring arcs must both use the same suffix. -/
private def price (C : TwoRefContext) (s t : ℝ) : ℝ := C.Phi (t+C.height C.n s)

private def stepUp (R : C.RowMark) (s : ℝ) := C.rule R.idx R.hi (R.input s)

private theorem paid_arc {u : ℝ} (hw : 130 < W R.row) (wd : W R.row = R.row.size)
    (hs : Mesh s) (ht : Mesh t) (h : 36 ≤ rho (t-s)) (hu : 35 ≤ u ∧ u ≤ 48)
    (m : ModW (W R.row) (R.input t-R.input s) u) :
    (R.input t - R.input s = u ∧ price C s t < u ∧ price C t s < u) ∨
    (R.input t - R.input s = u-W R.row ∧
       (R.stepUp s=false → price C s t < u) ∧ (R.stepUp t=true → price C t s < u)) := by
  obtain ⟨j,e⟩ := m
  have b : |R.input t-R.input s| < Nval - rho (t-s)+8 := (C.fixed_main R.hi.le ht hs).2
  rw [abs_lt] at b
  have l : (-2:ℝ) < j := by apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ W R.row);linarith
  have r : (j:ℝ) < 1 := by apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ W R.row);linarith
  have jl : -2 < j := by exact_mod_cast l
  have jr : j < 1 := by exact_mod_cast r
  rcases (show j=0 ∨ j= -1 by omega) with z|z <;>rw [z] at e <;>norm_num at e
  · left
    have a : price C s t < |R.input t-R.input s| :=
      C.splice (R.controlled ht).path.bridge (C.fixed_suffix R.hi.le hs)
    have c : price C t s < |R.input s-R.input t| :=
      C.splice (R.controlled hs).path.bridge (C.fixed_suffix R.hi.le ht)
    rw [abs_sub_comm] at c
    rw [abs_of_pos (by linarith : 0 < R.input t-R.input s)] at a c
    exact ⟨by linarith,by linarith,by linarith⟩
  right
  refine ⟨by linarith,?_,?_⟩
  · intro step
    have a : price C s t < |R.input t + R.row.step true -
        (R.input s + R.row.step (R.stepUp s))| := by
      have q := C.splice (C.bridge_step R.hi (R.controlled ht).path true) (C.fixed_suffix R.hi hs)
      rw [C.height_step R.hi s] at q
      exact q
    rw [step,Row.step_down,Row.step_up] at a
    unfold Row.size at wd
    rcases lt_abs.mp a with l|l <;>linarith
  · intro step
    have a : price C t s < |R.input s + R.row.step false -
        (R.input t + R.row.step (R.stepUp t))| := by
      have q := C.splice (C.bridge_step R.hi (R.controlled hs).path false) (C.fixed_suffix R.hi ht)
      rw [C.height_step R.hi t] at q
      exact q
    rw [step,Row.step_down,Row.step_up] at a
    unfold Row.size at wd
    rcases lt_abs.mp a with l|l <;>linarith

private theorem arc_chain {a b c d X Y Z : ℝ} (ha : Mesh a) (hb : Mesh b)
    (hc : Mesh c) (hd : Mesh d)
    (hw : 136 < W R.row) (wd : W R.row = R.row.size)
    (l : 36 ≤ rho (c-b)) (m : 36 ≤ rho (d-c)) (r : 36 ≤ rho (a-d))
    (ix : 35 ≤ X ∧ X ≤ 45) (iy : 35 ≤ Y ∧ Y ≤ 45) (iz : 35 ≤ Z ∧ Z ≤ 45)
    (ox : X+Y ≤ 80) (oz : Y+Z ≤ 80)
    (mx : ModW (W R.row) (R.input c-R.input b) X)
    (my : ModW (W R.row) (R.input d-R.input c) Y)
    (mz : ModW (W R.row) (R.input a-R.input d) Z) :
    price C c b+price C c d < X+Y ∨ price C d c+price C d a < Y+Z := by
  have x := R.paid_arc (by linarith) wd hb hc l (by constructor <;>linarith) mx
  have y := R.paid_arc (by linarith) wd hc hd m (by constructor <;>linarith) my
  have z := R.paid_arc (by linarith) wd hd ha r (by constructor <;>linarith) mz
  have mono {t s : ℝ} (le : R.input s ≤ R.input t) :
      R.stepUp s=true ∨ R.stepUp t=false := by
    cases e : R.stepUp t
    · exact .inr rfl
    exact .inl ((C.rule_spec R.hi).mono le e)
  rcases y with ⟨a₁,a₂,a₃⟩ | ⟨a₁,a₂,a₃⟩
  · rcases mono (show R.input c ≤ R.input d by linarith) with e|e
    · left
      rcases x with ⟨_,_,u⟩ | ⟨_,_,u⟩
      · exact add_lt_add u a₂
      exact add_lt_add (u e) a₂
    · right
      rcases z with ⟨_,u,_⟩ | ⟨_,u,_⟩
      · exact add_lt_add a₃ u
      exact add_lt_add a₃ (u e)
  · have x' : price C c b < X := by
      rcases x with e|e
      · exact e.2.2
      linarith [e.1,(R.controlled hb).path.2.bounds,(R.controlled hd).path.2.bounds]
    have z' : price C d a < Z := by
      rcases z with e|e
      · exact e.2.1
      linarith [e.1,(R.controlled ha).path.2.bounds,(R.controlled hc).path.2.bounds]
    rcases mono (show R.input d ≤ R.input c by linarith) with e|e
    · exact .inr (add_lt_add (a₃ e) z')
    exact .inl (add_lt_add x' (a₂ e))


private theorem pay_sum (C : TwoRefContext) {u v t K : ℝ} (hk : 0 ≤ K) (ht : Mesh t)
    (mid : |t| ≤ Qval - 10) (dif : |u-v| ≤ 94-K)
    (loc : (0<t ∧ K+8 ≤ 2*t-u-v ∧ 2*t-u-v ≤ 184-K) ∨
           (t<0 ∧ K+8 ≤ u+v-2*t ∧ u+v-2*t ≤ 184-K)) :
    K ≤ price C t u + price C t v := by
  let y := C.height C.n t
  have ty := C.track le_rfl ht
  have whole : Strip C.body (C.w + t) y := by
    simpa [Prefix,n,y] using ty.path
  have ac : Accurate t y 2 :=
    C.accurate_end ht.1 whole ty.control (C.inner_budget mid).1 (C.inner_budget mid).2
  have lo : K+4 ≤ |u+v+2*y| ∧ |u+v+2*y| ≤ 188-K := by
    rcases loc with ⟨hp,l,h⟩|⟨hp,l,h⟩
    · simp only [Accurate,sgn,ite_eq_left hp,one_mul] at ac
      rcases ac with e|e <;>rw [abs_le] at e
      · rw [abs_of_nonpos (by linarith : u+v+2*y ≤ 0)];constructor <;>linarith
      rw [abs_of_nonneg (by linarith : 0 ≤ u+v+2*y)];constructor <;>linarith
    · simp only [Accurate,sgn,ite_eq_right hp.not_gt,ite_eq_left hp,neg_one_mul] at ac
      rcases ac with e|e <;>rw [abs_le] at e
      · rw [abs_of_nonneg (by linarith : 0 ≤ u+v+2*y)];constructor <;>linarith
      rw [abs_of_nonpos (by linarith : u+v+2*y ≤ 0)];constructor <;>linarith
  have ll : K+4 ≤ |u+y|+|v+y| := by
    have e := abs_add_le (u+y) (v+y)
    rw [show u+y+(v+y)=u+v+2*y by ring] at e
    exact lo.1.trans e
  have hh : |u+y|+|v+y| ≤ 188-K := by
    rcases le_total 0 (u+y) with a|a <;>rcases le_total 0 (v+y) with b|b <;>
      (first | rw [abs_of_nonneg a] | rw [abs_of_nonpos a]) <;>
      (first | rw [abs_of_nonneg b] | rw [abs_of_nonpos b]) <;>
      linarith [abs_le.mp dif,abs_le.mp lo.2]
  have df := abs_abs_sub_abs_le (u+y) (v+y)
  rw [add_sub_add_right_eq_sub] at df
  have g := abs_le.mp (df.trans dif)
  change K ≤ C.Phi (u+y)+C.Phi (v+y)
  rw [C.phi_eq_min,C.phi_eq_min]
  simp only [min_add,add_min,le_min_iff]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [C.f_lt,C.r_lt,C.f_add_r]

private theorem turn_mod {w x y : ℝ} (h : ModW w x (w/2-y)) :
    ModW w (-x) (w/2+y) := by
  obtain ⟨i,e⟩ := h
  exact ⟨-i-1, by rw [Int.cast_sub,Int.cast_neg,Int.cast_one,sub_mul,neg_mul,←e];ring⟩

private theorem large_width (h : 130 < W R.row) : W R.row = R.row.size := by
  have r := R.tau_gt
  unfold W k at h ⊢
  rw [abs_of_nonneg (by rcases lt_abs.mp (show 34 < |tau R.row| by linarith) with g|g <;>linarith :
    0 ≤ tau R.row)]
  unfold tau; ring


private theorem edge_congr {z : ℝ} (wd : W R.row = R.row.size)
    (mz : ModW (W R.row) (R.F s-R.G t) z) :
    ModW (W R.row) (R.input (t-Qval)-R.input s) (W R.row/2-z) ∧
    ModW (W R.row) (R.input s-R.input (t-Qval)) (W R.row/2- -z) := by
  have input (a : ℝ) : ModW (W R.row) (R.x a) (R.input a-R.row.u) := by
    unfold x projVal
    cases projBit R.row (R.input a)
    · exact ⟨0,by rw [Row.step_down];ring⟩
    exact ⟨1,by rw [wd,Row.step_up,Row.size];ring⟩
  have f := (R.F_mod s).trans (input s)
  have g := (R.G_mod t).trans ((input (t-Qval)).sub (ModW.refl (W R.row/2)))
  obtain ⟨j,e⟩ := mz.symm.trans (f.sub g)
  have m : ModW (W R.row) (R.input (t-Qval)-R.input s) (W R.row/2-z) :=
    ⟨j,by rw [←e];ring⟩
  refine ⟨m,?_⟩
  simpa only [neg_sub,sub_neg_eq_add] using turn_mod m

private theorem quartet {a b c d X Y Z U : ℝ}
    (ha : Mesh a) (hb : Mesh b) (hc : Mesh c) (hd : Mesh d)
    (l : 36 ≤ rho (c-b)) (m : 36 ≤ rho (d-c)) (r : 36 ≤ rho (a-d))
    (j : |U|+|Z| ≤ price C c b+price C c d) (k' : |U|+|X| ≤ price C d c+price C d a)
    (u : |U| ≤ W R.row/2-23) (x : |X| ≤ W R.row/2-35)
    (y : |Y| ≤ W R.row/2-35) (z : |Z| ≤ W R.row/2-35)
    (strict : |U|+|X|+|Y|+|Z| < 2*W R.row-136)
    (mods : W R.row = R.row.size →
      ModW (W R.row) (R.input c-R.input b) (W R.row/2-X) ∧
      ModW (W R.row) (R.input d-R.input c) (W R.row/2-Y) ∧
      ModW (W R.row) (R.input a-R.input d) (W R.row/2-Z)) :
    |U+X+Y+Z| < W R.row := by
  have ou := abs_le.mp u
  have ox := abs_le.mp x
  have oy := abs_le.mp y
  have oz := abs_le.mp z
  have aa := le_abs_self U
  have bb := le_abs_self X
  have cc := le_abs_self Y
  have dd := le_abs_self Z
  have ea := neg_le_abs U
  have eb := neg_le_abs X
  have ec := neg_le_abs Y
  have ed := neg_le_abs Z
  rw [abs_lt]
  have cap : W R.row ≤ 138 := by unfold W;linarith [R.k_le]
  constructor
  · by_contra! h
    have hw : 136 < W R.row := by linarith
    have wd := R.large_width (by linarith)
    obtain ⟨i₁,i₂,i₃⟩ := mods wd
    have a₁ := turn_mod i₃
    have a₂ := turn_mod i₂
    have a₃ := turn_mod i₁
    rw [neg_sub] at a₁ a₂ a₃
    rcases R.arc_chain hb ha hd hc hw wd (by rwa [rho_sub_comm]) (by rwa [rho_sub_comm])
      (by rwa [rho_sub_comm]) (by constructor <;>linarith) (by constructor <;>linarith)
      (by constructor <;>linarith) (by linarith) (by linarith) a₁ a₂ a₃ with g|g <;>linarith
  · by_contra! h
    have hw : 136 < W R.row := by linarith
    have wd := R.large_width (by linarith)
    obtain ⟨i₁,i₂,i₃⟩ := mods wd
    rcases R.arc_chain ha hb hc hd hw wd l m r (by constructor <;>linarith)
      (by constructor <;>linarith) (by constructor <;>linarith) (by linarith) (by linarith)
      i₁ i₂ i₃ with g|g <;>linarith

private theorem tilt_unwrap (hs : Half s) (ht : Half t)
    (h : (s ≤ Qval-10 ∧ 10 ≤ t) ∨ 3 ≤ s-t)
    (d : |R.F s-R.G t|+|s-t-1| ≤ 3*(k R.row/2)+51) :
    |R.F s-R.G t| ≤ |s-t-1|+(k R.row/2+3) := by
  obtain ⟨z,q,hz⟩ := R.tilted_mod hs ht h
  have m := ((R.F_mod s).sub (R.G_mod t)).trans q
  rw [m.eq_of_lt (by unfold W; linarith [R.k_le,abs_sub (R.F s-R.G t) z])]
  exact hz.le

private theorem G_secondary (ht : Half t) (ha : 3 ≤ t) (a : t ≤ 44) :
    |R.F 24-R.G t| ≤ |t-23|+(k R.row/2+3) := by
  rw [← abs_neg (t-23),show -(t-23) = 24-t-1 by ring]
  apply R.tilt_unwrap central_mid ht (by norm_num [Qval];by_cases e : 10 ≤ t <;>first | left;linarith | right;linarith)
  have u := R.F_anchor central_mid
  have v := R.G_anchor left_mid
  have w := R.G_anchor ht
  change |R.F 24-R.G 23| ≤ |(24:ℝ)-24|+_ at u
  norm_num at u v
  rw [abs_sub_comm (R.G t)] at w
  have d := abs_sub_le (R.F 24) (R.G 23) (R.G t)
  have e := abs_sub_le (R.G 23) (R.F 25) (R.G t)
  rcases le_total 0 (24-t-1) with b|b <;>
    rcases le_total 0 (t-24) with c|c <;>
    (first | rw [abs_of_nonneg b] | rw [abs_of_nonpos b]) <;>
    (first | rw [abs_of_nonneg c] at w | rw [abs_of_nonpos c] at w) <;>linarith [ht.1]

private theorem F_secondary (hs : Half s) (a : 4 ≤ s) (ha : s ≤ 45) :
    |R.F s-R.G 24| ≤ |s-25|+(k R.row/2+3) := by
  rw [show s-25=s-24-1 by ring]
  apply R.tilt_unwrap hs central_mid (by norm_num [Qval];by_cases e : s ≤ 38 <;>first | left;linarith | right;linarith)
  have u := R.G_anchor central_mid
  have v := R.F_anchor right_mid
  have w := R.F_anchor hs
  change |R.G 24-R.F 25| ≤ |(24:ℝ)-24|+_ at u
  rw [abs_sub_comm (R.G 24)] at u
  rw [abs_sub_comm (R.F 25)] at v
  norm_num at u v
  have d := abs_sub_le (R.F s) (R.G 23) (R.G 24)
  have e := abs_sub_le (R.G 23) (R.F 25) (R.G 24)
  rcases le_total 0 (s-24-1) with b|b <;>
    rcases le_total 0 (s-24) with c|c <;>
    (first | rw [abs_of_nonneg b] | rw [abs_of_nonpos b]) <;>
    (first | rw [abs_of_nonneg c] at w | rw [abs_of_nonpos c] at w) <;>linarith [hs.1]

private theorem perimeter {a b m : ℝ} (h : |a-b| ≤ 21) (u : |a-m| ≤ 21) (v : |b-m| ≤ 21) :
    |a-b| + |a-m| + |b-m| ≤ 42 := by
  rcases le_total 0 (a-b) with p|p <;>
    rcases le_total 0 (a-m) with q|q <;>
    rcases le_total 0 (b-m) with r|r <;>
    (first | rw [abs_of_nonneg p] at h ⊢ | rw [abs_of_nonpos p] at h ⊢) <;>
    (first | rw [abs_of_nonneg q] at u ⊢ | rw [abs_of_nonpos q] at u ⊢) <;>
    (first | rw [abs_of_nonneg r] at v ⊢ | rw [abs_of_nonpos r] at v ⊢) <;>linarith

private theorem pivot_core (hs : Half s) (ht : Half t) (hs3 : 3 ≤ s) (ht45 : t ≤ 45) (hs45 : s ≤ 45) (ht3 : 3 ≤ t)
    (c : (s ≤ Qval-10 ∧ 10 ≤ t) ∨ 3 ≤ s-t) (h : |s-t-1| ≤ 21) :
    |R.F s-R.G t| ≤ |s-t-1|+(k R.row/2+3) := by
  apply R.tilt_unwrap hs ht c
  rw [show s-t-1=s-(t+1) by ring] at h ⊢
  by_cases a : t ≤ 44 ∧ s ≤ 45
  · have e := R.F_anchor hs
    have f := R.F_anchor central_mid
    change |R.F 24-R.G 23| ≤ |(24:ℝ)-24|+_ at f
    norm_num at f
    rw [abs_sub_comm (R.F 24)] at f
    have g := R.G_secondary ht ht3 a.1
    have d := perimeter (m:=24) h (by rw [abs_le];constructor <;>linarith [hs.1])
      (by rw [abs_le];constructor <;>linarith [ht.1])
    rw [show t+1-24=t-23 by ring] at d
    linarith [abs_sub_le (R.F s) (R.G 23) (R.G t),abs_sub_le (R.G 23) (R.F 24) (R.G t)]
  have w : 44 < t ∨ 45 < s := by push Not at a; exact or_iff_not_imp_left.mpr (fun k => a (not_lt.mp k))
  have big : 4 ≤ s ∧ 3 ≤ t := by rcases w with r|r <;>constructor <;>linarith [abs_le.mp h]
  have e := R.F_secondary hs big.1 hs45
  have f := R.G_anchor central_mid
  change |R.G 24-R.F 25| ≤ |(24:ℝ)-24|+_ at f
  norm_num at f
  have g := R.G_anchor ht
  rw [abs_sub_comm (R.G t)] at g
  have d := perimeter (m:=25) h (by rw [abs_le];constructor <;>linarith [hs.1,abs_le.mp h])
    (by rw [abs_le];constructor <;>linarith [ht.1])
  rw [show t+1-25=t-24 by ring] at d
  linarith [abs_sub_le (R.F s) (R.G 24) (R.G t),abs_sub_le (R.G 24) (R.F 25) (R.G t)]



private theorem F_L (hs : Half s) (small : s ≤ 3) :
    |R.F s-R.G 11| ≤ |s-11-1|+(k R.row/2+3) := by
  have st := hs.1
  have bb : Half 23 := ⟨by norm_num [Qval],trivial⟩
  have cc : Half 21 := ⟨by norm_num [Qval],trivial⟩
  have dd : Half 11 := ⟨by norm_num [Qval],trivial⟩
  obtain ⟨z,mz,hz⟩ := R.tilted_mod hs dd (by left;constructor <;>linarith [st])
  have me := ((R.F_mod s).sub (R.G_mod 11)).trans mz
  have g : |s-11-1| ≤ 10 := by rw [abs_le];constructor <;>linarith
  have e := R.F_anchor hs
  have ex := R.pivot_core cc bb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have ey := R.pivot_core cc dd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have j := pay_sum C (u:=(23-Qval)) (v:=(11-Qval)) (K:=80) (by norm_num)
    cc.mesh (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
  have kx := pay_sum C (u:=21) (v:=s) (K:=73) (by norm_num)
    dd.other (by norm_num [Qval]) (by rw [abs_le];constructor <;>linarith)
    (by right;refine ⟨?_,?_,?_⟩ <;>linarith)
  have ul : |s-24| ≤ 22 := by rw [abs_le];constructor <;>linarith
  norm_num at ex ey
  rw [abs_sub_comm (R.F 21) (R.G 23)] at ex
  have az : |-z| = |z| := abs_neg _
  have hw : W R.row ≤ 138 := by unfold W;linarith [R.k_le]
  have hw' : W R.row = 96+k R.row := rfl
  have bound := R.quartet (U:=R.F s-R.G 23) (X:=R.G 23-R.F 21) (Y:=R.F 21-R.G 11) (Z:=(-z))
    hs.mesh bb.other cc.mesh dd.other
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by rw [abs_le]; constructor <;>linarith),le_min_iff,abs_of_pos (by linarith : 0 < s-(11-Qval))]
        constructor <;>linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (fun wd => ⟨by simpa only [neg_sub] using (R.edge_congr (s:=21) (t:=23) wd (ModW.refl _)).2,
      (R.edge_congr (s:=21) (t:=11) wd (ModW.refl _)).1,(R.edge_congr wd me).2⟩)
  rw [me.eq_of_lt (by rw [abs_lt] at bound ⊢;constructor <;>linarith)]
  exact hz.le

private theorem G_R (ht : Half t) (small : 45 ≤ t) :
    |R.F 37-R.G t| ≤ |37-t-1|+(k R.row/2+3) := by
  have st := ht.1
  have bb : Half 25 := ⟨by norm_num [Qval],trivial⟩
  have cc : Half 27 := ⟨by norm_num [Qval],trivial⟩
  have dd : Half 37 := ⟨by norm_num [Qval],trivial⟩
  obtain ⟨z,mz,hz⟩ := R.tilted_mod dd ht (by left;constructor <;>linarith [st])
  have me := ((R.F_mod 37).sub (R.G_mod t)).trans mz
  have g : |37-t-1| ≤ 10 := by rw [abs_le];constructor <;>linarith
  have e := R.G_anchor ht
  have ex := R.pivot_core bb cc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have ey := R.pivot_core dd cc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have j := pay_sum C (u:=25) (v:=37) (K:=80) (by norm_num)
    cc.other (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
  have kx := pay_sum C (u:=(27-Qval)) (v:=(t-Qval)) (K:=73) (by norm_num)
    dd.mesh (by norm_num [Qval]) (by rw [abs_le];constructor <;>linarith)
    (by left;refine ⟨?_,?_,?_⟩ <;>linarith)
  have ul : |t-24| ≤ 22 := by rw [abs_le];constructor <;>linarith
  norm_num at ex ey
  rw [abs_sub_comm (R.F 37) (R.G 27)] at ey
  have hw : W R.row ≤ 138 := by unfold W;linarith [R.k_le]
  have hw' : W R.row = 96+k R.row := rfl
  have bound := R.quartet (U:=R.G t-R.F 25) (X:=R.F 25-R.G 27) (Y:=R.G 27-R.F 37) (Z:=z)
    ht.other bb.mesh cc.other dd.mesh
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by rw [abs_le]; constructor <;>linarith),le_min_iff,abs_of_neg (by linarith : (t-Qval)-37 < 0)]
        constructor <;>linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (fun wd => ⟨(R.edge_congr (s:=25) (t:=27) wd (ModW.refl _)).1,
      by simpa only [neg_sub] using (R.edge_congr (s:=37) (t:=27) wd (ModW.refl _)).2,(R.edge_congr wd me).1⟩)
  rw [me.eq_of_lt (by rw [abs_lt] at bound ⊢;constructor <;>linarith)]
  exact hz.le

private theorem F_R (hs : Half s) (small : 45 ≤ s) :
    |R.F s-R.G 35| ≤ |s-35-1|+(k R.row/2+3) := by
  have st := hs.1
  have bb : Half 23 := ⟨by norm_num [Qval],trivial⟩
  have cc : Half 27 := ⟨by norm_num [Qval],trivial⟩
  have dd : Half 35 := ⟨by norm_num [Qval],trivial⟩
  obtain ⟨z,mz,hz⟩ := R.tilted_mod hs dd (by right;linarith [st])
  have me := ((R.F_mod s).sub (R.G_mod 35)).trans mz
  have g : |s-35-1| ≤ 10 := by rw [abs_le];constructor <;>linarith
  have e := R.F_anchor hs
  have ex := R.pivot_core cc bb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have ey := R.pivot_core cc dd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have j := pay_sum C (u:=(23-Qval)) (v:=(35-Qval)) (K:=80) (by norm_num)
    cc.mesh (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
  have kx := pay_sum C (u:=27) (v:=s) (K:=73) (by norm_num)
    dd.other (by norm_num [Qval]) (by rw [abs_le];constructor <;>linarith)
    (by right;refine ⟨?_,?_,?_⟩ <;>linarith)
  have ul : |s-24| ≤ 22 := by rw [abs_le];constructor <;>linarith
  norm_num at ex ey
  rw [abs_sub_comm (R.F 27) (R.G 23)] at ex
  have az : |-z| = |z| := abs_neg _
  have hw : W R.row ≤ 138 := by unfold W;linarith [R.k_le]
  have hw' : W R.row = 96+k R.row := rfl
  have bound := R.quartet (U:=R.F s-R.G 23) (X:=R.G 23-R.F 27) (Y:=R.F 27-R.G 35) (Z:=(-z))
    hs.mesh bb.other cc.mesh dd.other
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by rw [abs_le]; constructor <;>linarith),le_min_iff,abs_of_pos (by linarith : 0 < s-(35-Qval))]
        constructor <;>linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (fun wd => ⟨by simpa only [neg_sub] using (R.edge_congr (s:=27) (t:=23) wd (ModW.refl _)).2,
      (R.edge_congr (s:=27) (t:=35) wd (ModW.refl _)).1,(R.edge_congr wd me).2⟩)
  rw [me.eq_of_lt (by rw [abs_lt] at bound ⊢;constructor <;>linarith)]
  exact hz.le

private theorem G_L (ht : Half t) (small : t ≤ 3) :
    |R.F 13-R.G t| ≤ |13-t-1|+(k R.row/2+3) := by
  have st := ht.1
  have bb : Half 25 := ⟨by norm_num [Qval],trivial⟩
  have cc : Half 21 := ⟨by norm_num [Qval],trivial⟩
  have dd : Half 13 := ⟨by norm_num [Qval],trivial⟩
  obtain ⟨z,mz,hz⟩ := R.tilted_mod dd ht (by first | left;constructor <;>linarith [st] | right;linarith [st])
  have me := ((R.F_mod 13).sub (R.G_mod t)).trans mz
  have g : |13-t-1| ≤ 10 := by rw [abs_le];constructor <;>linarith
  have e := R.G_anchor ht
  have ex := R.pivot_core bb cc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have ey := R.pivot_core dd cc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left;norm_num [Qval]) (by norm_num)
  have j := pay_sum C (u:=25) (v:=13) (K:=80) (by norm_num)
    cc.other (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
  have kx := pay_sum C (u:=(21-Qval)) (v:=(t-Qval)) (K:=73) (by norm_num)
    dd.mesh (by norm_num [Qval]) (by rw [abs_le];constructor <;>linarith)
    (by left;refine ⟨?_,?_,?_⟩ <;>linarith)
  have ul : |t-24| ≤ 22 := by rw [abs_le];constructor <;>linarith
  norm_num at ex ey
  rw [abs_sub_comm (R.F 13) (R.G 21)] at ey
  have hw : W R.row ≤ 138 := by unfold W;linarith [R.k_le]
  have hw' : W R.row = 96+k R.row := rfl
  have bound := R.quartet (U:=R.G t-R.F 25) (X:=R.F 25-R.G 21) (Y:=R.G 21-R.F 13) (Z:=z)
    ht.other bb.mesh cc.other dd.mesh
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by norm_num [Qval])];norm_num [Qval,Hval])
    (by rw [rho_eq_min (by rw [abs_le]; constructor <;>linarith),le_min_iff,abs_of_neg (by linarith : (t-Qval)-13 < 0)]
        constructor <;>linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (fun wd => ⟨(R.edge_congr (s:=25) (t:=21) wd (ModW.refl _)).1,
      by simpa only [neg_sub] using (R.edge_congr (s:=13) (t:=21) wd (ModW.refl _)).2,(R.edge_congr wd me).1⟩)
  rw [me.eq_of_lt (by rw [abs_lt] at bound ⊢;constructor <;>linarith)]
  exact hz.le


private theorem pivot_local (hs : Half s) (ht : Half t)
    (c : (s ≤ Qval-10 ∧ 10 ≤ t) ∨ 3 ≤ s-t) (h : |s-t-1| ≤ 21) :
    |R.F s-R.G t| ≤ |s-t-1|+(k R.row/2+3) := by
  have st := abs_le.mp h
  have sl := hs.1
  have tl := ht.1
  have close {m : ℝ} (l : |s-m| ≤ 21) (r : |t+1-m| ≤ 21)
      (a : |R.F s-R.G (m-1)| ≤ |s-m|+(k R.row/2+3))
      (b : |R.F m-R.G (m-1)| ≤ k R.row/2+3)
      (d : |R.F m-R.G t| ≤ |t+1-m|+(k R.row/2+3)) :
      |R.F s-R.G t| ≤ |s-t-1|+(k R.row/2+3) := by
    apply R.tilt_unwrap hs ht c
    rw [abs_sub_comm (R.F m)] at b
    rw [show s-t-1=s-(t+1) by ring] at h ⊢
    linarith [perimeter h l r,abs_sub_le (R.F s) (R.G (m-1)) (R.G t),
      abs_sub_le (R.G (m-1)) (R.F m) (R.G t)]
  by_cases edgesL : s ≤ 3
  · have u : Half 12 := ⟨by norm_num [Qval],trivial⟩
    have v : Half 11 := ⟨by norm_num [Qval],trivial⟩
    apply close (m:=12) (by rw [abs_le];constructor <;>linarith)
      (by rw [abs_le];constructor <;>linarith)
    all_goals norm_num
    · have e := R.F_L hs edgesL
      rwa [show s-11-1=s-12 by ring] at e
    · have eq := R.pivot_core u v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (.inl ⟨by norm_num [Qval],by norm_num⟩) (by norm_num)
      norm_num at eq
      exact eq
    · have e := R.pivot_core u ht (by norm_num) (by rcases c with g|g <;>linarith) (by norm_num)
        (by rcases c with g|g <;>linarith)
        (by left;rcases c with g|g <;>constructor <;>linarith)
        (by rw [abs_le];constructor <;>linarith)
      rwa [show 12-t-1 = -(t+1-12) by ring,abs_neg] at e
  by_cases edgetR : 45 ≤ t
  · have u : Half 37 := ⟨by norm_num [Qval],trivial⟩
    have v : Half 36 := ⟨by norm_num [Qval],trivial⟩
    apply close (m:=37) (by rw [abs_le];constructor <;>linarith)
      (by rw [abs_le];constructor <;>linarith)
    all_goals norm_num
    · have e := R.pivot_core hs v (by rcases c with g|g <;>linarith) (by norm_num) (by rcases c with g|g <;>linarith)
        (by norm_num) (by left;rcases c with g|g <;>constructor <;>linarith)
        (by rw [abs_le];constructor <;>linarith)
      rwa [show s-36-1=s-37 by ring] at e
    · have eq := R.pivot_core u v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (.inl ⟨by norm_num [Qval],by norm_num⟩) (by norm_num)
      norm_num at eq
      exact eq
    · have e := R.G_R ht edgetR
      rwa [show 37-t-1 = -(t+1-37) by ring,abs_neg] at e
  by_cases edgesR : 45 ≤ s
  · have u : Half 36 := ⟨by norm_num [Qval],trivial⟩
    have v : Half 35 := ⟨by norm_num [Qval],trivial⟩
    apply close (m:=36) (by rw [abs_le];constructor <;>linarith)
      (by rw [abs_le];constructor <;>linarith)
    all_goals norm_num
    · have e := R.F_R hs edgesR
      rwa [show s-35-1=s-36 by ring] at e
    · have eq := R.pivot_core u v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (.inl ⟨by norm_num [Qval],by norm_num⟩) (by norm_num)
      norm_num at eq
      exact eq
    · have e := R.pivot_core u ht (by norm_num) (by linarith) (by norm_num)
        (by rcases c with g|g <;>linarith)
        (by left;constructor <;>linarith)
        (by rw [abs_le];constructor <;>linarith)
      rwa [show 36-t-1 = -(t+1-36) by ring,abs_neg] at e
  by_cases edgetL : t ≤ 3
  · have u : Half 13 := ⟨by norm_num [Qval],trivial⟩
    have v : Half 12 := ⟨by norm_num [Qval],trivial⟩
    apply close (m:=13) (by rw [abs_le];constructor <;>linarith)
      (by rw [abs_le];constructor <;>linarith)
    all_goals norm_num
    · have e := R.pivot_core hs v (by rcases c with g|g <;>linarith) (by norm_num) (by linarith)
        (by norm_num) (by left;constructor <;>linarith)
        (by rw [abs_le];constructor <;>linarith)
      rwa [show s-12-1=s-13 by ring] at e
    · have eq := R.pivot_core u v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (.inl ⟨by norm_num [Qval],by norm_num⟩) (by norm_num)
      norm_num at eq
      exact eq
    · have e := R.G_L ht edgetL
      rwa [show 13-t-1 = -(t+1-13) by ring,abs_neg] at e
  exact R.pivot_core hs ht (by linarith) (by linarith) (by linarith) (by linarith) c h


/-- For the last unit of the comparison range, split the interval into
    two pieces of length nine and a middle piece. -/
private theorem pivot_tilted (hs : Half s) (ht : Half t)
    (c : (s ≤ Qval-10 ∧ 10 ≤ t) ∨ 3 ≤ s-t) (h : |s-t-1| ≤ 22) :
    |R.F s-R.G t| ≤ |s-t-1|+(k R.row/2+3) := by
  by_cases z : |s-t-1| ≤ 21
  · exact R.pivot_local hs ht c z
  have sl := hs.1
  have tl := ht.1
  have ir := abs_le.mp h
  have pick : ∃ u v : ℝ, (10 ≤ u ∧ u ≤ 38) ∧ (10 ≤ v ∧ v ≤ 38) ∧
      ((s-u-1= -9 ∧ v-t-1= -9 ∧ 3 < v-u-1 ∧ v-u-1 ≤ 4) ∨
       (s-u-1=9 ∧ v-t-1=9 ∧ -4 ≤ v-u-1 ∧ v-u-1 < -3)) := by
    rcases lt_abs.mp (lt_of_not_ge z) with e|e
    · exact ⟨s-10,t+10,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
        .inr ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
    exact ⟨s+8,t-8,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
        .inl ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  obtain ⟨u,v,lu,lv,shape⟩ := pick
  have hu : Half u := ⟨⟨by linarith,by linarith⟩,trivial⟩
  have hv : Half v := ⟨⟨by linarith,by linarith⟩,trivial⟩
  have ex := R.pivot_local hs hu (by
      rcases shape with k|k
      · left;constructor <;>linarith
      · right;linarith)
    (by rw [abs_le];rcases shape with k|k <;>constructor <;>linarith)
  have ey := R.pivot_local hv hu (.inl ⟨by linarith,by linarith⟩)
    (by rw [abs_le];rcases shape with k|k <;>constructor <;>linarith)
  have ez := R.pivot_local hv ht (by
      rcases shape with k|k
      · left;constructor <;>linarith
      · right;linarith)
    (by rw [abs_le];rcases shape with k|k <;>constructor <;>linarith)
  rw [abs_sub_comm (R.F v) (R.G u)] at ey
  have ax : |s-u-1| ≤ 9 := by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith
  have ay : |v-u-1| ≤ 4 := by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith
  have az : |v-t-1| ≤ 9 := by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith
  have j := pay_sum C (u:=s) (v:=v) (K:=80) (by norm_num)
    hu.other (by rw [abs_le];constructor <;>linarith)
    (by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith)
    (.inr ⟨by linarith,by rcases shape with l|l <;>linarith,by rcases shape with l|l <;>linarith⟩)
  have j' := pay_sum C (u:=u-Qval) (v:=t-Qval) (K:=80) (by norm_num)
    hv.mesh (by rw [abs_le];constructor <;>linarith)
    (by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith)
    (.inl ⟨by linarith,by rcases shape with l|l <;>linarith,by rcases shape with l|l <;>linarith⟩)
  have x : 36 ≤ rho (u-Qval-s) := by
    rw [rho_eq_min (by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith),
      abs_of_nonpos (by rcases shape with l|l <;>linarith : u-Qval-s ≤ 0),le_min_iff]
    rcases shape with l|l <;>constructor <;>linarith
  have y : 36 ≤ rho (v-(u-Qval)) := by
    rw [rho_eq_min (by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith),
      abs_of_nonneg (by rcases shape with l|l <;>linarith : 0 ≤ v-(u-Qval)),le_min_iff]
    rcases shape with l|l <;>constructor <;>linarith
  have w : 36 ≤ rho (t-Qval-v) := by
    rw [rho_eq_min (by rw [abs_le];rcases shape with l|l <;>constructor <;>linarith),
      abs_of_nonpos (by rcases shape with l|l <;>linarith : t-Qval-v ≤ 0),le_min_iff]
    rcases shape with l|l <;>constructor <;>linarith
  obtain ⟨r,mr,hr⟩ := R.tilted_mod hs ht c
  have me := ((R.F_mod s).sub (R.G_mod t)).trans mr
  have hw : W R.row = 96+k R.row := rfl
  have hp := R.k_le
  have bound := R.quartet (U:=-r) (X:=R.F s-R.G u) (Y:=R.G u-R.F v) (Z:=R.F v-R.G t)
    ht.other hs.mesh hu.other hv.mesh x y w
    (by rw [abs_neg];linarith) (by rw [abs_neg];linarith) (by rw [abs_neg];linarith)
    (by linarith) (by linarith) (by linarith) (by rw [abs_neg];linarith) (fun wd =>
    ⟨(R.edge_congr (s:=s) (t:=u) wd (ModW.refl _)).1,
      by simpa only [neg_sub] using (R.edge_congr (s:=v) (t:=u) wd (ModW.refl _)).2,
      (R.edge_congr (s:=v) (t:=t) wd (ModW.refl _)).1⟩)
  rw [me.eq_of_lt (by rw [abs_lt] at bound ⊢;constructor <;>linarith)]
  exact hr.le

theorem pivot4 (hs : Half s) (ht : Half t)
    (sm : s ≤ Qval-10) (tm : 10 ≤ t) (h : |s-t| ≤ 21) :
    |R.F s-R.G t| ≤ |s-t|+(k R.row/2+4) := by
  have a := R.pivot_tilted hs ht (.inl ⟨sm,tm⟩) (by rw [abs_le];constructor <;>linarith [abs_le.mp h])
  linarith [abs_sub (s-t) 1,show |(1:ℝ)|=1 by norm_num]

theorem pivot2 (hs : Half s) (ht : Half t)
    (d : 3 ≤ s-t) (h : |s-t| ≤ 23) :
    |R.F s-R.G t| ≤ |s-t|+(k R.row/2+2) := by
  have a := R.pivot_tilted hs ht (.inr d) (by rw [abs_le];constructor <;>linarith [abs_le.mp h])
  rw [abs_of_nonneg (by linarith : 0 ≤ s-t-1)] at a
  rw [abs_of_nonneg (by linarith : 0 ≤ s-t)]
  linarith

/-- The second pivot is displaced toward the endpoint. Two of the three
cross comparisons can then be made on the far side of their antipode. -/
private theorem pivot_full (hs : Half s) (ht : Half t)
    (h : |s-t| ≤ 21) :
    |R.F s - R.G t| ≤ |s-t| + (k R.row/2+8) := by
  by_cases d : 3 ≤ s-t
  · linarith [R.pivot2 hs ht d (by linarith)]
  by_cases sm : s ≤ Qval-10
  · by_cases tm : 10 ≤ t
    · linarith [R.pivot4 hs ht sm tm h]
    have a : Half 17 := ⟨by norm_num [Qval], by simpa using OnMesh.int 17⟩
    have b : Half 21 := ⟨by norm_num [Qval], by simpa using OnMesh.int 21⟩
    have l := R.pivot4 hs a sm (by norm_num)
      (by rw [abs_le]; constructor <;> linarith [hs.1])
    have z := R.pivot2 b a (by norm_num) (by norm_num [Qval])
    have r := R.pivot2 b ht (by linarith)
      (by rw [abs_le]; constructor <;> linarith [ht.1])
    have e := abs_sub_le (R.F s) (R.G 17) (R.G t)
    have f := abs_sub_le (R.G 17) (R.F 21) (R.G t)
    rw [abs_sub_comm (R.G _) (R.F _)] at f
    rw [abs_of_nonpos (show s-17 ≤ 0 by linarith)] at l
    rw [abs_of_nonneg (show 0 ≤ 21-t by linarith)] at r
    rw [abs_of_nonneg (show 0 ≤ (21:ℝ)-17 by norm_num)] at z
    apply R.cross_unwrap (.full hs) (.full ht)
    norm_num [liftErr,loss,W]
    rcases le_total 0 (s-t) with h'|h'
    · rw [abs_of_nonneg h']; linarith [R.k_le,ht.1]
    rw [abs_of_nonpos h']; linarith [R.k_le,hs.1]
  have a : Half 27 := ⟨by norm_num [Qval], by simpa using OnMesh.int 27⟩
  have b : Half 31 := ⟨by norm_num [Qval], by simpa using OnMesh.int 31⟩
  have l := R.pivot2 hs a (by linarith) (by rw [abs_le]; constructor <;> linarith [hs.1])
  have z := R.pivot2 b a (by norm_num) (by norm_num [Qval])
  have r := R.pivot4 b ht (by norm_num [Qval]) (by linarith)
    (by rw [abs_le]; constructor <;> linarith [ht.1])
  have e := abs_sub_le (R.F s) (R.G 27) (R.G t)
  have f := abs_sub_le (R.G 27) (R.F 31) (R.G t)
  rw [abs_sub_comm (R.G _) (R.F _)] at f
  rw [abs_of_nonneg (show 0 ≤ s-27 by linarith)] at l
  rw [abs_of_nonpos (show 31-t ≤ 0 by linarith)] at r
  rw [abs_of_nonneg (show 0 ≤ (31:ℝ)-27 by norm_num)] at z
  apply R.cross_unwrap (.full hs) (.full ht)
  norm_num [liftErr,loss,W]
  rcases le_total 0 (s-t) with h'|h'
  · rw [abs_of_nonneg h']; linarith [R.k_le,hs.1]
  rw [abs_of_nonpos h']; linarith [R.k_le,ht.1]

theorem nearby (hs : Window inner s) (ht : Window inner t) (h : |s - t| ≤ 21) :
    |R.F s - R.G t| ≤ |s - t| + liftErr R.row inner := by
  cases inner
  · exact R.pivot_full hs.1 ht.1 h
  · exact R.pivot4 hs.1 ht.1 (hs.2 rfl).2 (ht.2 rfl).1 h

theorem pivot_margin (hs : Half s) (ht : Half t) (e : s-t = 2)
    (lo : s ≤ 44) (hi : 4 ≤ t) : |R.F s-R.G t| ≤ 4+k R.row/2 := by
  obtain ⟨z,h,hz⟩ := R.wide_mod hs ht (.inr ⟨e.ge,lo,hi⟩)
  have f := R.nearby (.full hs) (.full ht) (by rw [e];norm_num)
  rw [e] at f hz
  norm_num [liftErr,loss] at f hz
  have u := ((R.F_mod s).sub (R.G_mod t)).trans h
  rw [u.eq_of_lt (by unfold W;linarith [abs_sub (R.F s-R.G t) z])]
  linarith

theorem paired (hs : Window inner s) : |R.F s - R.G s| ≤ liftErr R.row inner := by
  simpa using R.nearby hs hs (by simp)

private theorem track_price (C : TwoRefContext) {t s b : ℝ} (ht : Mesh t) (hs : Mesh s)
    (hop : t*s ≤ 0) (h : C.Budget C.U_main t b) :
    rho (t-s)-b-2 ≤ price C t s := by
  have ty := C.track le_rfl ht
  have whole : Strip C.body (C.w + t) (C.height C.n t) := by
    simpa [Prefix,n] using ty.path
  have ac := C.accurate_end ht.1 whole ty.control h.1 h.2
  rcases ac with e|e
  · exact C.central_test (ht.1.dist hs.1) e
  exact C.outer_test ht.1 (ht.1.dist hs.1) (opposite_direction hop) e

/-- At least one of two successive short arcs can use the suffix at
its outer vertex, even if the common pivot has a weaker budget. -/
private theorem two_arcs {a b c X Y : ℝ} (ha : Mesh a) (hb : Mesh b) (hc : Mesh c)
    (hw : 130 < W R.row) (wd : W R.row = R.row.size)
    (l : 36 ≤ rho (b-a)) (r : 36 ≤ rho (c-b))
    (ix : 35 ≤ X ∧ X ≤ 48) (iy : 35 ≤ Y ∧ Y ≤ 48)
    (mx : ModW (W R.row) (R.input b-R.input a) X)
    (my : ModW (W R.row) (R.input c-R.input b) Y) :
    (price C a b < X ∧ price C c b < Y) ∨ (price C a b < X ∧ price C b c < Y) ∨
    (price C b a < X ∧ price C c b < Y) := by
  have x := R.paid_arc hw wd ha hb l ix mx
  have y := R.paid_arc hw wd hb hc r iy my
  have mono {t s : ℝ} (le : R.input s ≤ R.input t) :
      R.stepUp s=true ∨ R.stepUp t=false := by
    cases e : R.stepUp t
    · exact .inr rfl
    exact .inl ((C.rule_spec R.hi).mono le e)
  rcases x with ⟨_,x₁,_⟩|⟨dx,x₁,x₂⟩
  · rcases y with ⟨_,_,y₂⟩|⟨dy,y₁,y₂⟩
    · exact .inl ⟨x₁,y₂⟩
    rcases mono (show R.input c ≤ R.input b by linarith) with e|e
    · exact .inl ⟨x₁,y₂ e⟩
    exact .inr (.inl ⟨x₁,y₁ e⟩)
  rcases y with ⟨_,_,y₂⟩|⟨dy,y₁,y₂⟩
  · rcases mono (show R.input b ≤ R.input a by linarith) with e|e
    · exact .inr (.inr ⟨x₂ e,y₂⟩)
    exact .inl ⟨x₁ e,y₂⟩
  rcases mono (show R.input b ≤ R.input a by linarith) with e|e
  · have f := (C.rule_spec R.hi).mono (show R.input c ≤ R.input b by linarith) e
    exact .inr (.inr ⟨x₂ e,y₂ f⟩)
  rcases mono (show R.input c ≤ R.input b by linarith) with f|f
  · exact .inl ⟨x₁ e,y₂ f⟩
  exact .inr (.inl ⟨x₁ e,y₁ f⟩)

/-- At the outer ends of an interval, compare two neighboring
parameters using the antipode of the inner one. -/
private theorem end_steps {a b c A B D : ℝ}
    (ha : Mesh a) (hb : Mesh b) (hc : Mesh c)
    (ab : a*b ≤ 0) (cb : c*b ≤ 0)
    (ia : |a| ≤ Qval - 10) (ic : |c| ≤ Qval - 10)
    (l : 46 ≤ rho (a-b)) (r : rho (c-b) = Qval)
    (e : |b| ≤ rho (a-b) - 2)
    (fa : |A-B| ≤ k R.row/2+10) (fc : |D-B| ≤ k R.row/2+8)
    (mod : W R.row = R.row.size →
      ModW (W R.row) (R.input b-R.input a) (W R.row/2-(A-B)) ∧
      ModW (W R.row) (R.input c-R.input b) (W R.row/2- -(D-B))) :
    |D-A| ≤ 54 := by
  let m := rho (a-b)-42
  have ml : 2 ≤ m := by unfold m;linarith
  have mb : C.Budget C.U_main b m := by
    rw [Budget,kappa,U_main,sub_le_comm,le_min_iff,le_min_iff]
    unfold m
    refine ⟨ml,?_,?_,?_⟩ <;>linarith [C.f_lt,C.f_add_r,C.A_bounds b]
  have x₁ := track_price C ha hb ab (C.inner_budget ia)
  have x₂ := track_price C hb ha (by rw [mul_comm];exact ab) mb
  have y₁ := track_price C hc hb cb (C.inner_budget ic)
  have y₂ := track_price C hb hc (by rw [mul_comm];exact cb) mb
  rw [rho_sub_comm] at x₂ y₂
  unfold m at x₂ y₂
  rw [abs_le] at fa fc ⊢
  have w : W R.row = Hval+k R.row := rfl
  have z := R.k_le
  have up : rho (a-b) ≤ Qval := rho_le_Q _
  constructor
  · by_contra! h
    have hw : 130 < W R.row := by linarith
    have wd := R.large_width hw
    obtain ⟨u,v⟩ := mod wd
    rcases R.two_arcs ha hb hc hw wd (by rw [rho_sub_comm];linarith) (by linarith)
      (by constructor <;>linarith) (by constructor <;>linarith) u v with g|g|g <;>linarith
  by_contra! h
  have hw : 130 < W R.row := by linarith
  have wd := R.large_width hw
  obtain ⟨u,v⟩ := mod wd
  have p := turn_mod u
  have q := turn_mod v
  rw [neg_sub] at p q
  rcases R.two_arcs hc hb ha hw wd (by rw [rho_sub_comm];linarith) (by linarith)
    (by constructor <;>linarith) (by constructor <;>linarith) q p with g|g|g <;>linarith

theorem end_substep_F (hs : Half s) (ht : Half t) (a : s ≤ t) (d : t ≤ s+2)
    (lo : s ≤ 5) : |R.F t-R.F s| ≤ 54 := by
  have g : rho (s-(t-Qval)) = s-(t-Qval) := by
    rw [rho_eq_abs,abs_of_nonneg (by linarith)]
    rw [abs_le];constructor <;>linarith
  have f := R.nearby (.full hs) (.full ht) (by rw [abs_le];constructor <;>linarith)
  have c := R.paired (.full ht)
  simp only [liftErr,loss,Bool.false_eq_true,ite_false] at f c
  rw [abs_of_nonpos (by linarith : s-t ≤ 0)] at f
  refine R.end_steps (B:=R.G t) hs.mesh ht.other ht.mesh
    (mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos ht.pos.le (by linarith))
    (by rw [abs_of_pos hs.pos];linarith) (by rw [abs_of_pos ht.pos];linarith)
    (by linarith) (by rw [show t-(t-Qval)=Qval by ring,rho_eq_abs] <;>norm_num [Qval])
    (by rw [abs_of_nonpos (by linarith : t-Qval ≤ 0)];linarith [hs.1])
    (by linarith) c ?_
  intro wd
  exact ⟨(R.edge_congr (s:=s) (t:=t) wd (ModW.refl _)).1,
    (R.edge_congr (s:=t) (t:=t) wd (ModW.refl _)).2⟩

theorem end_substep_G (hs : Half s) (ht : Half t) (a : s ≤ t) (d : t ≤ s+2)
    (hi : Qval-5 ≤ t) : |R.G t-R.G s| ≤ 54 := by
  have g : rho (t-Qval-s) = -(t-Qval-s) := by
    rw [rho_eq_abs,abs_of_nonpos (by linarith)]
    rw [abs_le];constructor <;>linarith
  have f := R.nearby (.full hs) (.full ht) (by rw [abs_le];constructor <;>linarith)
  have c := R.paired (.full hs)
  simp only [liftErr,loss,Bool.false_eq_true,ite_false] at f c
  rw [abs_of_nonpos (by linarith : s-t ≤ 0),abs_sub_comm (R.F _)] at f
  rw [abs_sub_comm] at c ⊢
  refine R.end_steps (B:=R.F s) ht.other hs.mesh hs.other
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hs.pos.le)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) hs.pos.le)
    (by rw [abs_of_nonpos (by linarith [ht.1] : t-Qval ≤ 0)];linarith)
    (by rw [abs_of_nonpos (by linarith [hs.1] : s-Qval ≤ 0)];linarith)
    (by linarith) (by rw [show s-Qval-s= -Qval by ring,rho_eq_abs] <;>norm_num [Qval])
    (by rw [abs_of_pos hs.pos];linarith [ht.1])
    (by linarith) c ?_
  intro wd
  constructor
  · simpa only [neg_sub] using (R.edge_congr (s:=s) (t:=t) wd (ModW.refl _)).2
  · simpa only [neg_sub] using (R.edge_congr (s:=s) (t:=s) wd (ModW.refl _)).1

private theorem anchor_arith {s t : ℝ} (hs : Half s) (ht : Half t) (h : ¬ |s-t| ≤ 21) :
    |s-24|+|t-24| ≤ |s-t|+2 := by
  rcases lt_abs.mp (lt_of_not_ge h) with x|x <;>
    rcases le_total 0 (s-24) with p|p <;>
    rcases le_total 0 (t-24) with q|q <;>
    (first | rw [abs_of_nonneg p] | rw [abs_of_nonpos p]) <;>
    (first | rw [abs_of_nonneg q] | rw [abs_of_nonpos q]) <;>
    linarith [hs.1,ht.1,le_abs_self (s-t),neg_le_abs (s-t)]

theorem F_bound (hs : Window inner s) (ht : Window inner t) :
    |R.F s - R.F t| ≤ |s - t| + 2 * liftErr R.row inner := by
  by_cases h : |s - t| ≤ 21
  · have e := abs_sub_le (R.F s) (R.G t) (R.F t)
    rw [abs_sub_comm (R.G t)] at e
    linarith [R.nearby hs ht h, R.paired ht]
  have e := abs_sub_le (R.F s) (R.G 23) (R.F t)
  rw [abs_sub_comm (R.G 23)] at e
  have a := anchor_arith hs.1 ht.1 h
  have b : 4 ≤ loss inner := by cases inner <;> norm_num [loss]
  unfold liftErr
  linarith [R.F_anchor hs.1,R.F_anchor ht.1]

theorem G_bound (hs : Window inner s) (ht : Window inner t) :
    |R.G s - R.G t| ≤ |s - t| + 2 * liftErr R.row inner := by
  by_cases h : |s - t| ≤ 21
  · have e := abs_sub_le (R.G s) (R.F s) (R.G t)
    rw [abs_sub_comm (R.G s) (R.F s)] at e
    linarith [R.nearby hs ht h, R.paired hs]
  have e := abs_sub_le (R.G s) (R.F 25) (R.G t)
  rw [abs_sub_comm (R.F 25)] at e
  have a := anchor_arith hs.1 ht.1 h
  have b : 4 ≤ loss inner := by cases inner <;> norm_num [loss]
  unfold liftErr
  linarith [R.G_anchor hs.1,R.G_anchor ht.1]

theorem FG_bound (hs : Window inner s) (ht : Window inner t) :
    |R.F s - R.G t| ≤ |s - t| + 3 * liftErr R.row inner := by
  linarith [abs_sub_le (R.F s) (R.F t) (R.G t), R.F_bound hs ht, R.paired ht]

/-- One Boolean selects the lift on which a span is witnessed. -/
def lift (first : Bool) : ℝ → ℝ := if first then R.F else R.G
def inc (first : Bool) (s t : ℝ) := R.lift first t - R.lift first s
def span (inner : Bool) (s t : ℝ) := t - s - 2 * k R.row - penalty inner

theorem lift_bound (first : Bool) (hs : Window inner s) (ht : Window inner t) :
    |R.lift first s - R.lift first t| ≤ |s - t| + 2 * liftErr R.row inner := by
  cases first
  · exact R.G_bound hs ht
  · exact R.F_bound hs ht

theorem lift_near (a b : Bool) (hs : Window inner s) (ht : Window inner t)
    (h : |s - t| ≤ 21) :
    |R.lift a s - R.lift b t| ≤ |s - t| + 2 * liftErr R.row inner := by
  have hb := (abs_nonneg _).trans (R.paired hs)
  by_cases e : a = b
  · subst b; exact R.lift_bound a hs ht
  cases a <;> cases b <;> try contradiction
  · change |R.G s - R.F t| ≤ _
    rw [abs_sub_comm, abs_sub_comm s]
    linarith [R.nearby ht hs (by rwa [abs_sub_comm])]
  · change |R.F s - R.G t| ≤ _
    linarith [R.nearby hs ht h]

/-- (11) and the width of (8) exclude both second translates, even
before assuming that the lifted span is small. -/
theorem increment_translate {x y : ℝ} (first : Bool)
    (hs : Window inner s) (ht : Window inner t) (hd : |x - y| ≤ W R.row)
    (hm : ModW (W R.row) (R.inc first s t) (x - y)) :
    ∃ m : ℤ, -1 ≤ m ∧ m ≤ 1 ∧ R.inc first s t - (x - y) = (m : ℝ) * W R.row := by
  obtain ⟨m, e⟩ := hm
  have hi : |R.inc first s t| < W R.row := by
    have h := R.lift_bound first ht hs
    have hl : loss inner ≤ 8 := by cases inner <;> norm_num [loss]
    unfold liftErr at h
    unfold inc W
    linarith [ht.dist hs]
  have hb : |(m : ℝ)| < 2 := by
    apply lt_of_mul_lt_mul_right _ R.width_pos.le
    rw [← abs_of_pos R.width_pos, ← abs_mul, abs_of_pos R.width_pos, ← e]
    linarith [abs_sub (R.inc first s t) (x - y)]
  have h' : |m| < 2 := by exact_mod_cast hb
  rw [abs_lt] at h'
  exact ⟨m, by omega, by omega, e⟩

private theorem wrapped {x y : ℝ} (first : Bool)
    (hs : Window inner s) (ht : Window inner t) (hd : |x - y| ≤ W R.row)
    (hm : ModW (W R.row) (R.inc first s t) (x - y))
    (hl : R.span inner s t < |x - y|) (hu : |R.inc first s t| < R.span inner s t) :
    W R.row - R.span inner s t < |x - y| := by
  obtain ⟨m, l, u, e⟩ := R.increment_translate first hs ht hd hm
  have h := abs_lt.mp hu
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with h' | h' | h'
  · rw [h', Int.cast_neg, Int.cast_one, neg_one_mul] at e
    linarith [le_abs_self (x - y)]
  · rw [h', Int.cast_zero, zero_mul, sub_eq_zero] at e
    rw [e] at hu; linarith
  · rw [h', Int.cast_one, one_mul] at e
    linarith [neg_le_abs (x - y)]

theorem lower (hs : Window inner s) (ht : Window inner t) (hst : s < t) :
    R.span inner s t < |R.x t - R.x s| ∧
    R.span inner s t < |R.x (t - Qval) - R.x (s - Qval)| := by
  have h : rho (t - s) = t - s :=
    (rho_eq_abs (by linarith [ht.dist hs])).trans (abs_of_pos (sub_pos.mpr hst))
  have h' : rho (t - Qval - (s - Qval)) = t - s := by rwa [sub_sub_sub_cancel_right]
  unfold span
  cases inner
  · have a := R.projected_lower ht.1.mesh hs.1.mesh
    have b := R.projected_lower ht.1.other hs.1.other
    rw [h] at a; rw [h'] at b
    change _ - (17 : ℝ) < _ ∧ _ - (17 : ℝ) < _
    constructor <;> linarith
  · have a := R.projected_lower_inner ht.1.mesh hs.1.mesh ht.bounds.1 hs.bounds.1
    have b := R.projected_lower_inner ht.1.other hs.1.other ht.bounds.2 hs.bounds.2
    rw [h] at a; rw [h'] at b
    change _ - (8 : ℝ) < _ ∧ _ - (8 : ℝ) < _
    constructor <;> linarith

theorem antipodal (hs : Window inner s) :
    Qval - loss inner < |R.x s - R.x (s - Qval)| ∧
    |R.x s - R.x (s - Qval)| < W R.row - Qval + loss inner := by
  simpa using R.cross_distance hs hs

/-- Endpoint span, in fact also valid when the lower bound is nonpositive. -/
theorem endpoint_span (hs : Window inner s) (ht : Window inner t) (hst : s < t) :
    R.span inner s t ≤ max |R.F t - R.F s| |R.G t - R.G s| := by
  by_contra! hn
  obtain ⟨hf, hg⟩ := max_lt_iff.mp hn
  obtain ⟨lf, lg⟩ := R.lower hs ht hst
  have ha := R.wrapped true hs ht (R.distance ht.1.mesh hs.1.mesh)
    ((R.F_mod t).sub (R.F_mod s)) lf hf
  have hb := R.wrapped false hs ht (R.distance ht.1.other hs.1.other)
    (by
      have h := (R.G_mod t).sub (R.G_mod s)
      unfold shifted at h
      rw [sub_sub_sub_cancel_right] at h
      exact h) lg hg
  have hle : R.span inner s t ≤ Qval - loss inner := by
    have e : loss inner ≤ penalty inner := by cases inner <;> norm_num [loss, penalty]
    unfold span
    linarith [ht.dist hs, le_abs_self (t - s), R.k_nonneg]
  obtain ⟨h₁, h₂⟩ := R.antipodal hs
  have h₃ := (R.antipodal ht).2
  have d₁ := abs_le.mp (R.distance ht.1.mesh hs.1.other)
  have d₂ := abs_le.mp (R.distance hs.1.mesh ht.1.other)
  rw [abs_lt] at h₂ h₃
  rcases lt_abs.mp ha with ha | ha <;> rcases lt_abs.mp hb with hb | hb <;>
    rcases lt_abs.mp h₁ with h₁ | h₁ <;> linarith

theorem some_span (hs : Window inner s) (ht : Window inner t) (hst : s < t) :
    ∃ first : Bool, R.span inner s t ≤ |R.inc first s t| := by
  rcases le_max_iff.mp (R.endpoint_span hs ht hst) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

def markSign : ℝ := if R.F 2+R.G 2 < R.F (Qval - 2)+R.G (Qval - 2) then 1 else -1

theorem sign_cases : R.markSign = 1 ∨ R.markSign = -1 := by unfold markSign; split <;> simp

end RowMark

/- Strong span on both halves, used to determine the sign. -/
section ExtraLift
variable {C : TwoRefContext} {i : ℕ} {t p : ℝ}

/-! ### Recovery on the side of the reference facing its final boundary -/

/-- Following the reference until control returns. While the gap exceeds
N - κ, even a step of size N cannot reverse the order and lose control. -/
theorem recover_control (hi : i ≤ C.n) (ht : Label t) (hp : C.Prefix i t p)
    (side : if 0 < t then p ≤ C.own t i else C.own t i ≤ p) :
    ∃ Y, C.Suffix i p Y ∧ C.Controlled C.U_main C.n t Y := by
  have hk : C.kappa C.U_main t ≤ Qval - 2 :=
    (min_le_right _ _).trans C.main_valid.2
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    apply C.controlled_continuation le_rfl ht C.main_valid hp
    have ha : C.A t < 4 := by linarith [(C.A_bounds t).2, C.f_lt]
    rw [Controlled, gap, abs_le]
    unfold A at ha
    unfold own at side ⊢
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] at side ha ⊢ <;>
      constructor <;> linarith [hp.2.bounds]
  | of_succ i hi ih =>
    by_cases hc : C.Controlled C.U_main i t p
    · exact C.controlled_continuation hi.le ht C.main_valid hp hc
    have hg : Nval - C.kappa C.U_main t < |p - C.own t i| := lt_of_not_ge hc
    obtain ⟨b, hb, _, _⟩ := C.follow_step (t := t) (K := 0) hi hp.2
      (by change 0 < |p - _|; linarith)
      (by rw [sub_zero]; exact strip_distance hp.2 ((C.own t).mem _ hi.le))
    have hpre := C.prefix_step hi hp hb
    suffices ∃ Y, C.Suffix (i+1) (p + C.body[i].step b) Y ∧ C.Controlled C.U_main C.n t Y by
      obtain ⟨Y, hs, hY⟩ := this
      refine ⟨Y, ?_, hY⟩
      unfold Suffix
      rw [List.drop_eq_getElem_cons hi]
      exact .cons hp.2 b hs
    by_cases hn : C.Controlled C.U_main (i+1) t (p + C.body[i].step b)
    · exact C.controlled_continuation hi ht C.main_valid hpre hn
    apply ih hpre
    have hd := (C.size_bounds i hi).2
    have bounds (c : Bool) : -C.body[i].u ≤ C.body[i].step c ∧
        C.body[i].step c ≤ C.body[i].v := by
      cases c <;> simp only [Row.step_down, Row.step_up] <;>
        constructor <;> linarith [C.body[i].hu, C.body[i].hv]
    have h₁ := bounds b
    have h₂ := bounds (C.refBit t i hi)
    unfold Row.size at hd
    rw [Controlled, gap, C.ref_step t hi, abs_le] at hn
    rw [C.ref_step t hi]
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
      rcases lt_abs.mp hg with hg | hg <;> by_contra! hrev <;>
      apply hn <;> constructor <;> linarith

namespace RowMark
variable (R : C.RowMark)
variable {s a x y : ℝ}

/-- Recovery requires control at the final vertex alone. -/
def TurnRecovers (t : ℝ) : Prop :=
  ∃ Y, C.Suffix (R.idx+1) (R.x t) Y ∧ C.Controlled C.U_main C.n t Y

theorem recovered_test (ht : Mesh t) (hs : Mesh s) (hr : R.TurnRecovers t)
    {b : ℝ} (hb : C.Budget C.U_main t b) (hdir : 0 ≤ t * (t - s)) :
    rho (t - s) - b - 2 < |R.x s - R.x t| := by
  obtain ⟨Y, hy, hc⟩ := hr
  have ha := C.accurate_end ht.1 (by simpa using (R.prefix_x ht).append hy) hc hb.1 hb.2
  exact C.suffix_test ht.1 (ht.1.dist hs.1) hdir (R.prefix_x hs).bridge hy ha

/-- An unrecoverable projection must point away from the final side of its
reference. Its tracked input forbids the corresponding controlled bit. -/
theorem failed_pos (ht : Mesh t) (htp : 0 < t) (hn : ¬ R.TurnRecovers t) :
    projBit R.row (R.input t) = true ∧ Qval+4 < R.x t ∧
    ¬ C.Can C.U_main R.idx R.hi t (R.input t) true := by
  have hp := R.prefix_x ht
  have hc : ¬ C.Controlled C.U_main (R.idx+1) t (R.x t) :=
    fun h => hn (C.controlled_continuation R.hi ht.1 C.main_valid hp h)
  have hside : C.own t (R.idx+1) < R.x t := by
    by_contra! he
    exact hn (recover_control R.hi ht.1 hp (by rw [ite_eq_left htp]; exact he))
  have hno : ¬ C.Can C.U_main R.idx R.hi t (R.input t) (projBit R.row (R.input t)) :=
    fun h => hc h.2
  have hb : projBit R.row (R.input t) = true := by
    obtain ⟨hbit, hdir, _⟩ := C.violation R.hi C.main_valid (R.controlled ht) (R.legal ht) hno
    cases e : projBit R.row (R.input t)
    · rw [e] at hdir hbit
      change R.input t < C.own t R.idx at hdir
      rw [C.ref_step t R.hi, hbit, Bool.not_false, x, projVal, e, Row.step_down, Row.step_up] at hside
      linarith [R.row.hu, R.row.hv]
    · rfl
  rw [hb] at hno
  refine ⟨hb, ?_, hno⟩
  rw [Controlled, gap, abs_of_pos (sub_pos.mpr hside)] at hc
  have hk : C.kappa C.U_main t ≤ Qval-4 := (min_le_right _ C.U_main).trans (min_le_left _ _)
  linarith [((C.own t).mem (R.idx+1) R.hi).bounds]

theorem failed_neg (ht : Mesh t) (htn : t < 0) (hn : ¬ R.TurnRecovers t) :
    projBit R.row (R.input t) = false ∧ R.x t < -Qval-4 ∧
    ¬ C.Can C.U_main R.idx R.hi t (R.input t) false := by
  have hp := R.prefix_x ht
  have hc : ¬ C.Controlled C.U_main (R.idx+1) t (R.x t) :=
    fun h => hn (C.controlled_continuation R.hi ht.1 C.main_valid hp h)
  have hside : R.x t < C.own t (R.idx+1) := by
    by_contra! he
    exact hn (recover_control R.hi ht.1 hp (by rw [ite_eq_right htn.not_gt]; exact he))
  have hno : ¬ C.Can C.U_main R.idx R.hi t (R.input t) (projBit R.row (R.input t)) :=
    fun h => hc h.2
  have hb : projBit R.row (R.input t) = false := by
    obtain ⟨hbit, hdir, _⟩ := C.violation R.hi C.main_valid (R.controlled ht) (R.legal ht) hno
    cases e : projBit R.row (R.input t)
    · rfl
    · rw [e] at hdir hbit
      change C.own t R.idx < R.input t at hdir
      rw [C.ref_step t R.hi, hbit, Bool.not_true, x, projVal, e, Row.step_up, Row.step_down] at hside
      linarith [R.row.hu, R.row.hv]
  rw [hb] at hno
  refine ⟨hb, ?_, hno⟩
  rw [Controlled, gap, abs_of_neg (sub_neg.mpr hside)] at hc
  have hk : C.kappa C.U_main t ≤ Qval-4 := (min_le_right _ C.U_main).trans (min_le_left _ _)
  linarith [((C.own t).mem (R.idx+1) R.hi).bounds]

theorem opposite_recovery (hs : Mesh s) (ht : Mesh t) (hsp : 0 < s) (htn : t < 0) :
    R.TurnRecovers s ∨ R.TurnRecovers t := by
  by_contra! h
  obtain ⟨es, _, cs⟩ := R.failed_pos hs hsp h.1
  obtain ⟨et, _, ct⟩ := R.failed_neg ht htn h.2
  have hle : R.input s ≤ R.input t := by
    by_contra! he
    exact Bool.noConfusion (et.symm.trans (projBit_mono R.row he.le es))
  exact (C.compatible R.hi C.main_valid (R.controlled hs) (R.controlled ht) hle).elim cs ct

/-- A short lift of an actually separated pair requires a long ordinary gap. -/
private theorem turn_wrap {D g z : ℝ} (hm : ModW (W R.row) z g)
    (hd : D < |g|) (hz : |z| < D) : W R.row - D < |g| := by
  by_contra! hn
  have h := hm.eq_of_lt (by linarith [abs_sub z g])
  rw [h] at hz
  linarith

/-- A wrapped separation cannot be the image of two different projection bits. -/
private theorem turn_far_signed (hs : Mesh s) (ht : Mesh t)
    (h : W R.row - (rho (t-s) - 8) ≤ |R.x t - R.x s|) :
    R.x t - R.x s = R.input t - R.input s := by
  by_cases e : projBit R.row (R.input t) = projBit R.row (R.input s)
  · rw [x, x, projVal, projVal, e, add_sub_add_right_eq_sub]
  have hn : projBit R.row (R.input s) = (!projBit R.row (R.input t)) := by
    cases e₁ : projBit R.row (R.input t) <;>
      cases e₂ : projBit R.row (R.input s) <;> simp_all
  have hi : Inward (R.input t) (R.input s) (projBit R.row (R.input t)) := by
    unfold Inward projBit at *
    simp only [decide_eq_true_eq]
    split
    · by_contra! hlt
      exact e (by rw [decide_eq_true ‹_›, decide_eq_true (hlt.trans ‹_›)])
    · by_contra! hlt
      exact e (by rw [decide_eq_false ‹_›, decide_eq_false
        (by linarith : ¬ R.input s < p0 R.row)])
  rw [x, x, projVal, projVal, hn, inward_distance R.row hi] at h
  have hsep := C.fixed_main R.hi.le ht hs
  change _ < |R.input t - R.input s| ∧ |R.input t - R.input s| < _ at hsep
  obtain ⟨hu, hl, _⟩ := width_bounds R.row
  rcases le_abs.mp h with h | h <;> exfalso <;> linarith

/-- An inward controlled step at the larger label excludes wrapping.
This uses only the width error of the first five sections, including short rows. -/
private theorem turn_no_wrap (hs : Mesh s) (ht : Mesh t) (hmag : |s| ≤ |t|)
    (hd : Qval - 4 ≤ rho (t-s))
    (h : W R.row - (rho (t-s) - 8) ≤ |R.x t - R.x s|)
    {b : Bool} (hin : Inward (R.input t) (R.input s) b)
    (hc : C.Can C.U_main R.idx R.hi t (R.input t) b) : False := by
  have he := R.turn_far_signed hs ht h
  have hm := C.larger_inward_bridge R.hi C.main_valid (R.controlled hs)
    (R.controlled ht) (C.main_budget ht.1) hin hc hmag
  change _ < |(|R.input s - R.input t| - R.row.size)| at hm
  rw [abs_sub_comm (R.input s), ← he] at hm
  have width : |R.row.size - W R.row| ≤ 40 := by
    have h := R.tau_gt
    unfold W k
    rcases le_total 0 (tau R.row) with e | e
    · rw [abs_of_nonneg e, abs_le]; unfold tau; constructor <;> linarith
    · rw [abs_of_nonpos e, abs_le]; unfold tau at *; constructor <;> linarith
  have hsize := abs_le.mp width
  have hdist := R.distance ht hs
  rcases lt_abs.mp hm with h' | h'
  · by_cases hp : 0 ≤ tau R.row
    · have w : W R.row=R.row.size := by unfold W k; rw [abs_of_nonneg hp]; unfold tau;ring
      linarith
    have z := p0_zero (lt_of_not_ge hp)
    have a := (R.controlled hs).path.2.bounds
    have b := (R.controlled ht).path.2.bounds
    have v := R.tau_gt
    rw [he] at h'
    unfold x projVal at he
    unfold tau at v
    unfold Row.size at v h'
    cases bs : projBit R.row (R.input s) <;> cases bt : projBit R.row (R.input t) <;>
      rw [bs,bt] at he <;>
      simp only [projBit,z,decide_eq_true_eq,decide_eq_false_iff_not] at bs bt <;>
      simp only [Row.step_up,Row.step_down] at he <;>
      rcases lt_abs.mp (show R.row.u+R.row.v+(rho (t-s)-(6+2)) < |R.input t-R.input s| by linarith) with q|q <;> linarith
  linarith [(width_bounds R.row).1]

private theorem turn_wrap_closed {D g z : ℝ} (hm : ModW (W R.row) z g)
    (hd : D < |g|) (hz : |z| ≤ D) : W R.row - D ≤ |g| := by
  by_contra! hn
  have h := hm.eq_of_lt (by linarith [abs_sub z g])
  rw [h] at hz
  linarith

private theorem turn_lower_pos (hs : Half s) (ht : Half t)
    (hd : Qval - 4 ≤ t - s) (hr : R.TurnRecovers t)
    (hf : |R.inc true s t| ≤ t - s - 8) :
    W R.row - (t - s - 8) ≤ |R.x t - R.x s| := by
  have hw : rho (t-s) = t-s :=
    (rho_eq_abs (by linarith [(Window.full ht).dist (.full hs)])).trans
      (abs_of_pos (by linarith))
  have hm : |s| ≤ |t| := by rw [abs_of_pos hs.pos, abs_of_pos ht.pos]; linarith
  have h := R.recovered_test ht.mesh hs.mesh hr (C.main_budget ht.mesh.1)
    (ht.mesh.1.direction hm)
  rw [hw, abs_sub_comm] at h
  exact R.turn_wrap_closed ((R.F_mod t).sub (R.F_mod s)) (by linarith) hf

private theorem turn_lower_neg (hs : Half s) (ht : Half t)
    (hd : Qval - 4 ≤ t - s) (hr : R.TurnRecovers (s-Qval))
    (hg : |R.inc false s t| ≤ t - s - 8) :
    W R.row - (t - s - 8) ≤ |R.x (s-Qval) - R.x (t-Qval)| := by
  have hw : rho (s-Qval-(t-Qval)) = t-s := by
    rw [sub_sub_sub_cancel_right, rho_sub_comm, rho_eq_abs
      (by linarith [(Window.full ht).dist (.full hs)]), abs_of_pos (by linarith)]
  have hm : |t-Qval| ≤ |s-Qval| := by
    rw [abs_of_neg (by linarith [ht.1]), abs_of_neg (by linarith [hs.1])]
    linarith
  have h := R.recovered_test hs.other ht.other hr (C.main_budget hs.other.1)
    (hs.other.1.direction hm)
  rw [hw] at h
  have he := (R.G_mod t).sub (R.G_mod s)
  unfold shifted at he
  rw [sub_sub_sub_cancel_right] at he
  rw [abs_sub_comm]
  exact R.turn_wrap_closed he (by linarith) hg

/-- A failed negative projection forces its low neighboring positive
endpoint to have an available inward up move. -/
private theorem turn_fail_low (hs : Half s) (ht : Half t)
    (hd : Qval - 4 ≤ t - s) (hn : ¬ R.TurnRecovers (s-Qval))
    (hf : |R.inc true s t| ≤ t - s - 8) : False := by
  have hsn : s-Qval < 0 := by linarith [hs.1]
  obtain ⟨eb, hlow, hbad⟩ := R.failed_neg hs.other hsn hn
  have hs' := (R.opposite_recovery hs.mesh hs.other hs.pos hsn).resolve_right hn
  have ht' := (R.opposite_recovery ht.mesh hs.other ht.pos hsn).resolve_right hn
  have hfar := R.turn_lower_pos hs ht hd ht' hf
  have hb : |s| ≤ Qval-10 := by rw [abs_of_pos hs.pos]; linarith [ht.1]
  have hgap := R.recovered_test hs.mesh hs.other hs' (C.inner_budget hb)
    (opposite_direction (mul_nonpos_of_nonneg_of_nonpos hs.pos.le hsn.le))
  rw [(Window.full hs).cross_rho (.full hs), sub_self, abs_zero, abs_sub_comm] at hgap
  have hlo := (R.prefix_x hs.mesh).2.bounds.1
  have hsep : Qval-4 < R.x s - R.x (s-Qval) := by
    rcases lt_abs.mp hgap with h | h <;> linarith
  have hhi := (R.antipodal (.full hs)).2
  change _ < W R.row - Qval + 8 at hhi
  have hmax := abs_le.mp (R.distance ht.mesh hs.other)
  have hbnd := abs_lt.mp hhi
  have hdiff : R.x t < R.x (s-Qval) := by
    rcases le_abs.mp hfar with f | f <;> linarith [ht.1, hs.1]
  have hle : R.input t ≤ R.input (s-Qval) := by
    rw [x, x, projVal, projVal, eb, Row.step_down] at hdiff
    cases e : projBit R.row (R.input t) <;> rw [e] at hdiff <;>
      simp only [Row.step_down, Row.step_up] at hdiff <;> linarith [R.row.hu, R.row.hv]
  have hc := (C.compatible R.hi C.main_valid (R.controlled ht.mesh)
    (R.controlled hs.other) hle).resolve_right hbad
  have hw : rho (t-s) = t-s :=
    (rho_eq_abs (by linarith [(Window.full ht).dist (.full hs)])).trans
      (abs_of_pos (by linarith))
  rw [← hw] at hfar
  have he := R.turn_far_signed hs.mesh ht.mesh hfar
  have hin : Inward (R.input t) (R.input s) true := by
    change R.input t ≤ R.input s
    linarith
  have hm : |s| ≤ |t| := by rw [abs_of_pos hs.pos, abs_of_pos ht.pos]; linarith
  exact R.turn_no_wrap hs.mesh ht.mesh hm (by rwa [hw]) hfar hin hc

/-- The reflected argument is stated directly. No change of the tie
convention for the projection is needed. -/
private theorem turn_fail_high (hs : Half s) (ht : Half t)
    (hd : Qval - 4 ≤ t - s) (hn : ¬ R.TurnRecovers t)
    (hg : |R.inc false s t| ≤ t - s - 8) : False := by
  have hsn : s-Qval < 0 := by linarith [hs.1]
  have htn : t-Qval < 0 := by linarith [ht.1]
  obtain ⟨eb, hhigh, hbad⟩ := R.failed_pos ht.mesh ht.pos hn
  have hs' := (R.opposite_recovery ht.mesh hs.other ht.pos hsn).resolve_left hn
  have ht' := (R.opposite_recovery ht.mesh ht.other ht.pos htn).resolve_left hn
  have hfar := R.turn_lower_neg hs ht hd hs' hg
  have hb : |t-Qval| ≤ Qval-10 := by rw [abs_of_neg htn]; linarith [hs.1]
  have hgap := R.recovered_test ht.other ht.mesh ht' (C.inner_budget hb)
    (opposite_direction (mul_nonpos_of_nonpos_of_nonneg htn.le ht.pos.le))
  rw [rho_sub_comm, (Window.full ht).cross_rho (.full ht), sub_self, abs_zero] at hgap
  have hhi := (R.prefix_x ht.other).2.bounds.2
  have hsep : Qval-4 < R.x t - R.x (t-Qval) := by
    rcases lt_abs.mp hgap with h | h <;> linarith
  have hlo := (R.antipodal (.full ht)).2
  change _ < W R.row - Qval + 8 at hlo
  have hmax := abs_le.mp (R.distance hs.other ht.mesh)
  have hbnd := abs_lt.mp hlo
  have hdiff : R.x t < R.x (s-Qval) := by
    rcases le_abs.mp hfar with f | f <;> linarith [ht.1, hs.1]
  have hle : R.input t ≤ R.input (s-Qval) := by
    rw [x, x, projVal, projVal, eb, Row.step_up] at hdiff
    cases e : projBit R.row (R.input (s-Qval)) <;> rw [e] at hdiff <;>
      simp only [Row.step_down, Row.step_up] at hdiff <;> linarith [R.row.hu, R.row.hv]
  have hc := (C.compatible R.hi C.main_valid (R.controlled ht.mesh)
    (R.controlled hs.other) hle).resolve_left hbad
  have hw : rho (s-Qval-(t-Qval)) = t-s := by
    rw [sub_sub_sub_cancel_right, rho_sub_comm, rho_eq_abs
      (by linarith [(Window.full ht).dist (.full hs)]), abs_of_pos (by linarith)]
  rw [← hw] at hfar
  have he := R.turn_far_signed ht.other hs.other hfar
  have hin : Inward (R.input (s-Qval)) (R.input (t-Qval)) false := by
    change R.input (t-Qval) ≤ R.input (s-Qval)
    linarith
  have hm : |t-Qval| ≤ |s-Qval| := by
    rw [abs_of_neg htn, abs_of_neg hsn]; linarith
  exact R.turn_no_wrap ht.other hs.other hm (by rwa [hw]) hfar hin hc

/-- Strong absolute span for the complete mesh of every marked row. -/
theorem strong_span (hs : Half s) (ht : Half t) (hd : Qval - 4 ≤ t - s) :
    ∃ b : Bool, t - s - 8 < |R.inc b s t| := by
  by_contra! h
  have hf := h true
  have hg := h false
  by_cases hp : R.TurnRecovers t
  · by_cases hn : R.TurnRecovers (s-Qval)
    · have ha := R.turn_lower_pos hs ht hd hp hf
      have hb := R.turn_lower_neg hs ht hd hn hg
      obtain ⟨hl, hu⟩ := R.antipodal (.full hs)
      have hr := (R.antipodal (.full ht)).2
      have d₁ := abs_le.mp (R.distance ht.mesh hs.other)
      have d₂ := abs_le.mp (R.distance hs.mesh ht.other)
      norm_num [loss] at hl hu hr
      rw [abs_lt] at hu hr
      rcases le_abs.mp ha with ha | ha <;> rcases le_abs.mp hb with hb | hb <;>
        rcases lt_abs.mp hl with hl | hl <;> linarith [ht.1, hs.1]
    · exact R.turn_fail_low hs ht hd hn hf
  · exact R.turn_fail_high hs ht hd hp hg

end RowMark
end ExtraLift

namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark) {s t : ℝ}
/-- The correction interval has length W−d for both inputs and
outputs. Its midpoint is used when counting descents. -/
def radius : ℝ := (W R.row - R.row.size) / 2
/-- Strictly positive slack, capped by both full increments when available. -/
def endpointMin : ℝ := min |R.F (Qval-2)-R.F 2| |R.G (Qval-2)-R.G 2|
def slack : ℝ := if k R.row < 9 then min 1 (3*(9-k R.row)) else min 1 (20+tau R.row)
def extra : ℝ := if 0 < R.endpointMin then min R.slack R.endpointMin else R.slack
def gutter := min 36 (2 * R.radius + R.extra)

theorem slack_pos : 0 < R.slack := by
  unfold slack
  split
  · exact lt_min (by norm_num) (by linarith)
  exact lt_min (by norm_num) (by linarith [R.tau_gt])

theorem slack_le : R.slack ≤ 1 := by
  unfold slack
  split
  · exact min_le_left _ _
  exact min_le_left _ _

theorem extra_pos : 0 < R.extra := by
  unfold extra
  split
  · exact lt_min R.slack_pos (by assumption)
  exact R.slack_pos

theorem extra_slack : R.extra ≤ R.slack := by
  unfold extra
  split
  · exact min_le_left _ _
  exact le_rfl

theorem extra_le : R.extra ≤ 1 := R.extra_slack.trans R.slack_le

theorem gutter_gt : min 36 (2*R.radius+R.extra) ≤ R.gutter := le_rfl

theorem gutter_small : R.gutter ≤ 2 * R.radius + 1 := by
  exact (min_le_right _ _).trans (by linarith [R.extra_le])

theorem gutter_abs (e : R.radius = 0)
    (hf : 0 < |R.F (Qval-2)-R.F 2|) (hg : 0 < |R.G (Qval-2)-R.G 2|) :
    R.gutter ≤ |R.F (Qval-2)-R.F 2| ∧ R.gutter ≤ |R.G (Qval-2)-R.G 2| := by
  have pos : 0 < R.endpointMin := lt_min hf hg
  unfold gutter extra
  rw [e, mul_zero, zero_add, ite_eq_left pos]
  exact le_min_iff.mp (le_trans (min_le_right _ _) (min_le_right R.slack R.endpointMin))

theorem radius_nonneg : 0 ≤ R.radius := by
  unfold radius
  linarith [(width_bounds R.row).1]

theorem radius_bound : R.radius ≤ 20 := by
  unfold radius W k
  have ht := R.tau_gt
  rcases le_total 0 (tau R.row) with e | e
  · rw [abs_of_nonneg e]
    unfold tau; linarith
  · rw [abs_of_nonpos e]
    unfold tau at *; linarith

theorem gutter_pos : 0 < R.gutter := by
  exact lt_min (by norm_num) (by linarith [R.radius_nonneg,R.extra_pos])

theorem gutter_le : R.gutter ≤ 36 := min_le_left _ _

/-- Either sign at two has a two-unit accurate suffix after every legal projection. -/
private theorem small_end (hs : Mesh s) (ha : |s| = 2) :
    ∃ y, C.Suffix (R.idx+1) (R.x s) y ∧ Accurate s y 2 := by
  have he := R.prefix_x hs
  obtain ⟨y,hy⟩ := C.frontier_continue R.hi he.2
  refine ⟨y,hy,?_⟩
  rcases C.endpoint_alternative (by simpa using he.append hy :
      Strip C.body (C.w+s) y) with a | a
  · exact .inl (a.trans C.r_lt).le
  · right
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 2)] at ha
    rcases ha with rfl | rfl <;> norm_num [sgn] <;>
      rw [abs_le] <;> rcases lt_abs.mp a with h | h <;>
      constructor <;> linarith [C.f_lt,hy.2.bounds]

/-- If a projected antipodal distance exceeds W-Q+4, the small label
is on a long row side and its projection points away from its partner. -/
private theorem small_antipodal (hs : Mesh s) (ht : Mesh t) (ha : |s| = 2)
    (ho : s*t ≤ 0) (hr : rho (s-t) = Qval) :
    Qval - 4 < |R.x s - R.x t| ∧
    (W R.row - Qval + 4 < |R.x s - R.x t| →
      -3 < tau R.row ∧
      ((0 < R.x s - R.x t ∧ projBit R.row (R.input s) = true) ∨
       (R.x s - R.x t < 0 ∧ projBit R.row (R.input s) = false))) := by
  obtain ⟨y,hy,hacc⟩ := R.small_end hs ha
  have dir := opposite_direction ho
  have cmp := C.suffix_test hs.1 (hs.1.dist ht.1) dir (R.prefix_x ht).bridge hy hacc
  rw [hr,abs_sub_comm] at cmp
  refine ⟨by linarith,?_⟩
  intro far
  have hj := C.joint_directed (b:=2) C.main_valid C.fixedHist R.hi.le
      (indexOf t) (indexOf s)
  rw [index_val hs,index_val ht] at hj
  have a := hj (C.inner_budget (by linarith)) dir
  rw [abs_sub_comm, hr] at a
  have b := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs)
    (C.main_budget hs.1) (C.main_budget ht.1) ho
  rw [abs_sub_comm (R.input t), hr] at b
  change Qval - _ < |R.input s - R.input t| ∧
      |R.input s - R.input t| < _ at a
  change Qval - _ < |(|R.input s - R.input t| - R.row.size)| at b
  obtain ⟨hd, hn, _⟩ := width_bounds R.row
  have st : -3 < tau R.row := by
    by_contra! h
    have v := R.tau_gt
    have hw : W R.row = Nval - R.row.size := by
      unfold W k
      rw [abs_of_neg (by linarith : tau R.row < 0)]
      unfold tau
      linarith
    unfold tau at h v
    unfold x at far
    rcases proj_cases R.row (R.controlled hs).path.2 (R.controlled ht).path.2 with ⟨e,f⟩ | e
    · rw [e] at far
      rcases lt_abs.mp b with g | g <;> linarith
    · rw [e] at far
      rcases lt_abs.mp far with g | g <;> linarith
  refine ⟨st,?_⟩
  have bridge (c : Bool) := C.suffix_test hs.1 (hs.1.dist ht.1) dir
    (C.bridge_step R.hi (R.controlled ht).path c) hy hacc
  have I := abs_lt.mp a.2
  have Wd : W R.row - R.row.size ≤ 40 := by
    unfold W k
    have v := R.tau_gt
    rcases le_total 0 (tau R.row) with h|h
    · rw [abs_of_nonneg h]; unfold tau; linarith
    · rw [abs_of_nonpos h]; unfold tau at *; linarith
  have dist := R.distance hs ht
  have op := bridge (!(projBit R.row (R.input t)))
  rw [hr] at op
  change Qval - 2 - 2 < |R.input t + R.row.step _ - R.x s| at op
  unfold x projVal at op far dist ⊢
  unfold Row.size at hd hn Wd
  cases es : projBit R.row (R.input s) <;>
    cases et : projBit R.row (R.input t) <;>
    simp only [es,et,Bool.not_false,Bool.not_true,Row.step_down,Row.step_up,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or, or_false] at op far dist ⊢ <;>
    rw [abs_le] at dist <;> rcases lt_abs.mp far with g|g <;>
    rcases lt_abs.mp op with u|u <;> linarith

/-- Unwrap the paired discrepancy with the sign of the physical difference. -/
theorem small_signed (hs : Mesh s) (ht : Mesh t) (ha : |s| = 2)
    (ho : s*t ≤ 0) (hr : rho (s-t) = Qval) {p : ℝ}
    (hp : |p| ≤ k R.row/2+8)
    (hm : ModW (W R.row) p (R.x s - R.x t + W R.row/2)) :
    (tau R.row ≤ -3 → |p| ≤ k R.row/2+4) ∧
    (k R.row/2+4 < p → W R.row - Qval + 4 < R.x s - R.x t ∧ projBit R.row (R.input s) = true) ∧
    (p < -(k R.row/2+4) → R.x s - R.x t < -(W R.row - Qval + 4) ∧ projBit R.row (R.input s) = false) := by
  obtain ⟨a,b⟩ := R.small_antipodal hs ht ha ho hr
  have i := R.opposite_main hs ht ho
  rw [hr] at i
  have hk := R.k_nonneg
  rw [abs_le] at hp
  rcases lt_abs.mp a with g | g
  · have m : ModW (W R.row) p (R.x s - R.x t - W R.row/2) :=
      hm.trans ⟨1, by rw [Int.cast_one]; ring⟩
    rw [abs_of_pos (by linarith : 0 < R.x s - R.x t)] at i b
    have e := m.eq_of_lt (by rw [abs_lt]; unfold W at *; constructor <;> linarith)
    have h : p ≥ -(k R.row/2 + 4) := by unfold W at *; linarith
    refine ⟨?_,?_,by intro w; exfalso; linarith⟩
    · intro h'
      have z := le_of_not_gt (fun u => h'.not_gt (b u).1)
      rw [abs_le]; unfold W at *; constructor <;> linarith
    · intro h'
      have u : W R.row - Qval + 4 < R.x s - R.x t := by unfold W at *; linarith
      exact ⟨u,((b u).2.resolve_right (by intro w; linarith [w.1])).2⟩
  · rw [abs_of_neg (by linarith : R.x s - R.x t < 0)] at i b
    have e := hm.eq_of_lt (by rw [abs_lt]; unfold W at *; constructor <;> linarith)
    have h : p ≤ k R.row/2 + 4 := by unfold W at *; linarith
    refine ⟨?_,by intro w; exfalso; linarith,?_⟩
    · intro h'
      have z := le_of_not_gt (fun u => h'.not_gt (b u).1)
      rw [abs_le]; unfold W at *; constructor <;> linarith
    · intro h'
      have u : W R.row - Qval + 4 < -(R.x s - R.x t) := by unfold W at *; linarith
      exact ⟨by linarith,((b u).2.resolve_left (by intro w; linarith [w.1])).2⟩


private theorem diff_far (hs : Mesh s) (ht : Mesh t) (hr : rho (t-s) = Qval - 4)
    (bits : projBit R.row (R.input s) ≠ projBit R.row (R.input t)) :
    |R.x t - R.x s| ≤ W R.row - 36 := by
  by_contra! h
  have eq := R.turn_far_signed hs ht (by rw [hr]; linarith)
  have d := R.tau_gt
  unfold tau Row.size at d
  unfold x projVal at eq
  cases es : projBit R.row (R.input s) <;>
    cases et : projBit R.row (R.input t) <;>
    simp only [es,et,Row.step_down,Row.step_up] at eq bits <;>
    first | contradiction | linarith

private theorem large_mod {z y : ℝ}
    (m : ModW (W R.row) z y) (lo : 36 ≤ |y|) (hi : |y| ≤ W R.row - 36) :
    36 ≤ |z| := by
  by_contra! h
  have e := m.eq_of_lt (by linarith [abs_sub z y])
  linarith [show |z| = |y| by rw [e]]

private theorem same_direction (hs : Mesh s) (ht : Mesh t)
    (ha : |s| = 2) (ho : s*t ≤ 0) (hr : rho (s-t) = Qval)
    (far : W R.row - Qval + 4 < |R.x s - R.x t|) :
    projBit R.row (R.input s) = projBit R.row (R.input t) := by
  have h := C.joint_directed (b:=2) C.main_valid C.fixedHist R.hi.le (indexOf t) (indexOf s)
  rw [index_val hs,index_val ht] at h
  have a := h (C.inner_budget (by linarith)) (opposite_direction ho)
  rw [abs_sub_comm, hr] at a
  change Qval - _ < |R.input s - R.input t| ∧
      |R.input s - R.input t| < _ at a
  obtain ⟨hd, hn, _⟩ := width_bounds R.row
  by_contra bits
  have c : |R.x s - R.x t| = |(|R.input s - R.input t| - R.row.size)| := by
    have hn : projBit R.row (R.input t) = (!projBit R.row (R.input s)) := by
      cases e₁ : projBit R.row (R.input t) <;>
        cases e₂ : projBit R.row (R.input s) <;> simp_all
    have hi : Inward (R.input s) (R.input t) (projBit R.row (R.input s)) := by
      unfold Inward projBit at *
      simp only [decide_eq_true_eq]
      split
      · by_contra! hlt
        exact bits (by rw [decide_eq_true ‹_›, decide_eq_true (hlt.trans ‹_›)])
      · by_contra! hlt
        exact bits (by rw [decide_eq_false ‹_›, decide_eq_false
          (by linarith : ¬ R.input t < p0 R.row)])
    rw [x,x,projVal,projVal,hn,inward_distance R.row hi]
  rw [c] at far
  rcases lt_abs.mp far with e|e <;> linarith


private def SafeShort (s : ℝ) :=
  (projBit R.row (R.input s) = false ∧ -Qval-4 < R.x s ∧
    -Hval + R.row.size + Qval - 4 < R.input s) ∨
  (projBit R.row (R.input s) = true ∧ R.x s < Qval+4 ∧
    R.input s < Hval - R.row.size - Qval + 4)

/-- For a short row, only the larger antipode needs a sign restriction.
Switch the large label's step into a suffix of the small label. The
resulting gap cannot lie between the two forbidden intervals. -/
private theorem short_safe (hs : Mesh s) (ht : Mesh t) (ha : |s| = 2)
    (ho : s*t ≤ 0) (hr : rho (s-t) = Qval) (hτ : tau R.row ≤ -9) :
    R.SafeShort t := by
  obtain ⟨y,hy,acc⟩ := R.small_end hs ha
  have cmp (b : Bool) : Qval-4 < |R.input t + R.row.step b - R.x s| := by
    have h := C.suffix_test hs.1 (hs.1.dist ht.1) (opposite_direction ho)
      (C.bridge_step R.hi (R.controlled ht).path b) hy acc
    rw [hr] at h
    linarith
  obtain ⟨lo,hi⟩ := R.small_antipodal hs ht ha ho hr
  have cap := not_lt.mp (mt (fun u => (hi u).1) (show ¬ -3 < tau R.row by linarith))
  have w : W R.row = Nval - R.row.size := by
    unfold W k
    rw [abs_of_neg (by linarith : tau R.row < 0)]
    unfold tau;linarith
  have zero := p0_zero (show tau R.row < 0 by linarith)
  have ss := (R.prefix_x hs).2.bounds
  have si := (R.controlled hs).path.2.bounds
  have m := R.tau_gt
  unfold tau Row.size at m hτ
  unfold Row.size at w
  rw [abs_le] at cap
  cases bt : projBit R.row (R.input t)
  · left
    have xt : R.x t = R.input t + -R.row.u := by rw [x,projVal,bt,Row.step_down]
    have up := cmp true
    rw [Row.step_up] at up
    have g : Qval-4 < R.x t-R.x s := by
      rcases lt_abs.mp lo with h|h <;>rcases lt_abs.mp up with z|z <;>linarith
    refine ⟨bt,by linarith,?_⟩
    rw [xt] at g
    unfold x projVal projBit at g
    simp only [zero] at g
    by_cases h : R.input s < 0
    · rw [decide_eq_true h,Row.step_up] at g; unfold Row.size; linarith
    · rw [decide_eq_false h,Row.step_down] at g
      unfold Row.size
      linarith
  · right
    have xt : R.x t = R.input t + R.row.v := by rw [x,projVal,bt,Row.step_up]
    have dn := cmp false
    rw [Row.step_down] at dn
    have g : Qval-4 < R.x s-R.x t := by
      rcases lt_abs.mp lo with h|h <;>rcases lt_abs.mp dn with z|z <;>linarith
    refine ⟨bt,by linarith,?_⟩
    rw [xt] at g
    unfold x projVal projBit at g
    simp only [zero] at g
    unfold Row.size
    by_cases h : R.input s < 0
    · rw [decide_eq_true h,Row.step_up] at g; linarith
    · rw [decide_eq_false h,Row.step_down] at g; linarith

private theorem short_full (hs : Mesh s) (ht : Mesh t) (hmag : |s| ≤ |t|)
    (hr : rho (t-s) = Qval - 4) (hτ : tau R.row ≤ -9) {z : ℝ}
    (hm : ModW (W R.row) z (R.x t - R.x s))
    (b : R.SafeShort t) : 36 ≤ |z| := by
  have recov : R.TurnRecovers t := by
    by_contra hn
    rcases ht.1.cases with h|h
    · obtain ⟨bit,high,_⟩ := R.failed_pos ht (by linarith) hn
      rcases b with ⟨c,d,_⟩|⟨c,d,_⟩ <;> first | linarith | exact Bool.noConfusion (c.symm.trans bit)
    · obtain ⟨bit,low,_⟩ := R.failed_neg ht (by linarith) hn
      rcases b with ⟨c,d,_⟩|⟨c,d,_⟩ <;> first | linarith | exact Bool.noConfusion (c.symm.trans bit)
  have gap := R.recovered_test ht hs recov (C.main_budget ht.1) (ht.1.direction hmag)
  rw [hr,abs_sub_comm] at gap
  apply R.large_mod hm (by linarith)
  by_cases bit : projBit R.row (R.input s) = projBit R.row (R.input t)
  · have e : R.x t - R.x s = R.input t - R.input s := by
      rw [x,x,projVal,projVal,bit,add_sub_add_right_eq_sub]
    have u := (R.controlled hs).path.2.bounds
    have v := (R.controlled ht).path.2.bounds
    have w : W R.row = Nval - R.row.size := by
      unfold W k
      rw [abs_of_neg (by linarith : tau R.row < 0)]
      unfold tau
      linarith
    obtain ⟨Y,hy,hc⟩ := recov
    have ha := C.accurate_end ht.1 (by simpa using (R.prefix_x ht).append hy) hc
      (C.main_budget ht.1).1 (C.main_budget ht.1).2
    have cmp (c : Bool) : 36 < |R.input s + R.row.step c - R.x t| := by
      have h := C.suffix_test ht.1 (ht.1.dist hs.1) (ht.1.direction hmag)
        (C.bridge_step R.hi (R.controlled hs).path c) hy ha
      rw [hr] at h
      linarith
    have opp := R.tau_gt
    have zero := p0_zero (show tau R.row < 0 by linarith)
    unfold tau Row.size at opp hτ
    unfold Row.size at w
    rw [abs_le]
    rcases b with ⟨bb,_,pb⟩|⟨bb,_,pb⟩
    · have h := cmp true
      have pos := bit.trans bb
      simp only [projBit,zero,decide_eq_false_iff_not,not_lt] at pos
      rw [Row.step_up,x,projVal,bb,Row.step_down] at h
      unfold Row.size at pb
      rcases lt_abs.mp h with h | h <;>constructor <;>linarith
    · have h := cmp false
      have neg := bit.trans bb
      simp only [projBit,zero,decide_eq_true_eq] at neg
      rw [Row.step_down,x,projVal,bb,Row.step_up] at h
      unfold Row.size at pb
      rcases lt_abs.mp h with h | h <;>constructor <;>linarith
  · exact R.diff_far hs ht hr bit

/-- A small label pointing outwards cannot wrap close to a larger one. -/
private theorem small_full (hs : Mesh s) (ht : Mesh t) (hmag : |s| ≤ |t|)
    (hr : rho (t-s) = Qval - 4) (htau : 0 ≤ tau R.row) {z : ℝ}
    (hm : ModW (W R.row) z (R.x t - R.x s))
    (ordered : (22 < R.x s - R.x t ∧
        (projBit R.row (R.input s) = true ∨ projBit R.row (R.input t) = true)) ∨
      (22 < R.x t - R.x s ∧
        (projBit R.row (R.input s) = false ∨ projBit R.row (R.input t) = false))) : 22 ≤ |z| := by
  by_contra! bad
  have wrap := R.turn_wrap hm (by rw [lt_abs]; rcases ordered with ⟨h,_⟩|⟨h,_⟩
                                  · right; linarith
                                  · left; exact h) bad
  have realgap := R.turn_far_signed hs ht (by rw [hr]; linarith)
  have eq : projBit R.row (R.input s) = projBit R.row (R.input t) := by
    by_contra h
    linarith [R.diff_far hs ht hr h]
  have ord : (22 < R.x s - R.x t ∧ projBit R.row (R.input s) = true) ∨
      (22 < R.x t - R.x s ∧ projBit R.row (R.input s) = false) := by
    simpa only [← eq,or_self] using ordered
  have b := (R.prefix_x hs).2.bounds
  have hk := R.k_nonneg
  have recov : R.TurnRecovers t := by
    by_contra hn
    rcases lt_trichotomy t 0 with h|h|h
    · obtain ⟨bit,low,_⟩ := R.failed_neg ht h hn
      rcases ord with ⟨l,step⟩|⟨l,step⟩
      · exact Bool.noConfusion (bit.symm.trans
          (projBit_mono R.row (by linarith : R.input t ≤ R.input s) step))
      · rcases lt_abs.mp wrap with e|e <;> unfold W at * <;> linarith
    · rcases ht.1.cases with a|a <;> linarith
    · obtain ⟨bit,high,_⟩ := R.failed_pos ht h hn
      rcases ord with ⟨l,step⟩|⟨l,step⟩
      · rcases lt_abs.mp wrap with e|e <;> unfold W at * <;> linarith
      · exact Bool.noConfusion (step.symm.trans
          (projBit_mono R.row (by linarith : R.input s ≤ R.input t) bit))
  obtain ⟨y,hy,hc⟩ := recov
  have hb := C.main_budget ht.1
  have ha := C.accurate_end ht.1 (by simpa using (R.prefix_x ht).append hy) hc hb.1 hb.2
  have op := C.suffix_test ht.1 (ht.1.dist hs.1) (ht.1.direction hmag)
    (C.bridge_step R.hi (R.controlled hs).path (!projBit R.row (R.input s))) hy ha
  rw [hr] at op
  change Qval - 4 - 6 - 2 < |R.input s + R.row.step _ - R.x t| at op
  have dist := abs_le.mp (R.distance ht hs)
  have hd : W R.row = R.row.u + R.row.v := by
    unfold W k
    rw [abs_of_nonneg htau]
    unfold tau Row.size
    ring
  rcases ord with ⟨l,bit⟩|⟨l,bit⟩
  · have xs : R.x s = R.input s + R.row.v := by rw [x,projVal,bit,Row.step_up]
    rw [bit,Bool.not_true,Row.step_down] at op
    rcases lt_abs.mp wrap with e|e <;> rcases lt_abs.mp op with g|g <;> linarith
  · have xs : R.x s = R.input s + -R.row.u := by rw [x,projVal,bit,Row.step_down]
    rw [bit,Bool.not_false,Row.step_up] at op
    rcases lt_abs.mp wrap with e|e <;> rcases lt_abs.mp op with g|g <;> linarith

private def SharpPair (s t : ℝ) :=
  (R.x t - R.x s < Qval - 4 ∧
    ((-Qval+18 < R.x s ∧ projBit R.row (R.input s) = true) ∨
     (R.x t < Qval-18 ∧ projBit R.row (R.input t) = true))) ∨
  (R.x s - R.x t < Qval - 4 ∧
    ((R.x s < Qval-18 ∧ projBit R.row (R.input s) = false) ∨
     (-Qval+18 < R.x t ∧ projBit R.row (R.input t) = false)))

private theorem sharp_full (hs : Mesh s) (ht : Mesh t) (hmag : |s| ≤ |t|)
    (hr : rho (t-s) = Qval - 4) (htau : 0 ≤ tau R.row) {z : ℝ}
    (hm : ModW (W R.row) z (R.x t - R.x s))
    (h : R.SharpPair s t) : 22 ≤ |z| := by
  have lo : 22 < |R.x t - R.x s| := by
    by_contra! bad
    have ne : projBit R.row (R.input s) ≠ projBit R.row (R.input t) := by
      intro e
      have h := C.fixed_main R.hi.le ht hs
      rw [hr] at h
      change Qval - 4 - 8 < |R.input t - R.input s| ∧ _ at h
      rw [x,x,projVal,projVal,e,add_sub_add_right_eq_sub] at bad
      linarith
    have recov : R.TurnRecovers t := by
      by_contra hn
      rw [abs_le] at bad
      rcases ht.1.cases with l|l
      · obtain ⟨bit,high,_⟩ := R.failed_pos ht (by linarith) hn
        rcases h with ⟨_,⟨v,c⟩|⟨v,c⟩⟩|⟨_,⟨v,c⟩|⟨v,c⟩⟩ <;>
          first | linarith | exact ne (c.trans bit.symm) | exact Bool.noConfusion (c.symm.trans bit)
      · obtain ⟨bit,low,_⟩ := R.failed_neg ht (by linarith) hn
        rcases h with ⟨_,⟨v,c⟩|⟨v,c⟩⟩|⟨_,⟨v,c⟩|⟨v,c⟩⟩ <;>
          first | linarith | exact ne (c.trans bit.symm) | exact Bool.noConfusion (c.symm.trans bit)
    have a := R.recovered_test ht hs recov (C.main_budget ht.1) (ht.1.direction hmag)
    rw [hr,abs_sub_comm] at a
    linarith
  by_contra! bad
  have far := R.turn_wrap hm lo bad
  have d := R.k_nonneg
  unfold W at far
  apply bad.not_ge
  apply R.small_full hs ht hmag hr htau hm
  rcases h with ⟨e,⟨_,b⟩|⟨_,b⟩⟩|⟨e,⟨_,b⟩|⟨_,b⟩⟩
  · left; exact ⟨by rcases lt_abs.mp far with u|u <;> linarith,.inl b⟩
  · left; exact ⟨by rcases lt_abs.mp far with u|u <;> linarith,.inr b⟩
  · right; exact ⟨by rcases lt_abs.mp far with u|u <;> linarith,.inl b⟩
  · right; exact ⟨by rcases lt_abs.mp far with u|u <;> linarith,.inr b⟩

private theorem sharp_claim (hs : Mesh s) (ht : Mesh t) (ha : |s| = 2)
    (ho : s*t ≤ 0) (hr : rho (s-t) = Qval) {p : ℝ}
    (hp : |p| ≤ k R.row/2+8)
    (hm : ModW (W R.row) p (R.x s - R.x t + W R.row/2))
    (hdepth : 14 ≤ k R.row) (hbig : k R.row/2+4 < |p|) {a b : ℝ} (ma : Mesh a) (mb : Mesh b) :
    R.SharpPair s a ∧ R.SharpPair b t := by
  have u := R.small_signed hs ht ha ho hr hp hm
  have i := abs_le.mp (R.distance ma ht)
  have j := abs_le.mp (R.distance mb hs)
  have c := (R.prefix_x hs).2.bounds
  have d := (R.prefix_x ht).2.bounds
  have k₀ := R.k_nonneg
  rcases lt_abs.mp hbig with h|h
  · obtain ⟨g,v⟩ := u.2.1 h
    have w := R.same_direction hs ht ha ho hr (lt_abs.mpr (.inl g))
    unfold W at *
    exact ⟨.inl ⟨by linarith,.inl ⟨by linarith,v⟩⟩,
       .inl ⟨by linarith,.inr ⟨by linarith,w.symm.trans v⟩⟩⟩
  · obtain ⟨g,v⟩ := u.2.2 (by linarith)
    have w := R.same_direction hs ht ha ho hr (lt_abs.mpr (.inr (by linarith)))
    unfold W at *
    exact ⟨.inr ⟨by linarith,.inl ⟨by linarith,v⟩⟩,
       .inr ⟨by linarith,.inr ⟨by linarith,w.symm.trans v⟩⟩⟩


private theorem tight_anti (hs : Mesh s) (ht : Mesh t) (ha : |s| = 2)
    (ho : s*t ≤ 0) (hr : rho (s-t) = Qval) {p : ℝ}
    (hp : |p| ≤ k R.row/2+4)
    (hm : ModW (W R.row) p (R.x s - R.x t + W R.row/2)) :
    Qval-4 < |R.x s-R.x t| ∧ |R.x s-R.x t| ≤ W R.row-Qval+4 := by
  have h := (R.small_antipodal hs ht ha ho hr).1
  have e := abs_le.mp (R.distance hs ht)
  refine ⟨h, ?_⟩
  rw [abs_le] at hp
  rcases lt_abs.mp h with a|a
  · have m : ModW (W R.row) p (R.x s - R.x t - W R.row/2) :=
      hm.trans ⟨1, by rw [Int.cast_one]; ring⟩
    have v := m.eq_of_lt (by rw [abs_lt]; unfold W at *; constructor <;> linarith [R.k_nonneg])
    rw [abs_of_pos (by linarith : 0 < R.x s-R.x t)]
    unfold W at *
    linarith
  · have v := hm.eq_of_lt (by rw [abs_lt]; unfold W at *; constructor <;> linarith [R.k_nonneg])
    rw [abs_of_neg (by linarith : R.x s-R.x t < 0)]
    unfold W at *
    linarith

/-- A first jump has already been paid. Keep the unbroken segment up to
the present point, so a second jump can still be charged at any vertex. -/
private theorem follow_after_bridge {i : ℕ} (hi : i ≤ C.n)
    {t p q z w y : ℝ} {a d : List Row}
    (e : C.body = a ++ d ++ C.body.drop i)
    (ha : Bridge a (C.w+t) p) (hd : Strip d q z)
    (hy : C.Suffix i w y)
    (lo : 8 + |p-q| ≤ C.Phi (t+y)) (up : |z-w| < Nval-8) :
    ∃ x, C.Suffix i z x ∧ |x-y| < Nval-8 := by
  induction hi using Nat.decreasingInduction generalizing d z w with
  | self =>
    unfold Suffix n at hy ⊢
    rw [List.drop_length] at hy ⊢
    rw [hy.1] at up
    exact ⟨z,.nil hd.2,up⟩
  | of_succ j hj ih =>
    have low : 8 < |z-w| := by linarith [C.splice_two e ha hd hy]
    unfold Suffix at hy ⊢
    rw [List.drop_eq_getElem_cons hj] at hy ⊢ e
    obtain ⟨hw,c,hc⟩ := run_cons.mp hy
    obtain ⟨b,hb,_,h⟩ := follow_other_step (C.size_bounds j hj).2 hd.2 hw
      (show C.body[j].Legal w c from hc.start) low up
    have hstep : Strip [C.body[j]] z (z+C.body[j].step b) := .cons hd.2 b (.nil hb)
    have e' : C.body = a ++ (d ++ [C.body[j]]) ++ C.body.drop (j+1) := by
      simpa only [List.append_assoc,List.singleton_append] using e
    obtain ⟨x,hx,g⟩ := ih e' (hd.append hstep) hc h
    exact ⟨x,.cons hd.2 b hx,g⟩

/-- At a short projected edge the other small label has no outer suffix.
The bridge at the large label would otherwise let one follow the two small
suffixes to within N-8 of each other, despite their opposite outer ends. -/
private theorem central_partner {i : ℕ} (hi : i ≤ C.n) {a p X U y : ℝ}
    (ha : Mesh a) (ht : Mesh t) (anti : |t-a|=Qval)
    (side : (s=2 ∧ a= -2) ∨ (s= -2 ∧ a=2))
    (p₀ : C.Bridged i t p) (cost : |p-X| ≤ 14)
    (hx : InStrip X) (w : |X-U| < Nval-8)
    (outer : ∀ x, C.Suffix i X x → Hval-C.f < |s+x|)
    (path : C.Prefix i a U) (hy : C.Suffix i U y) :
    |a+y| < C.r := by
  rcases C.endpoint_alternative (by simpa using path.append hy : Strip C.body (C.w+a) y)
      with cen|ext
  · exact cen
  have acc : |sgn a * (a+y) - Hval| ≤ 2 := by
    rw [abs_le]
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sgn] <;>
      rcases lt_abs.mp ext with h|h <;> constructor <;> linarith [hy.2.bounds,C.f_lt]
  have h₀ : rho (a-t) = Qval := by rw [abs_sub_comm t a] at anti; rw [rho_eq_abs anti.le,anti]
  have h₁ : 0 ≤ a*(a-t) := by
    rcases ha.1.cases with g|g
    · apply mul_nonneg (by linarith)
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at anti
      rcases anti with v|v <;> linarith [abs_le.mp ht.1.2]
    · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at anti
      rcases anti with v|v <;> linarith [abs_le.mp ht.1.2]
  have h := C.outer_test ha.1 (ha.1.dist ht.1) h₁ acc
  rw [h₀] at h
  have e : C.body = C.body.take i ++ [] ++ C.body.drop i := by simp
  obtain ⟨x,hx',d⟩ := follow_after_bridge hi e p₀ (.nil hx) hy (by linarith) w
  have ox := outer x hx'
  exfalso
  rw [abs_lt] at d
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases lt_abs.mp ox with a|a <;>
    rcases lt_abs.mp ext with b|b <;> linarith [hy.2.bounds,hx'.2.bounds,C.f_lt]

/-- The central partner is shared by both large labels. Its signed
discrepancy cancels from one of the two affine alternatives. -/
private theorem three_arc_cost {s a t b y z : ℝ} (hy : InStrip y)
    (side : (s=2 ∧ a = -2 ∧ b = -Qval+2) ∨ (s = -2 ∧ a=2 ∧ b=Qval-2))
    (rev : t= -b) (out : Hval-C.f < |s+y|) (cent : |a+z| < C.r) :
    Qval-4 ≤ C.Phi (b+y) ∧ C.Phi (b+y) ≤ Qval ∧
    Qval-4 ≤ C.Phi (t+z) ∧ Qval-8 < C.Phi (b+z) ∧
    3*Qval-12+C.f ≤ C.Phi (b+y)+C.Phi (b+z)+C.Phi (t+z) := by
  have h := C.f_add_r
  have p := C.f_lt
  have q := C.r_lt
  rw [abs_lt] at cent
  rw [C.phi_eq_min,C.phi_eq_min,C.phi_eq_min]
  subst t
  rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have lo : Hval-2-C.f < y := by rcases lt_abs.mp out with g|g <;> linarith [hy.bounds]
    have hi := hy.bounds.2
    rw [abs_of_pos (by linarith : 0 < -Qval+2+y),
        abs_of_neg (by linarith : -Qval+2+z<0),
        abs_of_pos (by linarith : 0< -(-Qval+2)+z)]
    have U := min_le_left (-Qval+2+y-C.r) (Hval-C.f-(-Qval+2+y))
    have V := min_le_right (-Qval+2+y-C.r) (Hval-C.f-(-Qval+2+y))
    refine ⟨le_min (by linarith) (by linarith), by linarith, le_min (by linarith) (by linarith),
      lt_min (by linarith) (by linarith), ?_⟩
    simp only [add_min,min_add,le_min_iff]
    repeat' first | constructor | linarith
  · have hi : y < -Hval+2+C.f := by rcases lt_abs.mp out with g|g <;> linarith [hy.bounds]
    have lo := hy.bounds.1
    rw [abs_of_neg (by linarith : Qval-2+y<0),
        abs_of_pos (by linarith : 0<Qval-2+z),
        abs_of_neg (by linarith : -(Qval-2)+z<0)]
    have U := min_le_left (-(Qval-2+y)-C.r) (Hval-C.f- -(Qval-2+y))
    have V := min_le_right (-(Qval-2+y)-C.r) (Hval-C.f- -(Qval-2+y))
    refine ⟨le_min (by linarith) (by linarith), by linarith, le_min (by linarith) (by linarith),
      lt_min (by linarith) (by linarith), ?_⟩
    simp only [add_min,min_add,le_min_iff]
    repeat' first | constructor | linarith

/-- Orient the short edge with the small label high. Either both heights
are high and close, or this is the upper-to-lower wrap. -/
private def Mode (D X Y Y' : ℝ) : Prop :=
  (Qval+4 < Y ∧ |Y-X| ≤ 14 ∧ Y'=Y-D) ∨ (Hval-20 < X ∧ D-14 < X-Y ∧ Y'=Y+D)

private theorem mode_high {D X Y Y' : ℝ} (h : Mode D X Y Y') : Qval-10 < X := by
  rcases h with ⟨_,h,_⟩|h
  · linarith [abs_le.mp h]
  linarith

/-- If the small endpoint is at the top, the alternate bridge from
the antipode supplies the complement of the direct distance. -/
private theorem mode_arc (hs : Mesh s) {b y : ℝ} (hb : Mesh b)
    (w : W R.row = R.row.u+R.row.v) (d : 2*Qval+27 < W R.row)
    (h : (Qval-10 < R.x s ∧ projBit R.row (R.input s) = false) ∨
        (R.x s < -Qval+10 ∧ projBit R.row (R.input s) = true))
    (hy : C.Suffix (R.idx+1) (R.x s) y) (m : C.Phi (b+y) ≤ Qval) :
    C.Phi (b+y) ≤ W R.row - |R.x s-R.x b| := by
  by_contra! bad
  have lim := R.distance hs hb
  have h₁ := (R.controlled hs).path.2.bounds
  have h₂ := (R.controlled hb).path.2.bounds
  have h₃ := (R.prefix_x hb).2.bounds
  have cmp (c : Bool) := C.splice (C.bridge_step R.hi (R.controlled hb).path c) hy
  rcases h with ⟨hi,j⟩|⟨hi,j⟩
  · have g : 0 < R.x s-R.x b := by
      rcases lt_abs.mp (show W R.row-Qval < |R.x s-R.x b| by linarith) with g|g <;> linarith
    rw [abs_of_pos g] at bad lim
    have b' : projBit R.row (R.input b) = false := by
      by_contra! neg
      have be := Bool.eq_true_of_not_eq_false neg
      rw [x,x,projVal,projVal,j,be,Row.step_down,Row.step_up] at bad
      linarith
    have e : R.x b = R.input b + -R.row.u := by rw [x,projVal,b',Row.step_down]
    have k := cmp true
    change _ < |R.input b + R.row.v - R.x s| at k
    rcases lt_abs.mp k with l|l <;> linarith
  · have g : R.x s-R.x b < 0 := by
      rcases lt_abs.mp (show W R.row-Qval < |R.x s-R.x b| by linarith) with g|g <;> linarith
    rw [abs_of_neg g] at bad lim
    have b' : projBit R.row (R.input b) = true := by
      by_contra! neg
      have be := Bool.eq_false_iff.mpr neg
      rw [x,x,projVal,projVal,j,be,Row.step_up,Row.step_down] at bad
      linarith
    have e : R.x b = R.input b + R.row.v := by rw [x,projVal,b',Row.step_up]
    have k := cmp false
    change _ < |R.input b + -R.row.u - R.x s| at k
    rcases lt_abs.mp k with l|l <;> linarith

private def Aligned (v w : ℝ) : Prop := (0 < v ∧ w < 0) ∨ (v < 0 ∧ 0 < w)

private theorem metric_close (C : TwoRefContext) {D X Y Y' Z U v w m m' : ℝ}
    (d : 2*Qval+27 < D) (du : D ≤ 2*Qval+42)
    (_hy : Y ≤ Hval) (hz : Z ≤ Hval) (hu : U ≤ Hval)
    (dist : |Y-X| ≤ D) (dist' : |Z-U| ≤ D) (_zy : |Z-Y| ≤ D) (ux : |U-X| ≤ D)
    (mode : Mode D X Y Y')
    (i : Qval-4 < |X-Z| ∧ |X-Z| ≤ D-Qval+4)
    (j : Qval-4 < |U-Y| ∧ |U-Y| ≤ D-Qval+4)
    (lo : Qval-4 ≤ m) (l : m ≤ |X-Z|) (u : m ≤ D-|X-Z|)
    (price : Qval-12 < |Z-U|) (joint : 3*Qval-12+C.f < m + |Z-U| + m')
    (ml : Qval-4 ≤ m') (l' : m' ≤ |Y-U|) (u' : m' ≤ |Y'-U|)
    (hv : |v| < 14) (hw : Qval-12 < |w|) (link : |v+w| ≤ 50)
    (away : 6 < |v|) (mv : ModW D v (Y-X)) (mw : ModW D w (Z-U)) : Aligned v w := by
  have fx := C.f_pos
  have d' := abs_le.mp dist
  have a := abs_lt.mp hv
  have c := abs_le.mp link
  have h : |w| < 64 := by rw [abs_lt]; constructor <;> linarith
  have h' := abs_lt.mp h
  have norm (left : m+(Z-U)+m' ≤ D-v)
      (right : m+(U-Z)+m' ≤ D+v) : Aligned v w := by
    have bound : m+|Z-U| ≤ D-Qval+4+|v| := by
      rcases le_total 0 (Z-U) with t|t
      · rw [abs_of_nonneg t]
        linarith [neg_le_abs v]
      rw [abs_of_nonpos t]
      linarith [le_abs_self v]
    have e := mw.eq_of_lt (by linarith [abs_sub w (Z-U)])
    rw [e] at c ⊢
    rcases lt_abs.mp price with p|p
    · rw [abs_of_pos (by linarith : 0 < Z-U)] at joint
      right; rcases lt_abs.mp away with g|g <;>constructor <;>linarith
    rw [abs_of_neg (by linarith : Z-U < 0)] at joint
    left; rcases lt_abs.mp away with g|g <;>constructor <;>linarith
  rcases mode with ⟨pos,g,alt⟩|⟨top,wrap,alt⟩
  · have vv := mv.eq_of_lt (by linarith [abs_sub v (Y-X)])
    have e : U < Y-Qval+4 := by rcases lt_abs.mp j.1 with t|t <;> linarith
    rw [alt,abs_of_nonpos (by linarith [abs_le.mp j.2] : Y-D-U≤0)] at u'
    rw [abs_of_pos (by linarith : 0<Y-U)] at l'
    rcases lt_abs.mp i.1 with t|t
    · rw [abs_of_pos (by linarith : 0<X-Z)] at l u
      apply norm
      · linarith [abs_le.mp j.2]
      linarith
    · have g' : 0 < v := by linarith
      have q : 0 < Z-U := by linarith
      rw [abs_of_pos q] at price dist'
      refine .inl ⟨g',?_⟩
      by_contra! bad
      have ww := mw.eq_of_lt (by
        rw [abs_lt]
        have b : 0 < w := by rcases lt_abs.mp hw with e|e <;> linarith
        constructor <;> linarith)
      linarith
  · have vv : v = Y-X+D := by
      have m' : ModW D v (Y-X+D) := mv.trans ⟨-1,by rw [Int.cast_neg,Int.cast_one];ring⟩
      exact m'.eq_of_lt (by rw [abs_lt]; constructor <;> linarith)
    have e : U > Y+Qval-4 := by
      rcases lt_abs.mp j.1 with t|t <;> linarith [abs_le.mp ux]
    have f : Z < X-Qval+4 := by
      rcases lt_abs.mp i.1 with t|t <;> linarith [abs_le.mp _zy]
    rw [abs_of_pos (by linarith : 0<X-Z)] at l u
    rw [alt,abs_of_nonneg (by linarith [abs_le.mp j.2] : 0 ≤ Y+D-U)] at u'
    rw [abs_of_neg (by linarith : Y-U<0)] at l'
    apply norm
    · linarith
    linarith [abs_le.mp j.2]

private def alt (t : ℝ) := R.input t + R.row.step (!projBit R.row (R.input t))

private theorem close_edge_geometry (hs : Mesh s) (ht : Mesh t) (hmag : |s| ≤ |t|)
    (hr : rho (t-s) = Qval - 4) (htau : 0 ≤ tau R.row) (deep : 27 < k R.row)
    {z : ℝ} (hm : ModW (W R.row) z (R.x t - R.x s)) (hz : |z| < 14) :
    ((Mode (W R.row) (R.x s) (R.x t) (R.alt t) ∧ projBit R.row (R.input s) = false) ∨
     (Mode (W R.row) (-R.x s) (-R.x t) (-R.alt t) ∧ projBit R.row (R.input s) = true)) ∧
    ∃ c, |R.input t + R.row.step c - R.x s| ≤ 14 := by
  have w : W R.row = R.row.u+R.row.v := by
    unfold W k
    rw [abs_of_nonneg htau]
    unfold tau Row.size; ring
  have up' (j : projBit R.row (R.input t) = true) : R.alt t = R.x t-W R.row := by
    rw [alt,x,projVal,j,Bool.not_true,Row.step_down,Row.step_up,w];ring
  have down' (j : projBit R.row (R.input t) = false) : R.alt t = R.x t+W R.row := by
    rw [alt,x,projVal,j,Bool.not_false,Row.step_down,Row.step_up,w];ring
  by_cases gap : |R.x t-R.x s| ≤ 14
  · refine ⟨?_,projBit R.row (R.input t),gap⟩
    have ne : projBit R.row (R.input s) ≠ projBit R.row (R.input t) := by
      intro e
      have h := C.fixed_main R.hi.le ht hs
      rw [hr] at h
      change Qval - 4 - 8 < |R.input t-R.input s| ∧ _ at h
      rw [x,x,projVal,projVal,e,add_sub_add_right_eq_sub] at gap
      linarith
    have fail : ¬ R.TurnRecovers t := by
      intro h
      have v := R.recovered_test ht hs h (C.main_budget ht.1) (ht.1.direction hmag)
      rw [hr,abs_sub_comm] at v
      linarith
    rcases ht.1.cases with v|v
    · obtain ⟨bit,h,_⟩ := R.failed_pos ht (by linarith) fail
      exact .inl ⟨.inl ⟨h,gap,up' bit⟩,Bool.eq_false_iff.mpr (fun e => ne (e.trans bit.symm))⟩
    · obtain ⟨bit,h,_⟩ := R.failed_neg ht (by linarith) fail
      exact .inr ⟨.inl ⟨by linarith,by rwa [neg_sub_neg,abs_sub_comm],by linarith [down' bit]⟩,
        Bool.eq_true_of_not_eq_false (fun e => ne (e.trans bit.symm))⟩
  have far := R.turn_wrap hm (lt_of_not_ge gap) hz
  have eq : projBit R.row (R.input s) = projBit R.row (R.input t) := by
    by_contra h
    linarith [R.diff_far hs ht hr h]
  have signed := R.turn_far_signed hs ht (by rw [hr]; linarith)
  have w : W R.row = R.row.u+R.row.v := by
    unfold W k
    rw [abs_of_nonneg htau]
    unfold tau Row.size; ring
  have hk : k R.row = R.row.u+R.row.v-Hval := abs_of_nonneg htau
  have bounds := abs_le.mp (p0_abs R.row)
  rw [max_eq_left htau] at bounds
  have ht' := (R.controlled ht).path.2.bounds
  have hs' := (R.controlled hs).path.2.bounds
  rcases lt_abs.mp far with pos|neg
  · have up : projBit R.row (R.input s) = true := by
      by_contra! h
      have d : projBit R.row (R.input s) = false := Bool.eq_false_iff.mpr h
      linarith [R.small_full hs ht hmag hr htau hm (.inr ⟨by unfold W at *; linarith,.inl d⟩)]
    have pi : R.input t < p0 R.row := by simpa [projBit] using eq.symm.trans up
    have pv := min_le_right (Hval-R.row.v) (max 0 (R.row.u-Hval))
    change p0 R.row ≤ _ at pv
    have u : 0 < R.row.u-Hval := by
      by_contra! v
      rw [max_eq_left v] at pv
      linarith
    rw [max_eq_right u.le] at pv
    have step : projBit R.row (R.input t) = true := eq.symm.trans up
    have XS : R.x s < -Hval+20 := by rw [x,projVal,up,Row.step_up]; linarith
    refine ⟨.inr ⟨.inr ⟨by linarith,by linarith,by linarith [up' step]⟩,up⟩,false,?_⟩
    have eq' : R.x t = R.input t+R.row.v := by rw [x,projVal,step,Row.step_up]
    rw [Row.step_down,abs_le]
    constructor <;> linarith [abs_le.mp (R.distance ht hs)]
  · have down : projBit R.row (R.input s) = false := by
      by_contra! h
      have d : projBit R.row (R.input s) = true := Bool.eq_true_of_not_eq_false h
      linarith [R.small_full hs ht hmag hr htau hm (.inl ⟨by unfold W at *; linarith,.inl d⟩)]
    have pi : p0 R.row ≤ R.input t := by simpa [projBit] using eq.symm.trans down
    have v : p0 R.row = Hval-R.row.v := by
      unfold p0 at *
      rw [min_eq_left (by
        by_contra! e
        rw [min_eq_right e.le] at pi
        linarith [le_max_left (0:ℝ) (R.row.u-Hval)])]
    have step : projBit R.row (R.input t) = false := eq.symm.trans down
    unfold tau Row.size at bounds
    have XS : Hval-20 < R.x s := by rw [x,projVal,down,Row.step_down]; linarith
    refine ⟨.inl ⟨.inr ⟨XS,by linarith,down' step⟩,down⟩,true,?_⟩
    have eq' : R.x t = R.input t+ -R.row.u := by rw [x,projVal,step,Row.step_down]
    rw [Row.step_up,abs_le]
    constructor <;> linarith [abs_le.mp (R.distance ht hs)]

/-- The only near reversal left after the directional splice is a
retained descent, of magnitude at most four above the period. -/
def Overlap (s t v : ℝ) : Prop :=
  -6 ≤ v ∧ v < 0 ∧ R.radius = 0 ∧
  R.x t-R.x s=v ∧ R.input t-R.input s=v-W R.row ∧ R.output t-R.output s=v-W R.row

private theorem near_reversal (hs : Mesh s) (ht : Mesh t) (hmag : |s| ≤ |t|)
    (hlarge : 22 ≤ |t|) (hr : rho (t-s) = Qval-4)
    (htau : 0 ≤ tau R.row) {v : ℝ} (hm : ModW (W R.row) v (R.x t - R.x s))
    (c : Bool) (cost : |R.input t + R.row.step c - R.x s| ≤ 14)
    (bad : |v| ≤ 6) :
    (0 < t ∧ R.Overlap s t v) ∨ (t < 0 ∧ R.Overlap t s (-v)) := by
  have width : W R.row = R.row.u + R.row.v := by
    unfold W k
    rw [abs_of_nonneg htau]
    unfold tau Row.size;ring
  have rad : R.radius=0 := by rw [radius,width,Row.size];ring
  have mod : ModW (W R.row) (R.x t) (R.input t+R.row.step c) := by
    rw [x,projVal]
    cases projBit R.row (R.input t) <;> cases c
    · exact ModW.refl _
    · exact ⟨-1,by rw [Int.cast_neg, Int.cast_one,Row.step_down,Row.step_up,width];ring⟩
    · exact ⟨1,by rw [Int.cast_one,Row.step_down,Row.step_up,width];ring⟩
    · exact ModW.refl _
  have eq := (hm.trans (mod.sub (ModW.refl (R.x s)))).eq_of_lt
    (by unfold W;linarith [R.k_nonneg,abs_sub v (R.input t+R.row.step c-R.x s)])
  have hp := (R.controlled ht).path
  have hx := (R.prefix_x hs).2
  have hd : -20 ≤ tau R.row ∧ tau R.row ≤ 46 :=
    ⟨R.tau_gt.le,by linarith [(le_abs_self _).trans R.k_le]⟩
  have hdp : tau R.row ≤ 42+C.r-C.r := by linarith [(le_abs_self _).trans R.k_le]
  have hc := (R.controlled ht).control
  unfold Controlled at hc
  have no : ¬(if c then R.x s ≤ R.input t + R.row.step c else R.input t + R.row.step c ≤ R.x s) := by
    intro d
    obtain ⟨y,K,run,price⟩ := C.fold_signed (P:=48) (M:=42+C.r) (by norm_num) (by linarith [C.r_pos]) R.hi ht.1 hp c hx
      hd hdp (by rw [eq] at bad;exact bad.trans (by norm_num)) (by change |R.input t+R.row.step c-R.x s|+4 ≤ 42+C.r;linarith [C.r_pos]) d
      (by change C.gap R.idx t (R.input t)+|R.input t+R.row.step c-R.x s| ≤ _
          linarith [(C.kappa_bounds ht.1 C.main_valid).2.1,C.A_bounds t,C.f_lt])
      (.inl hlarge) hs.1 (ht.1.direction hmag) (by
        rw [rho_eq_min (ht.1.dist hs.1)] at hr
        constructor <;>linarith [C.f_lt,C.f_add_r,min_le_left |t-s| (Hval-|t-s|),min_le_right |t-s| (Hval-|t-s|)])
    have g := C.fold_bridge (R.prefix_x hs).bridge run
    rw [sub_self,abs_zero] at g
    linarith
  have dist := abs_le.mp (R.distance ht hs)
  have step : projBit R.row (R.input t) = c := by
    unfold x projVal at dist
    cases b : projBit R.row (R.input t) <;> cases c <;>
      first | rfl | (
        rw [b] at dist
        simp only [Row.step_up,Row.step_down,Bool.false_eq_true,ite_true,ite_false] at no dist
        unfold x projVal at no
        linarith)
  have ev : R.x t-R.x s=v := by rw [eq,x,projVal,step]
  have sol := C.fixed_main R.hi.le ht hs
  rw [hr] at sol
  change Qval-4-8 < |R.input t-R.input s| ∧ _ at sol
  have ne : projBit R.row (R.input s) ≠ c := by
    intro g
    rw [x,x,projVal,projVal,g,step,add_sub_add_right_eq_sub] at ev
    rw [ev] at sol;linarith
  have fail : ¬ R.TurnRecovers t := by
    intro h
    have a := R.recovered_test ht hs h (C.main_budget ht.1) (ht.1.direction hmag)
    rw [hr,abs_sub_comm,ev] at a
    linarith
  have out (x y : ℝ) (xt : Mesh x) (yt : Mesh y) (z : ℝ) (zz : -6 ≤ z ∧ z<0)
      (sep : rho (y-x)=Qval-4) (inp : R.input y-R.input x=z-W R.row) : R.output y-R.output x=z-W R.row := by
    have d := C.fixed_main R.hi yt xt
    change rho (y-x)-8 < |R.output y-R.output x| ∧ _ at d
    have ww := R.width_pos
    have ord : R.input y ≤ R.input x := by linarith
    have m := (C.rule_spec R.hi).mono ord
    have eout (a : ℝ) : R.output a = R.input a + R.row.step (C.rule R.idx R.hi (R.input a)) :=
      C.height_step R.hi a
    rw [eout,eout] at d ⊢
    cases ex : C.rule R.idx R.hi (R.input x) <;> cases ey : C.rule R.idx R.hi (R.input y)
    · rw [add_sub_add_right_eq_sub];exact inp
    · rw [ex,ey] at d
      simp only [Row.step_up,Row.step_down] at d ⊢
      rcases lt_abs.mp d.1 with g|g <;>linarith
    · rw [ex,ey] at m
      simp at m
    rw [add_sub_add_right_eq_sub];exact inp
  rw [abs_le] at bad
  rcases ht.1.cases with h|h
  · obtain ⟨bit,_,_⟩ := R.failed_pos ht (by linarith) fail
    have e := step.symm.trans bit
    rw [e] at no ne eq
    have bs : projBit R.row (R.input s)=false := Bool.eq_false_iff.mpr ne
    have neg : v<0 := by simp only [ite_true] at no;linarith
    have inp : R.input t-R.input s=v-W R.row := by
      rw [x,x,projVal,projVal,bit,bs,Row.step_up,Row.step_down] at ev;linarith
    exact .inl ⟨by linarith,bad.1,neg,rad,ev,inp,out s t hs ht v ⟨bad.1,neg⟩ hr inp⟩
  obtain ⟨bit,_,_⟩ := R.failed_neg ht (by linarith) fail
  have e := step.symm.trans bit
  rw [e] at no ne eq
  have bs : projBit R.row (R.input s)=true := Bool.eq_true_of_not_eq_false ne
  have neg : -v<0 := by simp only [Bool.false_eq_true,ite_false] at no;linarith
  have inp : R.input s-R.input t= -v-W R.row := by
    rw [x,x,projVal,projVal,bit,bs,Row.step_up,Row.step_down] at ev;linarith
  exact .inr ⟨by linarith,by linarith,neg,rad,by linarith,inp,
    out t s ht hs (-v) ⟨by linarith,neg⟩ (by rwa [rho_sub_comm]) inp⟩

private theorem close_edge (hs : Mesh s) (ht : Mesh t) {a b : ℝ}
    (ma : Mesh a) (mb : Mesh b) (hmag : |s| ≤ |t|)
    (side : (s=2 ∧ a = -2 ∧ b = -Qval+2) ∨ (s = -2 ∧ a=2 ∧ b=Qval-2))
    (anti : |t-a|=Qval) (rev : t= -b) (hr : rho (t-s) = Qval-4)
    (htau : 0 ≤ tau R.row) (deep : 27 < k R.row)
    (i : Qval-4 < |R.x s-R.x b| ∧ |R.x s-R.x b| ≤ W R.row-Qval+4)
    (j : Qval-4 < |R.x a-R.x t| ∧ |R.x a-R.x t| ≤ W R.row-Qval+4)
    {v w : ℝ} (hm : ModW (W R.row) v (R.x t - R.x s))
    (hg : ModW (W R.row) w (R.x b - R.x a))
    (hv : |v| < 14) (hw : Qval-12 < |w|) (link : |v+w| ≤ 50) : Aligned v w ∨
      ((0<t ∧ R.Overlap s t v) ∨ (t<0 ∧ R.Overlap t s (-v))) := by
  have d : 2*Qval+27 < W R.row := by unfold W; linarith
  have du : W R.row ≤ 2*Qval+42 := by unfold W; have x:=R.k_fit; unfold threshold at x;linarith
  have e : W R.row = R.row.u + R.row.v := by
    unfold W k
    rw [abs_of_nonneg htau]
    unfold tau Row.size; ring
  obtain ⟨mode,c,cost⟩ := R.close_edge_geometry hs ht hmag hr htau deep hm hv
  by_cases away : 6 < |v|
  swap
  · exact .inr (R.near_reversal hs ht hmag (by
      rcases side with h|h <;>rw [rev,h.2.2] <;>norm_num [Qval]) hr htau hm c cost (le_of_not_gt away))
  left
  have all_outer (y : ℝ) (hy : C.Suffix (R.idx+1) (R.x s) y) : Hval-C.f < |s+y| := by
    rcases C.endpoint_alternative (by simpa using (R.prefix_x hs).append hy :
      Strip C.body (C.w+s) y) with cent|h
    · have g := C.central_suffix (hs.1.dist ht.1)
        (C.bridge_step R.hi (R.controlled ht).path c) hy cent
      rw [rho_sub_comm, hr] at g
      change _ < |R.input t + R.row.step c - R.x s| at g
      linarith
    exact h
  obtain ⟨a₀,ha₀⟩ := C.frontier_continue R.hi (R.prefix_x ma).2
  have cent := central_partner R.hi ma ht anti (s:=s) (by
    rcases side with h|h
    · exact .inl ⟨h.1,h.2.1⟩
    exact .inr ⟨h.1,h.2.1⟩) (C.bridge_step R.hi (R.controlled ht).path c)
    cost (R.prefix_x hs).2 (by
      have d := R.distance hs ma
      unfold W at d
      linarith [R.k_le]) all_outer (R.prefix_x ma) ha₀
  obtain ⟨y,hy⟩ := C.frontier_continue R.hi (R.prefix_x hs).2
  have outer := all_outer _ hy
  obtain ⟨lo,hi,ml,p,mj⟩ := three_arc_cost hy.2 side rev outer cent
  have l' := (C.splice (R.prefix_x ht).bridge ha₀).le
  have u' : C.Phi (t+a₀) ≤ |R.alt t-R.x a| :=
    (C.splice (C.bridge_step R.hi (R.controlled ht).path (!projBit R.row (R.input t))) ha₀).le
  have g := C.splice (R.prefix_x mb).bridge ha₀
  have price : Qval-12 < |R.x b-R.x a| := by linarith
  have joint : 3*Qval-12+C.f < C.Phi (b+y)+|R.x b-R.x a|+C.Phi (t+a₀) := by linarith
  have l := (C.splice (R.prefix_x mb).bridge hy).le
  rw [abs_sub_comm] at l
  have u := R.mode_arc hs mb e d (by
    rcases mode with ⟨h,r⟩|⟨h,r⟩
    · exact .inl ⟨mode_high h,r⟩
    exact .inr ⟨by linarith [mode_high h],r⟩) hy hi
  have yt := (R.prefix_x ht).2.bounds
  have zb := (R.prefix_x mb).2.bounds
  have ua := (R.prefix_x ma).2.bounds
  rcases mode with ⟨h,_⟩|⟨h,_⟩
  · exact metric_close C d du yt.2 zb.2 ua.2 (R.distance ht hs) (R.distance mb ma)
      (R.distance mb ht) (R.distance ma hs) h i j lo l u price joint ml l' u' hv hw link away hm hg
  have flip (x y : ℝ) : |-x - -y| = |x-y| := by rw [neg_sub_neg,abs_sub_comm]
  have modneg {x y z : ℝ} (he : ModW (W R.row) z (x-y)) :
      ModW (W R.row) (-z) (-x- -y) := by
    obtain ⟨m,g⟩ := he
    exact ⟨-m,by rw [Int.cast_neg,neg_mul,←g];ring⟩
  have hh : Aligned (-v) (-w) := by
    apply metric_close C d du (by linarith : -R.x t ≤ Hval) (by linarith : -R.x b ≤ Hval)
      (by linarith : -R.x a ≤ Hval) (m:=C.Phi (b+y)) (m':=C.Phi (t+a₀)) _ _ _ _ h
    · rwa [flip]
    · rwa [flip]
    · exact lo
    · rwa [flip]
    · rwa [flip]
    · rwa [flip]
    · rwa [flip]
    · exact ml
    · rwa [flip]
    · rwa [flip]
    · rwa [abs_neg]
    · rwa [abs_neg]
    · rwa [←neg_add,abs_neg]
    · rwa [abs_neg]
    · exact modneg hm
    · exact modneg hg
    · rw [flip]; exact R.distance ht hs
    · rw [flip]; exact R.distance mb ma
    · rw [flip]; exact R.distance mb ht
    · rw [flip]; exact R.distance ma hs
  rcases hh with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨by linarith,by linarith⟩
  exact .inl ⟨by linarith,by linarith⟩

private theorem small_arith {f g m : ℝ}
    (h : 36 < max |f| |g|) (_hm : 0 < m)
    (d : m + |g-f| ≤ 36 ∨ ∃ a, m ≤ a ∧ a ≤ |f| ∧ a ≤ |g| ∧ |g-f| ≤ 36+a) :
    (m ≤ f ∧ m ≤ g) ∨ (f ≤ -m ∧ g ≤ -m) := by
  have a := le_abs_self (g-f)
  have b := neg_le_abs (g-f)
  rcases d with d | ⟨w,hw,hf,hg,d⟩
  · rcases lt_max_iff.mp h with h|h <;> rcases lt_abs.mp h with h|h <;>
      first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  · rcases lt_max_iff.mp h with h|h <;> rcases lt_abs.mp h with h|h <;>
      rcases le_abs.mp hf with hf|hf <;> rcases le_abs.mp hg with hg|hg <;>
      first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

private theorem small_edges
    (span0 : Qval - 12 < max |R.F (Qval-2)-R.F 2| |R.G (Qval-2)-R.G 2|) : (
    (R.gutter + |(R.G (Qval-2)-R.G 2)-(R.F (Qval-2)-R.F 2)| ≤ 36) ∨
      ∃ a, R.gutter ≤ a ∧ a ≤ |R.F (Qval-2) - R.F 2| ∧ a ≤ |R.G (Qval-2) - R.G 2| ∧
      |(R.G (Qval-2)-R.G 2)-(R.F (Qval-2)-R.F 2)| ≤ 36+a) ∨
      (R.radius = 0 ∧ (Aligned (R.F (Qval-2)-R.F 2) (R.G 2-R.G (Qval-2)) ∨
        R.Overlap 2 (Qval-2) (R.F (Qval-2)-R.F 2) ∨ R.Overlap (2-Qval) (Qval-2-Qval) (R.G (Qval-2)-R.G 2))) := by
  let p := R.F 2 - R.G 2
  let q := R.G (Qval-2) - R.F (Qval-2)
  have hp : |p| ≤ k R.row/2+8 := R.paired (.full .left)
  have hq : |q| ≤ k R.row/2+8 := by
    unfold q
    rw [abs_sub_comm]
    exact R.paired (.full .right)
  have mp : ModW (W R.row) p (R.x 2 - R.x (2-Qval) + W R.row/2) := by
    unfold p
    convert (R.F_mod 2).sub (R.G_mod 2) using 1
    unfold shifted
    ring
  have mq : ModW (W R.row) q (R.x (Qval-2-Qval) - R.x (Qval-2) + W R.row/2) := by
    exact ((R.G_mod (Qval-2)).sub (R.F_mod (Qval-2))).trans
      ⟨-1,by rw [Int.cast_neg,Int.cast_one]; unfold shifted; ring⟩
  have gf := (R.G_mod 2).sub (R.G_mod (Qval-2))
  unfold shifted at gf
  rw [sub_sub_sub_cancel_right] at gf
  have ff := (R.F_mod (Qval-2)).sub (R.F_mod 2)
  have rs : rho (2 - (2-Qval)) = Qval := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  have rt : rho (Qval-2-Qval - (Qval-2)) = Qval := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  have rf : rho (Qval-2 - 2) = Qval-4 := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  have rg : rho (2-Qval - (Qval-2-Qval)) = Qval-4 := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  rw [show (R.G (Qval-2)-R.G 2)-(R.F (Qval-2)-R.F 2) = p+q by unfold p q; ring]
  have D := abs_add_le p q
  have hk := R.k_le
  have ht := R.tau_gt
  by_cases htau : 0 ≤ tau R.row
  · have rad : R.radius = 0 := by
      unfold radius W k
      rw [abs_of_nonneg htau]
      unfold tau; ring
    have G : R.gutter ≤ 1 := by linarith [R.gutter_small]
    by_cases h : |p+q| ≤ 35
    · left; left; linarith
    by_cases both : |p| ≤ k R.row/2+4 ∧ |q| ≤ k R.row/2+4
    · have deep : 27 < k R.row := by linarith
      have da : |p+q| ≤ 50 := by linarith
      have i := R.tight_anti Half.left.mesh Half.left.other (by norm_num)
        (by norm_num [Qval]) rs both.1 mp
      have j := R.tight_anti Half.right.other Half.right.mesh (by norm_num [Qval])
        (by norm_num [Qval]) rt both.2 mq
      have link : (R.F (Qval-2)-R.F 2) + (R.G 2-R.G (Qval-2)) = -(p+q) := by
        unfold p q; ring
      have bound : |(R.F (Qval-2)-R.F 2)+(R.G 2-R.G (Qval-2))| ≤ 50 := by
        rw [link,abs_neg]
        exact da
      by_cases v : |R.F (Qval-2)-R.F 2| < 14
      · right; refine ⟨rad,?_⟩
        rcases R.close_edge Half.left.mesh Half.right.mesh Half.right.other Half.left.other
          (by norm_num [Qval]) (by left; norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval]) rf htau deep i j ff gf v
          (by rw [abs_sub_comm];rcases lt_max_iff.mp span0 with l|l <;>linarith) bound with h|⟨_,bad⟩|⟨e,_⟩
        · exact .inl h
        · exact .inr (.inl bad)
        · linarith
      by_cases w : |R.G 2-R.G (Qval-2)| < 14
      · right; refine ⟨rad,?_⟩
        rw [add_comm] at bound
        have h := R.close_edge Half.right.other Half.left.other Half.left.mesh Half.right.mesh
          (by norm_num [Qval]) (by right; norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval]) rg htau deep j i gf ff w
          (by rw [abs_sub_comm] at w; rcases lt_max_iff.mp span0 with l|l <;> linarith) bound
        rcases h with (⟨a,b⟩|⟨a,b⟩)|⟨e,_⟩|⟨_,bad⟩
        · exact .inl (.inr ⟨b,a⟩)
        · exact .inl (.inl ⟨b,a⟩)
        · linarith
        rw [neg_sub] at bad
        exact .inr (.inr bad)
      left; right
      rw [abs_sub_comm] at w
      exact ⟨14,by linarith,le_of_not_gt v,le_of_not_gt w,by linarith⟩

    have shape : R.SharpPair 2 (Qval-2) ∧ R.SharpPair (Qval-2-Qval) (2-Qval) := by
      by_cases e : k R.row/2+4 < |p|
      · exact R.sharp_claim Half.left.mesh Half.left.other (by norm_num)
          (by norm_num [Qval]) rs hp mp (by linarith) e Half.right.mesh Half.right.other
      · exact (R.sharp_claim Half.right.other Half.right.mesh (by norm_num [Qval])
          (by norm_num [Qval]) rt hq mq (by linarith) (lt_of_not_ge (fun he => both ⟨le_of_not_gt e,he⟩)) Half.left.other Half.left.mesh).symm
    left; right
    refine ⟨22,by linarith,R.sharp_full Half.left.mesh Half.right.mesh (by norm_num [Qval])
      rf htau ff shape.1,?_,by linarith⟩
    rw [abs_sub_comm]
    exact R.sharp_full Half.right.other Half.left.other (by norm_num [Qval])
      rg htau gf shape.2
  · left
    have G : R.gutter ≤ 2*k R.row + 1 := by
      apply R.gutter_small.trans
      unfold radius W k
      rw [abs_of_neg (lt_of_not_ge htau)]
      unfold tau; linarith
    have e : k R.row = -tau R.row := abs_of_neg (lt_of_not_ge htau)
    by_cases hτ : tau R.row ≤ -9
    · have b := R.short_safe Half.left.mesh Half.left.other
        (by norm_num) (by norm_num [Qval]) rs hτ
      have d := R.short_safe Half.right.other Half.right.mesh
        (by norm_num [Qval]) (by norm_num [Qval]) rt hτ
      have bound := R.gutter_le
      right
      refine ⟨36,by linarith, R.short_full Half.left.mesh Half.right.mesh
        (by norm_num [Qval]) rf hτ ff d,?_,by linarith⟩
      rw [abs_sub_comm]
      exact R.short_full Half.right.other Half.left.other (by norm_num [Qval]) rg hτ gf b
    left
    have G' : R.gutter ≤ 2*k R.row + 3*(9-k R.row) := by
      have sl := R.extra_slack
      rw [slack,ite_eq_left (by linarith : k R.row < 9)] at sl
      apply (min_le_right _ _).trans
      unfold radius W
      unfold tau at e
      linarith [min_le_right (1:ℝ) (3*(9-k R.row))]
    by_cases h : tau R.row ≤ -3
    · have A := R.small_signed Half.left.mesh Half.left.other
        (by norm_num) (by norm_num [Qval]) rs hp mp
      have B := R.small_signed Half.right.other Half.right.mesh
        (by norm_num [Qval]) (by norm_num [Qval]) rt hq mq
      linarith [A.1 h,B.1 h]
    · linarith

def beginTag (a : Bool) : ℝ := if a then 2 else 2-Qval
def endTag (a : Bool) : ℝ := if a then Qval-2 else Qval-2-Qval

theorem outer_alternative (a : Bool) : R.gutter ≤ R.markSign * R.inc a 2 (Qval-2) ∨
    (R.markSign=1 ∧ R.Overlap (beginTag a) (endTag a) (R.inc a 2 (Qval-2))) := by
  have h : Qval-12 < max |R.F (Qval-2)-R.F 2| |R.G (Qval-2)-R.G 2| := by
    obtain ⟨b,hb⟩ := R.strong_span .left .right (by norm_num [Qval,Tval])
    cases b
    · apply lt_max_of_lt_right
      change _ < |R.G (Qval-2)-R.G 2|
      unfold inc lift at hb
      simp only [Bool.false_eq_true, ite_false] at hb
      linarith only [hb]
    · apply lt_max_of_lt_left
      change _ < |R.F (Qval-2)-R.F 2|
      unfold inc lift at hb
      simp only [ite_true] at hb
      linarith only [hb]
  have hm := R.gutter_pos
  have both (aligned : (R.gutter ≤ R.F (Qval-2)-R.F 2 ∧ R.gutter ≤ R.G (Qval-2)-R.G 2) ∨
        (R.F (Qval-2)-R.F 2 ≤ -R.gutter ∧ R.G (Qval-2)-R.G 2 ≤ -R.gutter)) :
      R.gutter ≤ R.markSign*R.inc a 2 (Qval-2) := by
    rcases aligned with p|p
    · rw [markSign,ite_eq_left (by linarith),one_mul]
      cases a <;>simp only [inc,lift,Bool.false_eq_true,ite_true,ite_false] <;>linarith
    rw [markSign,ite_eq_right (by linarith),neg_one_mul]
    cases a <;>simp only [inc,lift,Bool.false_eq_true,ite_true,ite_false] <;>linarith
  rcases R.small_edges h with d|⟨e,d⟩
  · exact .inl (both (small_arith (by linarith) hm d))
  have ok (d : Aligned (R.F (Qval-2)-R.F 2) (R.G 2-R.G (Qval-2))) :
      R.gutter ≤ R.markSign*R.inc a 2 (Qval-2) := by
    apply both
    rcases d with ⟨v,w⟩|⟨v,w⟩
    · have ww : 0 < R.G (Qval-2) - R.G 2 := by linarith
      have p := R.gutter_abs e (abs_pos.mpr v.ne') (abs_pos.mpr ww.ne')
      rw [abs_of_pos v,abs_of_pos ww] at p
      exact .inl p
    have ww : R.G (Qval-2)-R.G 2 < 0 := by linarith
    have p := R.gutter_abs e (abs_pos.mpr v.ne) (abs_pos.mpr ww.ne)
    rw [abs_of_neg v,abs_of_neg ww] at p
    right; constructor <;>linarith
  rcases d with d|d|d
  · exact .inl (ok d)
  · have low := d.1
    have neg := d.2.1
    have v : |R.F (Qval-2)-R.F 2| ≤ 6 := by rw [abs_le];constructor <;>linarith
    have u : 36 < |R.G (Qval-2)-R.G 2| := by rcases lt_max_iff.mp h with h|h <;>linarith
    rcases lt_abs.mp u with u|u
    · have sign : R.markSign=1 := ite_eq_left (by linarith)
      cases a
      · left;rw [sign,one_mul];exact R.gutter_le.trans u.le
      exact .inr ⟨sign,d⟩
    exact .inl (ok (.inr ⟨neg,by linarith⟩))
  have low := d.1
  have neg := d.2.1
  have v : |R.G (Qval-2)-R.G 2| ≤ 6 := by rw [abs_le];constructor <;>linarith
  have u : 36 < |R.F (Qval-2)-R.F 2| := by rcases lt_max_iff.mp h with h|h <;>linarith
  rcases lt_abs.mp u with u|u
  · have sign : R.markSign=1 := ite_eq_left (by linarith)
    cases a
    · exact .inr ⟨sign,d⟩
    left;rw [sign,one_mul];exact R.gutter_le.trans u.le
  exact .inl (ok (.inr ⟨by linarith,by linarith⟩))

theorem outer_margin (a : Bool) : -6 ≤ R.markSign*R.inc a 2 (Qval-2) := by
  rcases R.outer_alternative a with h|⟨e,h⟩
  · linarith [R.gutter_pos]
  rw [e,one_mul];exact h.1

def V (t : ℝ) := if 0 < t then R.F t else R.G (t + Qval) - R.markSign * W R.row / 2

/-- Value at the extended parameter `t + m * Hval`, with mesh representative `t`. -/
def VPeriod (t : ℝ) (m : ℤ) := R.V t + (m : ℝ) * R.markSign * W R.row

theorem V_pos (hs : Half s) : R.V s = R.F s := by rw [V, ite_eq_left hs.pos]

theorem V_neg (hs : Half s) :
    R.V (s - Qval) = R.G s - R.markSign * W R.row / 2 := by
  rw [V, ite_eq_right (by linarith [hs.1] : ¬ 0 < s - Qval), sub_add_cancel]

theorem V_mod (t : ℝ) : ModW (W R.row) (R.V t) (R.x t) := by
  unfold V
  split
  · exact R.F_mod _
  · obtain ⟨m, hm⟩ := R.G_mod (t + Qval)
    rw [shifted, add_sub_cancel_right] at hm
    rcases R.sign_cases with h | h
    · exact ⟨m - 1, by rw [h, Int.cast_sub, Int.cast_one, sub_mul, ← hm]; ring⟩
    · exact ⟨m, by rw [h, ← hm]; ring⟩

theorem VPeriod_mod (t : ℝ) (m : ℤ) :
    ModW (W R.row) (R.VPeriod t m) (R.x t) := by
  apply ModW.trans _ (R.V_mod t)
  rcases R.sign_cases with he | he
  · exact ⟨m, by rw [VPeriod, he]; ring⟩
  · exact ⟨-m, by rw [VPeriod, he, Int.cast_neg]; ring⟩

/-- This formula is independent of the presentation of an extended label. -/
theorem VPeriod_eq (hs : Mesh s) (ht : Mesh t) {m n : ℤ}
    (h : s + (m : ℝ) * Hval = t + (n : ℝ) * Hval) : R.VPeriod s m = R.VPeriod t n := by
  have he : ModW Hval s t := ⟨n - m, by rw [Int.cast_sub, sub_mul]; linarith⟩
  have e := he.eq_of_lt (by linarith [abs_sub s t, hs.1.2, ht.1.2])
  subst t
  have hm : (m : ℝ) = n := by linarith
  rw [VPeriod, VPeriod, hm]

theorem VPeriod_succ (t : ℝ) (m : ℤ) :
    R.VPeriod t (m + 1) = R.VPeriod t m + R.markSign * W R.row := by
  simp only [VPeriod, Int.cast_add, Int.cast_one]; ring
end RowMark

/-! ### Consecutive marks, including the two vertex marks -/

variable (C : TwoRefContext)

inductive Mark where
  | init
  | row (idx : ℕ) (hi : idx < C.n) (hm : C.IsMarked idx hi)
  | final

namespace Mark
variable {C : TwoRefContext}

def sign : C.Mark → ℝ
  | .init => 1
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).markSign
  | .final => -1

def before : C.Mark → ℕ
  | .init => 0
  | .row i _ _ => i
  | .final => C.n

def after : C.Mark → ℕ
  | .init => 0
  | .row i _ _ => i + 1
  | .final => C.n

def width : C.Mark → ℝ
  | .init | .final => Hval
  | .row i hi _ => W C.body[i]

def projection : C.Mark → ℝ → ℝ
  | .init => fun t => C.w + t
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).x
  | .final => C.height C.n

def liftAt : C.Mark → ℝ → ℝ
  | .init => fun t => C.w + t
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).V
  | .final => fun t => -t

theorem before_le (m : C.Mark) : m.before ≤ C.n := by
  cases m with
  | init => exact Nat.zero_le _
  | row _ hi _ => exact hi.le
  | final => exact le_rfl

theorem after_le (m : C.Mark) : m.after ≤ C.n := by
  cases m with
  | init => exact Nat.zero_le _
  | row _ hi _ => exact hi
  | final => exact le_rfl

theorem prefix_projection (m : C.Mark) {t : ℝ} (ht : Mesh t) :
    C.Prefix m.after t (m.projection t) := by
  cases m with
  | init => exact Run.nil (C.start_mem ht.1)
  | row i hi hm => exact (RowMark.mk (C := C) i hi hm).prefix_x ht
  | final => exact (C.track le_rfl ht).path
end Mark

def Unmarked (lo stop : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n, C.threshold < |C.body[j].size - Hval|

structure BlockContext where
  entMark : C.Mark
  exitMark : C.Mark
  ent_pos : entMark.sign = 1
  exit_neg : exitMark.sign = -1
  ordered : entMark.after ≤ exitMark.before
  unmarked : C.Unmarked entMark.after exitMark.before

namespace BlockContext
variable {C : TwoRefContext} (B : C.BlockContext)
abbrev entVertex := B.entMark.after
abbrev exitVertex := B.exitMark.before
def blockRows := (C.body.take B.exitVertex).drop B.entVertex
theorem ent_le : B.entVertex ≤ C.n := B.entMark.after_le
theorem exit_le : B.exitVertex ≤ C.n := B.exitMark.before_le
theorem rows_length : B.blockRows.length = B.exitVertex - B.entVertex := by
  simp only [blockRows, List.length_drop, List.length_take, min_eq_left B.exit_le]
theorem rows_unmarked (a : Row) (ha : a ∈ B.blockRows) : C.threshold < |a.size - Hval| := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hl := B.ordered
  change B.entVertex ≤ B.exitVertex at hl
  have he := B.exit_le
  have h := hj
  rw [B.rows_length] at h
  simp only [blockRows, List.getElem_drop, List.getElem_take]
  exact B.unmarked (B.entVertex + j) (Nat.le_add_right _ _)
    (show B.entVertex + j < B.exitVertex by omega) (by omega)

theorem split_body : C.body = C.body.take B.entVertex ++ B.blockRows ++
    C.body.drop B.exitVertex := by
  unfold blockRows
  have h := List.take_append_drop B.entVertex (C.body.take B.exitVertex)
  rw [List.take_take, min_eq_left (show B.entVertex ≤ B.exitVertex from B.ordered)] at h
  rw [h, List.take_append_drop]

theorem entrance : B.entMark = .init ∨ ∃ i hi hm, B.entMark = .row i hi hm := by
  have h := B.ent_pos
  cases e : B.entMark with
  | init => exact .inl rfl
  | row i hi hm => exact .inr ⟨_, _, _, rfl⟩
  | final => rw [e] at h; norm_num [Mark.sign] at h

theorem entrance_mod (t : ℝ) :
    ModW B.entMark.width (B.entMark.liftAt t) (B.entMark.projection t) := by
  rcases B.entrance with h | ⟨i, hi, hm, h⟩ <;> rw [h]
  · exact ModW.refl _
  · exact (RowMark.mk (C := C) i hi hm).V_mod t

theorem entrance_width : Hval ≤ B.entMark.width ∧ B.entMark.width ≤ Hval + Tval := by
  rcases B.entrance with h | ⟨i, hi, hm, h⟩ <;> rw [h]
  · exact ⟨le_rfl, by change Hval ≤ _; linarith⟩
  · let R : C.RowMark := ⟨i, hi, hm⟩
    exact ⟨le_add_of_nonneg_right R.k_nonneg, add_le_add le_rfl R.k_le⟩

theorem entrance_distance {s t : ℝ} (hs : Mesh s) (ht : Mesh t) :
    |B.entMark.projection s - B.entMark.projection t| ≤ B.entMark.width := by
  rcases B.entrance with h | ⟨i, hi, hm, h⟩ <;> rw [h]
  · simp only [Mark.projection, Mark.width, add_sub_add_left_eq_sub]
    exact hs.1.dist ht.1
  · exact (RowMark.mk (C := C) i hi hm).distance hs ht

theorem exit : B.exitMark = .final ∨ ∃ i hi hm, B.exitMark = .row i hi hm := by
  have h := B.exit_neg
  cases e : B.exitMark with
  | final => exact .inl rfl
  | row i hi hm => exact .inr ⟨_, _, _, rfl⟩
  | init => rw [e] at h; norm_num [Mark.sign] at h
end BlockContext

theorem exists_block : Nonempty C.BlockContext := by
  suffices scan : ∀ j, j ≤ C.n → ∀ m : C.Mark, m.sign = 1 → m.after ≤ j →
      C.Unmarked m.after j → Nonempty C.BlockContext from
    scan 0 (Nat.zero_le _) .init rfl le_rfl (by intro j _ hj; omega)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro m hm hl h
    exact ⟨m,.final, hm, rfl, hl, h⟩
  | of_succ j hj ih =>
    intro m hm hl h
    by_cases he : C.IsMarked j hj
    · rcases (RowMark.mk (C := C) j hj he).sign_cases with e | e
      · exact ih (.row j hj he) e le_rfl (by intro i h₁ h₂; change j + 1 ≤ i at h₁; omega)
      · exact ⟨m,.row j hj he, hm, e, hl, h⟩
    apply ih m hm (by omega)
    intro i ha hb hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hb'
    · exact lt_of_not_ge he
    · exact h _ ha hb' hi

/-! ### Counting on any unmarked interval -/
end TwoRefContext

def countBit (a : Row) (b : Bool) : ℝ := if Hval < a.size ∧ b then 1 else 0
abbrev above (p z : ℝ) := Cuts.ind p z

section Crossing
variable {a : Row} {p z : ℝ} {b c : Bool}

private theorem small_cross {L : ℝ} (hL : L ≤ Qval) (hd : a.size ≤ 2 * L)
    (h : L < |p - z|) (h' : L < |p + a.step b - (z + a.step c)|) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  have hs : ¬ Hval < a.size := by linarith
  have he : p + a.step b > z + a.step c ↔ p > z := by
    have ha (x : Bool) : -a.u ≤ a.step x ∧ a.step x ≤ a.v := by
      cases x <;> simp only [Row.step_down, Row.step_up] <;>
        constructor <;> linarith [a.hu, a.hv]
    have hb := ha b
    have hc := ha c
    unfold Row.size at hd
    constructor <;> intro he <;> rcases lt_abs.mp h with h | h <;>
      rcases lt_abs.mp h' with h' | h' <;> linarith
  simp only [above, Cuts.ind, he, sub_self, countBit, hs, false_and, ite_false]

private theorem big_cross {L : ℝ} (hL : 0 ≤ L) (hd : Hval < a.size)
    (h : L < |p - z|) (h' : L < |p + a.step b - (z + a.step c)|)
    (hu : b = true → c = false → p - z ≤ L ∧ -L ≤ p + a.v - (z - a.u))
    (hdn : b = false → c = true → -L ≤ p - z ∧ p - a.u - (z + a.v) ≤ L) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  by_cases e : b = c
  · subst c; simp [above, Cuts.ind]
  cases b <;> cases c <;> try contradiction
  · have hb := hdn rfl rfl
    simp only [Row.step_down, Row.step_up] at h' ⊢
    have hl : z < p := by rcases lt_abs.mp h with h | h <;> linarith
    have hr : p + -a.u < z + a.v := by rcases lt_abs.mp h' with h | h <;> linarith
    simp [above, Cuts.ind, countBit, hd, hl, hr.not_gt]
  · have hb := hu rfl rfl
    simp only [Row.step_down, Row.step_up] at h' ⊢
    have hl : p < z := by rcases lt_abs.mp h with h | h <;> linarith
    have hr : z + -a.u < p + a.v := by rcases lt_abs.mp h' with h | h <;> linarith
    simp [above, Cuts.ind, countBit, hd, hl.not_gt, hr]

theorem forward_cross {C : TwoRefContext} (hd : C.threshold < |a.size - Hval|)
    (h : hStar < |p - z|) (h' : hStar < |p + a.step b - (z + a.step c)|)
    (hu : |p - z| < Nval - hStar) (hm : ∃ f, TwoRefContext.NonIncreasing f ∧ b=f p ∧ c=f z) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  have h₀ := C.threshold_ge
  rcases lt_abs.mp hd with hd | hd
  · obtain ⟨f, hf, rfl, rfl⟩ := hm
    apply big_cross (by norm_num [hStar]) (by linarith) h h'
    all_goals
      intro hb hc
      rw [abs_lt] at hu
      unfold Row.size at hd
    · have e : p ≤ z := by
        by_contra! hn
        exact Bool.noConfusion (hc.symm.trans (hf hn.le hb))
      constructor <;> linarith
    · have e : z ≤ p := by
        by_contra! hn
        exact Bool.noConfusion (hb.symm.trans (hf hn.le hc))
      constructor <;> linarith
  · exact small_cross (by norm_num [hStar,Qval]) (by linarith) h h'

theorem greedy_cross {C : TwoRefContext} (hd : C.threshold < |a.size - Hval|)
    (hp : InStrip p) (hz : InStrip (z + a.step c))
    (hf : Cuts.Allows a.mid p b) (hg : Cuts.Allows (-a.mid) (z + a.step c) (!c))
    (h : C.testGap < |p - z|) (h' : C.testGap < |p + a.step b - (z + a.step c)|) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  have h₀ := C.threshold_ge
  have h₃ := C.gap_ge
  have h₄ : C.threshold + 2*C.testGap = Hval := by unfold TwoRefContext.threshold TwoRefContext.testGap; norm_num [Qval,Hval]
  rcases lt_abs.mp hd with hd | hd
  · apply big_cross (by linarith) (by linarith) h h' <;> intro hb hc <;> subst b c <;>
      have h₁ := hp.bounds <;> have h₂ := hz.bounds <;>
      simp only [Cuts.Allows, Row.mid, Bool.not_true, Bool.not_false, Row.step_down,
        Row.step_up, Bool.false_eq_true, ite_true, ite_false, Row.size] at hf hg h₂ hd <;>
      constructor <;> linarith
  · exact small_cross (by linarith [C.gap_le]) (by linarith) h h'

end Crossing

namespace TwoRefContext
variable (C : TwoRefContext) {lo stop : ℕ} {X Y : ℕ → ℝ} {f g : ℕ → Bool}

def countTo (f : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | j + 1 => countTo f j + if hj : j < C.n then countBit C.body[j] (f j) else 0

def K (f : ℕ → Bool) (lo stop : ℕ) := C.countTo f stop - C.countTo f lo

theorem count_slice (ho : lo ≤ stop) (hs : stop ≤ C.n)
    (h : ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n,
      above (X (j + 1)) (Y (j + 1)) - above (X j) (Y j) =
        countBit C.body[j] (f j) - countBit C.body[j] (g j)) :
    above (X stop) (Y stop) - above (X lo) (Y lo) = C.K f lo stop - C.K g lo stop := by
  unfold K
  induction stop, ho using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hj' : j < C.n := hs
    simp only [countTo, dite_eq_left hj']
    linarith [ih (by omega) (fun i hl hu => h i hl (by omega)), h j hj (by omega) hs]

def Moves (lo stop : ℕ) (X : ℕ → ℝ) (f : ℕ → Bool) : Prop :=
  ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n, X (j + 1) = X j + C.body[j].step (f j)

/-- (12) for a common forward rule on the half-open slice [lo, stop). -/
theorem count_forward (ho : lo ≤ stop) (hs : stop ≤ C.n) (hd : C.Unmarked lo stop)
    (hx : C.Moves lo stop X f) (hy : C.Moves lo stop Y g)
    (hm : ∀ j, lo ≤ j → j < stop → ∃ r, NonIncreasing r ∧ f j = r (X j) ∧ g j = r (Y j))
    (gap : ∀ j, lo ≤ j → j ≤ stop → hStar < |X j - Y j| ∧ |X j - Y j| < Nval - hStar) :
    above (X stop) (Y stop) - above (X lo) (Y lo) = C.K f lo stop - C.K g lo stop := by
  apply C.count_slice ho hs
  intro j l u hj
  have h := gap j l u.le
  have h' := (gap (j + 1) (by omega) u).1
  rw [hx _ l u hj, hy _ l u hj] at h' ⊢
  exact forward_cross (hd _ l u hj) h.1 h' h.2 (hm _ l u)

/-- (12) for greedy paths from opposite ends. Both ties are allowed. -/
theorem count_greedy (ho : lo ≤ stop) (hs : stop ≤ C.n) (hd : C.Unmarked lo stop)
    (hx : C.Moves lo stop X f) (hy : C.Moves lo stop Y g)
    (hf : ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n,
      InStrip (X j) ∧ Cuts.Allows C.body[j].mid (X j) (f j))
    (hg : ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n,
      InStrip (Y (j + 1)) ∧ Cuts.Allows (-C.body[j].mid) (Y (j + 1)) (!(g j)))
    (gap : ∀ j, lo ≤ j → j ≤ stop → C.testGap < |X j - Y j|) :
    above (X stop) (Y stop) - above (X lo) (Y lo) = C.K f lo stop - C.K g lo stop := by
  apply C.count_slice ho hs
  intro j l u hj
  have h := gap (j + 1) (by omega) u
  have a := hf _ l u hj
  have b := hg _ l u hj
  rw [hy _ l u hj] at b h ⊢
  rw [hx _ l u hj] at h ⊢
  exact greedy_cross (hd _ l u hj) a.1 b.1 a.2 b.2 (gap j l u.le) h

end TwoRefContext
end C95
