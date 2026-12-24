module

public import TautString.Tie

/-! # The Gaussian model for the slope at a point

W(t) - (t+u)² for |t| ≤ K on a grid of width 1/l, with W two-sided Brownian motion. `cross K l u` is
the probability that the maximum over t > 0 exceeds the maximum over t ≤ 0. `gap`: for each window,
the two maxima differ by more than some η with high probability, for all fine grids at once. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess PhiFinite

variable {K l m r : ℕ} {u η t : ℝ} {g : ℕ → ℝ} {Y : ℕ → ℝ}

/-- The process on the grid: the index j stands for the time (j-m)/l. -/
def hill (m l : ℕ) (u : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (√(l:ℝ))⁻¹ * psum g j - (((j:ℝ) - m)/l + u)^2

/-- The maximum over (m, 2m] exceeds the maximum over [0, m] by more than t. -/
def Beat (t : ℝ) (Y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ j ∈ Finset.Ioc m (2*m), ∀ i ∈ Finset.range (m+1), Y i + t < Y j

/-- The maximum over (m, 2m] exceeds the maximum over [0, m] by at least t. -/
def BeatEq (t : ℝ) (Y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ j ∈ Finset.Ioc m (2*m), ∀ i ∈ Finset.range (m+1), Y i + t ≤ Y j

/-- The probability that the right side wins. -/
def cross (K l : ℕ) (u : ℝ) : ℝ := gaussLaw.real {g | Beat 0 (hill (K*l) l u g) (K*l)}

theorem Beat.eq (h : Beat t Y m) : BeatEq t Y m := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, fun i hi => (h i hi).le⟩

theorem Beat.anti {s : ℝ} (h : Beat t Y m) (hs : s ≤ t) : Beat s Y m := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, fun i hi => by linarith [h i hi]⟩

theorem BeatEq.beat {s : ℝ} (h : BeatEq t Y m) (hs : s < t) : Beat s Y m := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, fun i hi => by linarith [h i hi]⟩

theorem hill_measurable (m l : ℕ) (u : ℝ) (j : ℕ) : Measurable fun g => hill m l u g j :=
  ((psum_measurable j).const_mul _).sub_const _

theorem beat_measurable {Z : (ℕ → ℝ) → ℕ → ℝ} (hZ : ∀ j, Measurable fun g => Z g j) (t : ℝ)
    (m : ℕ) : MeasurableSet {g | Beat t (Z g) m} := by
  have e : {g | Beat t (Z g) m} = ⋃ j ∈ Finset.Ioc m (2*m), ⋂ i ∈ Finset.range (m+1),
      {g | Z g i + t < Z g j} := by ext g; simp [Beat]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_lt ((hZ i).add_const t) (hZ j)

theorem beatEq_measurable {Z : (ℕ → ℝ) → ℕ → ℝ} (hZ : ∀ j, Measurable fun g => Z g j) (t : ℝ)
    (m : ℕ) : MeasurableSet {g | BeatEq t (Z g) m} := by
  have e : {g | BeatEq t (Z g) m} = ⋃ j ∈ Finset.Ioc m (2*m), ⋂ i ∈ Finset.range (m+1),
      {g | Z g i + t ≤ Z g j} := by ext g; simp [BeatEq]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_le ((hZ i).add_const t) (hZ j)

/-- If no late value exceeds an early one by η, the late part of the walk stays low. -/
theorem low_of_late {J d : ℕ} {A : ℝ} (hl : 0 < l) (hrJ : r + J ≤ m)
    (hm : m ≤ K*l) (hd : d ≤ r)
    (h1 : ∀ d ≤ r, |psum g (m+d) - psum g m| ≤ A)
    (h2 : ∀ j ∈ Finset.Ioc (m+r) (2*m), hill m l u g j ≤ hill m l u g (m+d) + η) :
    ∀ j ∈ Finset.Icc 1 J, psum g (m+r+j) - psum g (m+r) ≤
      (2*A + (2*K+2*|u|)*(r/√l) + η*√l) + (2*K+2*|u|)/√l*j := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hs2 : √(l:ℝ)*√l = l := Real.mul_self_sqrt hl'.le
  have h3 := h2 (m+r+j) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have h4 := (abs_le.mp (h1 d hd)).2
  have h5 := (abs_le.mp (h1 r le_rfl)).1
  simp only [hill] at h3
  push_cast at h3
  have e1 : ((m:ℝ)+r+j-m)/l = (r+j)/l := by ring
  have e2 : ((m:ℝ)+d-m)/l = d/l := by ring
  rw [e1, e2] at h3
  have hd' : (d:ℝ) ≤ r := by exact_mod_cast hd
  have hK : ((r:ℝ)+j)/l ≤ K := by
    rw [div_le_iff₀ hl']; exact_mod_cast (by omega : r + j ≤ K*l)
  have hK' : (d:ℝ)/l ≤ ((r:ℝ)+j)/l := by gcongr; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hd0 : 0 ≤ (d:ℝ)/l := by positivity
  have h6 : (((r:ℝ)+j)/l + u)^2 - ((d:ℝ)/l + u)^2 ≤ (2*K+2*|u|)*(((r:ℝ)+j)/l) := by
    have e : (((r:ℝ)+j)/l + u)^2 - ((d:ℝ)/l + u)^2 =
      (((r:ℝ)+j)/l - d/l)*(((r:ℝ)+j)/l + d/l + 2*u) := by ring
    rw [e]
    have h7 : ((r:ℝ)+j)/l + d/l + 2*u ≤ 2*K+2*|u| := by linarith [le_abs_self u]
    have h8 : 0 ≤ 2*(K:ℝ)+2*|u| := by positivity
    calc _ ≤ (((r:ℝ)+j)/l - d/l)*(2*K+2*|u|) :=
          mul_le_mul_of_nonneg_left h7 (by linarith)
      _ ≤ (((r:ℝ)+j)/l)*(2*K+2*|u|) := mul_le_mul_of_nonneg_right (by linarith) h8
      _ = _ := mul_comm _ _
  have h9 : (√(l:ℝ))⁻¹ * (psum g (m+r+j) - psum g (m+d)) ≤ η + (2*K+2*|u|)*(((r:ℝ)+j)/l) := by
    linarith
  rw [inv_mul_le_iff₀ hs] at h9
  have e3 : √(l:ℝ)*(η + (2*K+2*|u|)*(((r:ℝ)+j)/l)) =
      (2*K+2*|u|)*(r/√l) + η*√l + (2*K+2*|u|)/√l*j := by
    have : ((r:ℝ)+j)/l = (r+j)/(√l*√l) := by rw [hs2]
    rw [this]; field_simp; ring
  rw [e3] at h9
  linarith

/-- The three bad events: a large early increment, a late part that stays low, and a tie of the
late maximum with the maximum on the left. -/
theorem gap_split (hK : 0 < K) (hl : 0 < l) (hη : 0 ≤ η) {J : ℕ} {A : ℝ} (hr : 0 < r)
    (hJ : 0 < J) (hrJ : r + J ≤ K*l) :
    let m := K*l
    let E := {g : ℕ → ℝ | ∃ d ≤ r, A < |psum g (m+d) - psum g m|} ∪
      {g | ∀ j ∈ Finset.Icc 1 J, psum g (m+r+j) - psum g (m+r) ≤
        (2*A + (2*K+2*|u|)*(r/√l) + η*√l) + (2*K+2*|u|)/√l*j}
    gaussLaw.real {g | BeatEq (-η) (hill m l u g) m ∧ ¬ Beat η (hill m l u g) m} ≤
        gaussLaw.real E + (2*(η*√l)+2)/√r ∧
      gaussLaw.real {g | ∀ j ∈ Finset.Ioc m (2*m), hill m l u g j ≤ hill m l u g m + η} ≤
        gaussLaw.real E := by
  intro m E
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hm : 0 < m := Nat.mul_pos hK hl
  have low (g : ℕ → ℝ) (hg : g ∉ E) (d : ℕ) (hd : d ≤ r) :
      ∃ j ∈ Finset.Ioc (m+r) (2*m), hill m l u g (m+d) + η < hill m l u g j := by
    by_contra! h
    refine hg ?_
    by_cases h1 : ∃ d ≤ r, A < |psum g (m+d) - psum g m|
    · exact .inl h1
    · push Not at h1
      exact .inr (low_of_late hl hrJ le_rfl hd h1 h)
  constructor
  · have hI : (Finset.range (m+1)).Nonempty := ⟨0, by simp⟩
    have hJ' : (Finset.Ioc (m+r) (2*m)).Nonempty := ⟨2*m, by simp; omega⟩
    let D (j : ℕ) : ℝ := -(√l*(((j:ℝ) - m)/l + u)^2)
    have hD (g : ℕ → ℝ) (j : ℕ) : psum g j + D j = √l * hill m l u g j := by
      simp only [D, hill]; field_simp; ring
    have ht := tie_prob (a := m) (b := m+r) (by omega) D hI hJ'
      (fun i hi => by simpa [Nat.lt_succ_iff] using hi)
      (fun j hj => (Finset.mem_Ioc.mp hj).1.le) (t := η*√l) (by positivity)
    have hsub : {g | BeatEq (-η) (hill m l u g) m ∧ ¬ Beat η (hill m l u g) m} ⊆
        E ∪ {g | |(Finset.Ioc (m+r) (2*m)).sup' hJ' (fun j => psum g j + D j) -
          (Finset.range (m+1)).sup' hI (fun i => psum g i + D i)| ≤ η*√l} := by
      rintro g ⟨⟨j, hj, h1⟩, h2⟩
      by_cases hg : g ∈ E
      · exact .inl hg
      refine .inr ?_
      simp only [hD, mem_ofPred_eq]
      obtain ⟨p, hp, ep⟩ := Finset.exists_mem_eq_sup' hJ' fun j => √l * hill m l u g j
      obtain ⟨q, hq, eq⟩ := Finset.exists_mem_eq_sup' hI fun j => √l * hill m l u g j
      have hp' (j : ℕ) (hj : j ∈ Finset.Ioc (m+r) (2*m)) : hill m l u g j ≤ hill m l u g p := by
        have := Finset.le_sup' (fun j => √l * hill m l u g j) hj
        rw [ep] at this
        exact le_of_mul_le_mul_left this hs
      have hq' (j : ℕ) (hj : j ∈ Finset.range (m+1)) : hill m l u g j ≤ hill m l u g q := by
        have := Finset.le_sup' (fun j => √l * hill m l u g j) hj
        rw [eq] at this
        exact le_of_mul_le_mul_left this hs
      rw [ep, eq, ← mul_sub, abs_mul, abs_of_pos hs, mul_comm η]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hs.le
      · have h3 := h1 q hq
        have h4 : hill m l u g j ≤ hill m l u g p := by
          rw [Finset.mem_Ioc] at hj
          rcases le_or_gt j (m+r) with h5 | h5
          · obtain ⟨j', hj', h6⟩ := low g hg (j-m) (by omega)
            rw [Nat.add_sub_cancel' hj.1.le] at h6
            linarith [hp' j' hj']
          · exact hp' j (Finset.mem_Ioc.mpr ⟨h5, hj.2⟩)
        linarith
      · simp only [Beat, not_exists, not_and, not_forall, not_lt] at h2
        rw [Finset.mem_Ioc] at hp
        obtain ⟨i, hi, h3⟩ := h2 p (Finset.mem_Ioc.mpr ⟨by omega, hp.2⟩)
        linarith [hq' i hi]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    gcongr
    refine ht.trans_eq ?_
    push_cast; rw [add_sub_cancel_left]
  · refine measureReal_mono fun g hg => ?_
    by_contra h
    obtain ⟨j, hj, h1⟩ := low g h 0 (Nat.zero_le r)
    rw [Finset.mem_Ioc] at hj
    exact absurd (hg j (Finset.mem_Ioc.mpr ⟨by omega, hj.2⟩)) (not_le.mpr h1)

end OracleCount.TautString
