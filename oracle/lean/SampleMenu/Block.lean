module

public import SampleMenu.Lattice
public import SampleMenu.Move

/-! # A good block for one sample

In a good block the window of knots of any placement near r is close to one of K+1 lattices. So its
best cost is close to a number V that depends on neither the sample nor the placement. The error is
one random variable `phaseErr`, summed over the phases. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g s : ℝ → ℝ} {n G K m : ℕ} {X : Fin n → ℝ} {p : ℕ → ℝ}
  {c u h ρ θ d ε e α β V a : ℝ} {W : ℕ → ℕ → ℝ}

/-- The lattice with phase j. -/
def phase (u d : ℝ) (K j : ℕ) : ℕ → ℝ := pt (u + j/K*d) d

/-- W j i bounds the squared count errors near the point i of the phase j. -/
def PhaseBd (f : ℝ → ℝ) (X : Fin n → ℝ) (u d : ℝ) (K m : ℕ) (W : ℕ → ℕ → ℝ) : Prop :=
  ∀ j ≤ K, ∀ i ≤ m, ∀ y ∈ Icc (0:ℝ) 1, |y - phase u d K j i| ≤ 2/K*d →
    (n * (cdfErr f X y - cdfErr f X (phase u d K j i)))^2 ≤ W j i

/-- The error from moving all points of the phase j. -/
def moveErr (n m : ℕ) (d ε : ℝ) (W : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  32/(ε*(n*d)) * ∑ i ∈ Finset.range (m+1), W j i

/-- The error of a good block. The number a > 0 is free. -/
def phaseErr (f : ℝ → ℝ) (X : Fin n → ℝ) (u d : ℝ) (K m : ℕ) (ε V a b : ℝ) (W : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K+1), (2 * |opt (meshCost f X (phase u d K j)) m - V| +
    4 * winErr f X (phase u d K j) m) +
    3 * (a/2 + ∑ j ∈ Finset.range (K+1), moveErr n m d ε W j ^ 2 / (2*a)) + b

theorem phase_win (hu : 0 ≤ u) (hu1 : u + h ≤ 1) (hd : 0 < d) (hK : 0 < K) (hh : (m+2)*d ≤ h)
    {j : ℕ} (hj : j ≤ K) : Win (phase u d K j) m ∧ u ≤ phase u d K j 0 ∧
      phase u d K j m ≤ u + (m+1)*d := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 : (j:ℝ)/K ≤ 1 := (div_le_one hK').2 (by exact_mod_cast hj)
  have h2 : 0 ≤ (j:ℝ)/K*d := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 hd.le
  have h4 : u ≤ phase u d K j 0 := by simp only [phase, pt]; push_cast; linarith
  have h5 : phase u d K j m ≤ u + (m+1)*d := by simp only [phase, pt]; linarith
  exact ⟨⟨fun i j hij _ => pt_strict _ hd hij, hu.trans h4, by linarith⟩, h4, h5⟩

section
variable (hs : Placement s c) (hc : 0 < c) (hG : 0 < G) (hp : Mesh p G)
  (hpm : ∀ i ≤ G, prim s (p i) = i / G) (hu : 0 ≤ u) (hu1 : u + h ≤ 1) (hρ : 0 < ρ)
  (hθ : 0 ≤ θ) (hN : Nearly s u h ρ (θ/G)) (hd : d = 1/(G*ρ)) (hK : 0 < K) (hθK : θ ≤ 1/(2*K))
  (hh : (m+2)*d ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hKε : 16/K ≤ ε)
  (hlin : ∀ y ∈ Icc u (u+h), |f y - (α + β*y)| ≤ e) (hW : PhaseBd f X u d K m W)
include hs hc hG hp hpm hu hu1 hρ hθ hN hd hK hθK hh hε hε1 hKε hlin hW

/-- The window of knots is close to a phase. -/
theorem block_close : ∃ j ≤ K, firstAt p G u + m ≤ G ∧
    Close f X (shiftMesh p (firstAt p G u)) (phase u d K j) m d (2/K) ε e α β h (W j) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hd0 : 0 < d := by rw [hd]; positivity
  have hτ : 8*(2/(K:ℝ)) ≤ ε := le_of_eq_of_le (by ring) hKε
  have hτ0 : 0 < 2/(K:ℝ) := by positivity
  have hτd : 2/(K:ℝ)*d ≤ 1/24*d := mul_le_mul_of_nonneg_right (by linarith) hd0.le
  have hu2 : u ≤ 1 := by
    have : 0 ≤ (m+2)*d := by positivity
    linarith
  obtain ⟨j, hj, h1⟩ := near_phase hs hc hG hp hpm hu hu1 hρ hθ hN hd hK hθK hh
  obtain ⟨w1, w2, w3⟩ := phase_win hu hu1 hd0 hK hh hj
  have h2 := (firstAt_spec hp hu2).2.1
  have h3 := abs_le.1 (h1 m le_rfl).2
  have hm := (h1 m le_rfl).1
  have h4 : p (firstAt p G u + m) ≤ u + h := by
    have : phase u d K j m = pt (u + j/K*d) d m := rfl
    linarith
  have hwa := hp.win hm
  have hb (i i' : ℕ) (h : i < i') : d ≤ phase u d K j i' - phase u d K j i := by
    have : (i:ℝ) + 1 ≤ i' := by exact_mod_cast h
    simp only [phase, pt]
    nlinarith
  refine ⟨j, hj, hm, hwa, w1, hd0, hε, hε1, hτ, fun i hi => (h1 i hi).2, fun i i' hi hi' => ?_,
    fun i i' hi _ => by linarith [hb i i' hi], ?_, by linarith, fun y hy => hlin y ?_,
    fun y hy => hlin y ⟨w2.trans hy.1, by linarith [hy.2]⟩, fun i hi => ?_⟩
  · have a1 := abs_le.1 (h1 i (hi.le.trans hi')).2
    have a2 := abs_le.1 (h1 i' hi').2
    have a3 := hb i i' hi
    simp only [phase] at a3
    simp only [shiftMesh]
    linarith [a1.2, a2.1]
  · simp only [shiftMesh, add_zero]; linarith
  · simp only [shiftMesh, add_zero] at hy
    exact ⟨h2.trans hy.1, hy.2.trans h4⟩
  · exact hW j hj i hi _ (hwa.mem hi) (h1 i hi).2

/-- **A good block.** Both bounds for the best cost of the window of knots. -/
theorem block_bounds (hf : Continuous f) (hn : 0 < n) (he : 0 ≤ e) (hm0 : 0 < m)
    (ha : 0 < a) (hW0 : ∀ j i, 0 ≤ W j i) :
    firstAt p G u + m ≤ G ∧ u ≤ p (firstAt p G u) ∧
    p (firstAt p G u + m) ≤ u + (m+2)*d ∧ u + (m-1)*d ≤ p (firstAt p G u + m) ∧
    opt (meshCost f X (shiftMesh p (firstAt p G u))) m ≤ (1+3*ε) * V +
      phaseErr f X u d K m ε V a (3*(m+1)*(n*linErr β e h)) W ∧
    V + (1+3*ε) * winErr f X (shiftMesh p (firstAt p G u)) m ≤
      (1+3*ε) * opt (meshCost f X (shiftMesh p (firstAt p G u))) m +
      phaseErr f X u d K m ε V a (3*(m+1)*(n*linErr β e h)) W := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd0 : 0 < d := by rw [hd]; positivity
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  obtain ⟨j, hj, hm, hC⟩ := block_close hs hc hG hp hpm hu hu1 hρ hθ hN hd hK hθK hh hε hε1 hKε
    hlin hW
  have hu2 : u ≤ 1 := by linarith
  obtain ⟨w1, w2, w3⟩ := phase_win hu hu1 hd0 hK hh hj
  have hτ : 2/(K:ℝ)*d ≤ d := by
    have h1 : 2/(K:ℝ) = 16/K/8 := by ring
    have : 2/(K:ℝ) ≤ 1 := by rw [h1]; linarith
    exact (mul_le_mul_of_nonneg_right this hd0.le).trans_eq (one_mul _)
  have h3 := abs_le.1 (hC.near m le_rfl)
  have h4 : u + m*d ≤ phase u d K j m := by
    have : 0 ≤ (j:ℝ)/K*d := by positivity
    simp only [phase, pt]; linarith
  simp only [shiftMesh] at h3
  refine ⟨hm, (firstAt_spec hp hu2).2.1, by linarith [h3.2], by linarith [h3.1], ?_⟩
  -- the terms of the phase j are part of the error
  have hwin (i) (hi : i ∈ Finset.range (K+1)) : 0 ≤ winErr f X (phase u d K i) m := by
    have h5 := winErr_parts f X (phase_win hu hu1 hd0 hK hh (Finset.mem_range_succ_iff.1 hi)).1
    exact add_nonneg h5.1 h5.2
  have hjr := Finset.mem_range_succ_iff.2 hj
  have p1 := Finset.single_le_sum (f := fun j => 2 * |opt (meshCost f X (phase u d K j)) m - V| +
    4 * winErr f X (phase u d K j) m) (fun i hi => by have := hwin i hi; positivity) hjr
  have p2 := Finset.single_le_sum (f := fun j => moveErr n m d ε W j ^ 2 / (2*a))
    (fun i _ => by positivity) hjr
  have p3 : moveErr n m d ε W j ≤ a/2 + moveErr n m d ε W j ^ 2 / (2*a) := by
    have : a/2 + moveErr n m d ε W j ^ 2 / (2*a) - moveErr n m d ε W j =
        (moveErr n m d ε W j - a)^2 / (2*a) := by field_simp; ring
    have h5 : 0 ≤ (moveErr n m d ε W j - a)^2 / (2*a) := by positivity
    linarith
  have hE0 : 0 ≤ moveErr n m d ε W j := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hW0 j i)
  have hb : 0 ≤ 3*(m+1)*(n*linErr β e h) := by unfold linErr; positivity
  have hE : 2 * |opt (meshCost f X (phase u d K j)) m - V| + 4 * winErr f X (phase u d K j) m +
      3 * moveErr n m d ε W j + 3*(m+1)*(n*linErr β e h) ≤
      phaseErr f X u d K m ε V a (3*(m+1)*(n*linErr β e h)) W := by
    unfold phaseErr
    linarith
  have q1 := hC.opt_le hf hn he
  have q2 := hC.symm.opt_le hf hn he
  have q3 := hC.winErr_le hn hm0
  change _ ≤ _ + (moveErr n m d ε W j + _) at q1 q2
  change _ ≤ _ + moveErr n m d ε W j at q3
  have q4 := hwin j hjr
  have q5 := abs_nonneg (opt (meshCost f X (phase u d K j)) m - V)
  have q6 := abs_le.1 (le_refl |opt (meshCost f X (phase u d K j)) m - V|)
  set Λ := opt (meshCost f X (phase u d K j)) m
  set O := opt (meshCost f X (shiftMesh p (firstAt p G u))) m
  set E := moveErr n m d ε W j
  set w := winErr f X (phase u d K j) m
  set wa := winErr f X (shiftMesh p (firstAt p G u)) m
  constructor
  · have : (1+3*ε) * (Λ - V) ≤ 2 * |Λ - V| :=
      (mul_le_mul_of_nonneg_left q6.2 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) q5)
    linarith
  · have h5 : (1+3*ε) * wa ≤ 2 * (2*w + E) := by
      refine (mul_le_mul_of_nonneg_left q3 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    linarith [q6.1]

end

/-- **The lower bound for one partition.** Windows of knots inside different blocks. -/
theorem windows_lower {N : ℕ} (hf : Continuous f) (hp : Mesh p G) {B : Bins}
    (hB : PartitionOn (· ∈ meshSet p G) B) (hN : 0 < N) {A : Finset ℕ} (hA : A ⊆ Finset.range N)
    {k M : ℕ → ℕ} (hM : ∀ J ∈ A, 0 < M J ∧ k J + M J ≤ G ∧ (J:ℝ)/N ≤ p (k J) ∧
      p (k J + M J) ≤ ((J:ℝ)+1)/N) :
    ∑ J ∈ A, opt (meshCost f X (shiftMesh p (k J))) (M J) ≤ n * histLoss f X B +
      ∑ J ∈ A, winErr f X (shiftMesh p (k J)) (M J) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hle (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hJ)
  have hs (J : ℕ) (hJ : J ≤ N) :
      ∑ i ∈ Finset.range J, sqErr f X B ((i:ℝ)/N) (((i:ℝ)+1)/N) = sqErr f X B 0 ((J:ℝ)/N) := by
    induction J with
    | zero => simp [sqErr]
    | succ J ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      push_cast
      exact sqErr_add hf hB.free le_rfl (by positivity) (by gcongr; linarith) (hle J hJ)
  have h1 : ∀ J ∈ A, opt (meshCost f X (shiftMesh p (k J))) (M J) ≤
      n * sqErr f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) + winErr f X (shiftMesh p (k J)) (M J) :=
    fun J hJ => by
      obtain ⟨h2, h3, h4, h5⟩ := hM J hJ
      refine (win_lower (X := X) hf hB.free (hp.win h3) (hp.onWin hB h3) h2).trans
        (add_le_add (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) le_rfl)
      simp only [shiftMesh, add_zero]
      exact sqErr_mono hf hB.free (by positivity) h4 (hp.win_all.le (by omega) h3) h5
        (hle J (Finset.mem_range.1 (hA hJ)))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) le_rfl
  refine (Finset.sum_le_sum_of_subset_of_nonneg hA fun J _ _ =>
    intervalIntegral.integral_nonneg (by gcongr; linarith) fun _ _ => sq_nonneg _).trans ?_
  have h2 := hs N le_rfl
  rw [div_self hN'.ne'] at h2
  change ∑ i ∈ Finset.range N, sqErr f X B ((i:ℝ)/N) (((i:ℝ)+1)/N) ≤ _
  rw [h2]
  exact le_rfl

end OracleCount.SampleMenu
