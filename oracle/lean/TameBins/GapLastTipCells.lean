module

public import TameBins.EdgeSparseCell
public import TameBins.EdgeNoise
public import TameBins.EdgeRuns
import Mathlib.Tactic

/-!
# Sparse cells with a common knot

`Pinned`: there is an observation in `[c,d]` that is a knot of all best lists over `[c,d]`. The
good event of a sparse cell gives this (`pinned_of_good`), as in the proof of
`Edge.Sparse.sparseCell`. In a long row of sparse cells there are two such cells, with a
probability near 1 (`two_pinned`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Last.Tip
open FreeCuts (Knot below upto)
open Edge (mass Slow Opt lam mass_mono lineBound)
open Edge.Sparse (Good exists_one good_meas good_prob farL_le farR_le below_eq upto_eq cont)
open OracleCount (Batch poissonSample countIn)
open OracleCount.CLT (countField countField_mono countField_le)
open OracleCount.AlmostSure (countIn_union)

variable {f : ℝ → ℝ} {I : Set ℝ} {n m : ℕ} {X : Fin m → ℝ} {a b c d c' d' l r : ℝ}

/-- An observation in `[c,d]` is a knot of all best lists over `[c,d]`. -/
def Pinned (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (c d : ℝ) : Prop :=
  ∃ i, X i ∈ Ioo c d ∧ ∀ p e s, Opt V I X p e s → p.1 ≤ c → (∀ q ∈ e, d ≤ q.1) →
    (e = none → ¬ BddAbove I) → (X i, upto X (X i)) ∈ s

theorem Pinned.mono {V : ℝ → ℝ} (h : Pinned V I X c' d') (hc : c ≤ c') (hd : d' ≤ d) :
    Pinned V I X c d := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, Ioo_subset_Ioo hc hd h1, fun p e s hs hp he hn =>
    h2 p e s hs (hp.trans hc) (fun q hq => hd.trans (he q hq)) hn⟩

/-- **A good sparse cell.** -/
theorem pinned_of_good : ∃ G A : ℝ, 1 ≤ G ∧ 2 ≤ A ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n m : ℕ)
    (X : Fin m → ℝ) (a b c d : ℝ), Density f → Slow f I → Function.Injective X → c ∈ I → d ∈ I →
    0 < c → (∀ x ∈ Icc c d, lam f n x ≤ 1) → c ≤ a → b ≤ d → mass f n a = mass f n c + G →
    mass f n b = mass f n c + G + 1 → G + 1 + A ≤ mass f n d - mass f n c →
      (⟨m, X⟩ : Batch) ∈ Good f n I a b c d (3 / 2) 2 8 → Pinned (mass f n) I X c d := by
  obtain ⟨G, A, hG, hA, hK⟩ := Edge.sparseKnot 1 8 one_pos (by norm_num)
  refine ⟨G, A, hG, hA, fun f I n m X a b c d hf hI hX hc hd h0 hlam ha1 hb2 ha hb hm h => ?_⟩
  have hmono := mass_mono hf n
  obtain ⟨g1, g2, g3⟩ := h
  obtain ⟨i, hi, hone⟩ := exists_one g2
  have hca : c < a := by
    refine lt_of_le_of_ne ha1 fun k => ?_
    rw [← k] at ha; linarith
  have hiv : X i ∈ Ioo c d := ⟨hca.trans_le hi.1, hi.2.trans_le hb2⟩
  have hiI : X i ∈ I := hI.interval.out hc hd (Ioo_subset_Icc_self hiv)
  have hi0 : 0 < X i := h0.trans hiv.1
  have hAX : A * X i ≤ d := by
    by_contra! k
    have k1 := hI.slope hf hiI hd hi0 hiv.2.le (hlam _ (Ioo_subset_Icc_self hiv))
    have k2 := hmono hi.2.le
    have k3 : 1 / X i * (d - X i) < 1 / X i * (A * X i) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have k4 : 1 / X i * (A * X i) = A := by field_simp
    linarith
  refine ⟨i, hiv, fun p e s hs hp he hn => hK f I n m X c d i hf hI hX hc hd h0 hlam hiv hone
    ?_ hAX ?_ ?_ p e s hs hp he hn⟩
  · linarith [hmono hi.1]
  · intro x hx hxc
    have k := g1 x hx hxc
    rwa [OracleCount.CLT.count_ico _ hxc, below_eq, below_eq] at k
  · intro x hx hdx
    have k := g3 x hx hdx
    have k2 : countIn (Iic x) ⟨m, X⟩ = countIn (Iic d) ⟨m, X⟩ + countIn (Ioc d x) ⟨m, X⟩ := by
      have k3 : Disjoint (Iic d) (Ioc d x) := disjoint_left.2 fun y h h' => h'.1.not_ge h
      rw [← Iic_union_Ioc_eq_Iic hdx, countIn_union k3]
    rw [upto_eq, upto_eq] at k2
    rw [k2]; push_cast; linarith

/-- The good event and the one for the data in `[l,r]`. -/
theorem good_near (hf : Density f) (hlc : l ≤ c) (hcd : c ≤ d) (hdr : d ≤ r) :
    (poissonSample (law f) n).real (Good f n (Icc l r) a b c d (5 / 4) (3 / 2) 8 \
      Good f n I a b c d (3 / 2) 2 8) ≤ 2 * Real.exp (-(1 / 8 * (mass f n c - mass f n l))) +
        2 * Real.exp (-(1 / 8 * (mass f n r - mass f n d))) := by
  have := hf.prob
  have e1 := farL_le (n := n) (B := 8) (I := I) (J := Icc l r) lineBound hf
    (fun x _ h h' => ⟨h, h'.trans (hcd.trans hdr)⟩) ⟨le_rfl, hlc.trans (hcd.trans hdr)⟩ hlc
  have e2 := farR_le (n := n) (B := 8) (I := I) (J := Icc l r) lineBound hf
    (fun x _ h h' => ⟨(hlc.trans hcd).trans h', h⟩) ⟨hlc.trans (hcd.trans hdr), le_rfl⟩ hdr
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) e1)
      (ENNReal.toReal_le_of_le_ofReal (by positivity) e2)))
  rintro w ⟨⟨g1, g2, g3⟩, hno⟩
  by_cases k : Edge.Sparse.GuardL f n I c (3 / 2) 8 w
  · exact .inr ⟨g3, fun k' => hno ⟨k, g2, k'⟩⟩
  · exact .inl ⟨g1, k⟩

/-- **Two common knots at observations** in a long sparse interval, with a probability near 1. -/
theorem two_pinned : ∃ M : ℝ, 0 < M ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ, 0 < N ∧
    ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (c d : ℝ), Density f → Slow f I → c ∈ I → d ∈ I → 0 < c →
      c ≤ d → (∀ x ∈ Icc c d, lam f n x ≤ 1) → mass f n d - mass f n c = 2 * N * M →
        ∃ S : Set Batch, MeasurableSet[countField I] S ∧ (poissonSample (law f) n).real Sᶜ ≤ η ∧
          ∀ (m : ℕ) (X : Fin m → ℝ), Function.Injective X → (⟨m, X⟩ : Batch) ∈ S →
            ∃ x ∈ Icc c d, Pinned (mass f n) I X c x ∧ Pinned (mass f n) I X x d := by
  obtain ⟨G, A, hG, hA, H⟩ := pinned_of_good
  set M := G + 1 + A
  have hM : 0 < M := by simp only [M]; linarith
  obtain ⟨C, κ, hC, hκ, hrun⟩ := Edge.runBound 4 (M / 8) (Real.exp (-M) / 4) (by norm_num)
    (by positivity) (by positivity)
  refine ⟨M, hM, fun η hη => ?_⟩
  have lim : Tendsto (fun N : ℕ => 2 * (C * Real.exp (-(κ * √N)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => κ * √(N : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ
    simpa [Function.comp_def] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C).const_mul 2
  obtain ⟨N, hN, hN0⟩ := ((lim.eventually_le_const hη).and (eventually_gt_atTop 0)).exists
  refine ⟨N, hN0, fun f I n c d hf hI hc hd h0 hcd hlam hmass => ?_⟩
  have := hf.prob
  have hmono := mass_mono hf n
  have hsub := hI.interval.out hc hd
  -- the ends of the cells
  have hy (j : ℕ) : ∃ x ∈ Icc c d, mass f n x = mass f n c + (min j (2 * N) : ℕ) * M := by
    refine intermediate_value_Icc hcd (cont hf n).continuousOn ⟨?_, ?_⟩
    · have : 0 ≤ ((min j (2 * N) : ℕ) : ℝ) * M := by positivity
      linarith
    · have h1 : ((min j (2 * N) : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast min_le_right j (2 * N)
      have := mul_le_mul_of_nonneg_right h1 hM.le
      linarith
  choose y hy hym using hy
  have hym' {j : ℕ} (hj : j ≤ 2 * N) : mass f n (y j) = mass f n c + j * M := by
    rw [hym, min_eq_left hj]
  have lt_of {x z : ℝ} (h : mass f n x < mass f n z) : x < z := by
    by_contra! k; exact (hmono k).not_gt h
  have hlt {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * N) : y i < y j := lt_of (by
    rw [hym' hj, hym' (hij.le.trans hj)]
    have : (i : ℝ) < j := by exact_mod_cast hij
    nlinarith)
  -- the place of the observation
  have hab (j : ℕ) : ∃ a b, j < 2 * N → y j ≤ a ∧ a ≤ b ∧ b ≤ y (j + 1) ∧
      mass f n a = mass f n (y j) + G ∧ mass f n b = mass f n (y j) + G + 1 := by
    by_cases hj : j < 2 * N
    · have h1 := hlt (Nat.lt_succ_self j) hj
      have h2 : mass f n (y (j + 1)) = mass f n (y j) + M := by
        rw [hym' hj, hym' hj.le]; push_cast; ring
      obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ : ∃ a ∈ Icc (y j) (y (j + 1)), mass f n a = mass f n (y j) + G :=
        intermediate_value_Icc h1.le (cont hf n).continuousOn
          ⟨by linarith, by simp only [M] at h2; linarith⟩
      obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ : ∃ b ∈ Icc a (y (j + 1)), mass f n b = mass f n (y j) + G + 1 :=
        intermediate_value_Icc ha2 (cont hf n).continuousOn
          ⟨by linarith, by simp only [M] at h2; linarith⟩
      exact ⟨a, b, fun _ => ⟨ha1, hb1, hb2, ha, hb⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose a b hab using hab
  let S (j : ℕ) : Set Batch := Good f n I (a j) (b j) (y j) (y (j + 1)) (3 / 2) 2 8
  have hS {j : ℕ} (hj : j < 2 * N) : MeasurableSet[countField I] (S j) := by
    obtain ⟨h1, h2, h3, -⟩ := hab j hj
    exact good_meas hf hI.interval (hsub (hy j)) (hsub (hy _)) h1 h2 h3
  have R := hrun (law f) n (2 * N) y S (fun j hj => hlt (Nat.lt_succ_self j) hj)
    (fun j hj => countField_le _ _ (hS hj)) fun q j hq hqj hj => by
      have hj' : j < 2 * N := by omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := hab j hj'
      have k1 : y (j - q) ≤ y j := (hlt (by omega) hj'.le).le
      have k2 : y j ≤ y (j + 1) := h1.trans (h2.trans h3)
      have k3 : y (j + 1) ≤ y (j + q + 1) := (hlt (by omega) hj).le
      refine ⟨Good f n (Icc (y (j - q)) (y (j + q + 1))) (a j) (b j) (y j) (y (j + 1)) (5 / 4)
        (3 / 2) 8, good_meas hf ordConnected_Icc ⟨k1, k2.trans k3⟩ ⟨k1.trans k2, k3⟩ h1 h2 h3,
        ?_, ?_⟩
      · refine le_trans (le_of_eq ?_) (good_prob lineBound hf ordConnected_Icc ⟨k1, k2.trans k3⟩
          ⟨k1.trans k2, k3⟩ h1 h2 h3 (by rw [h4, h5]; ring))
        rw [hym' hj', hym' hj'.le]; push_cast; ring_nf
      · refine (good_near hf k1 k2 k3).trans (le_of_eq ?_)
        rw [hym' hj, hym' hj', hym' hj'.le, hym' (by omega : j - q ≤ 2 * N), Nat.cast_sub hqj]
        push_cast; ring_nf
  let F (i j : ℕ) : Set Batch := {w | ∀ k ∈ Finset.Ico i j, w ∉ S k}
  have hF {i j : ℕ} (hj : j ≤ 2 * N) : MeasurableSet[countField I] (F i j)ᶜ := by
    have e : (F i j)ᶜ = ⋃ k ∈ Finset.Ico i j, S k := by
      ext w; simp [F, and_assoc]
    rw [e]
    exact @Finset.measurableSet_biUnion _ _ (countField I) _ _ fun k hk =>
      hS ((Finset.mem_Ico.1 hk).2.trans_le hj)
  have pin {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * N) {m : ℕ} {X : Fin m → ℝ}
      (hX : Function.Injective X) (h : (⟨m, X⟩ : Batch) ∈ (F i j)ᶜ) :
      Pinned (mass f n) I X (y i) (y j) := by
    simp only [F, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, Finset.mem_Ico] at h
    obtain ⟨k, ⟨k1, k2⟩, h⟩ := h
    have hk : k < 2 * N := k2.trans_le hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hab k hk
    refine (H f I n m X (a k) (b k) (y k) (y (k + 1)) hf hI hX (hsub (hy k)) (hsub (hy _))
      (h0.trans_le (hy k).1) (fun x hx => hlam x ⟨(hy k).1.trans hx.1, hx.2.trans (hy _).2⟩)
      h1 h3 h4 h5 ?_ h).mono ?_ ?_
    · rw [hym' hk, hym' hk.le]; push_cast; simp only [M]; linarith
    · rcases k1.eq_or_lt with rfl | k1
      exacts [le_rfl, (hlt k1 hk.le).le]
    · rcases (Nat.succ_le_of_lt k2).eq_or_lt with e | k2
      · exact (congrArg y e).le
      · exact (hlt k2 hj).le
  refine ⟨(F 0 N)ᶜ ∩ (F N (2 * N))ᶜ, @MeasurableSet.inter _ (countField I) _ _ (hF (by omega))
    (hF le_rfl), ?_, fun m X hX h => ⟨y N, hy N, (pin (by omega) (by omega) hX h.1).mono (hy 0).1
      le_rfl, (pin (by omega) le_rfl hX h.2).mono le_rfl (hy _).2⟩⟩
  rw [compl_inter, compl_compl, compl_compl]
  refine (measureReal_union_le _ _).trans ((add_le_add (R 0 N (by omega) (by omega))
    (R N (2 * N) (by omega) le_rfl)).trans (le_trans (le_of_eq ?_) hN))
  rw [show 2 * N - N = N - 0 by omega, Nat.sub_zero]; ring

end TameBins.Last.Tip
