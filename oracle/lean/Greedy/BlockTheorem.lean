import Greedy.BlockMain
import SharpRisk.Main

/-!
# Pooled greedy trees against local lines reach the best constant

The main statement, `local_lines_uniform`, holds for every density in H¹[0,1] and is uniform in the number
of blocks, in the starts and in the lines.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss)
open OracleCount.SharpRisk (sharpC)
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

variable {f : ℝ → ℝ}

/-- The sum of all costs, in numbers. Here T is n^(1/3) and W is the width of a block in units of 1/T. -/
theorem total_cost {T W M θ H G ρ A₁ S ε c mesh e : ℝ} (hT : 0 < T) (hW : 0 < W) (hMW : M*W = T) (hG : 0 ≤ G)
    (hθ : 0 ≤ θ) (hH : 0 ≤ H) (hmesh : mesh ≤ T*(S+ε/4)) (h1 : (1+G)*θ ≤ ε/4) (h2 : (1+G)*H ≤ ε/4*W)
    (hWA : W ≤ A₁) (he0 : 0 ≤ e) (he : e ≤ ρ) (h3 : A₁^2*ρ ≤ ε/4)
    (hc : c ≤ mesh + M*(1+G)*(θ*W+H) + T*W^2*e) : c ≤ T*(S+ε) := by
  have k1 : M*(1+G)*(θ*W+H) ≤ T*(ε/2) := by
    have hM0 : 0 < M := by by_contra hno; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hno) hW.le; linarith
    calc M*(1+G)*(θ*W+H) = M*(((1+G)*θ)*W+(1+G)*H) := by ring
      _ ≤ M*(ε/4*W+ε/4*W) := by gcongr
      _ = M*W*(ε/2) := by ring
      _ = _ := by rw [hMW]
  have k2 : T*W^2*e ≤ T*(ε/4) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) hT.le
    exact mul_le_mul (pow_le_pow_left₀ hW.le hWA 2) he he0 (sq_nonneg _)
  linarith

/-- **Greedy splitting against local lines.** Let f be any density in H¹[0,1]. The starts have at least K₀
different odd parts and contain 1. The M blocks are at least A₀j wide for each start j, and at most A₁ wide, in units of
n^(-1/3). The lines have mean squared error at most η n^(-2/3). Then outside a null set, all pools of greedy cuts contain a
histogram with loss at most U, and U exceeds the least loss by at most ε n^(-2/3) in mean. -/
theorem local_lines_uniform (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∃ K₀ : ℕ, 0 < A₀ ∧ ∀ A₁ : ℝ, ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (js : List ℕ), 0 < M → 1 ∈ js →
      (∀ j ∈ js, 0 < j ∧ A₀*j ≤ (n:ℝ)^(1/3:ℝ)/M) → K₀ ≤ GreedyFew.oddCount js → (n:ℝ)^(1/3:ℝ)/M ≤ A₁ →
      ∀ a β : ℕ → (Fin n → ℝ) → ℝ, (∀ i, Measurable (a i)) → (∀ i, Measurable (β i)) →
        Integrable (fun X => lineErr f M (fun i => a i X) (fun i => β i X)) (sampleLaw f n) →
        (n:ℝ)^(2/3:ℝ) * ∫ X, lineErr f M (fun i => a i X) (fun i => β i X) ∂sampleLaw f n ≤ η →
        ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw f n) ∧
          (n:ℝ)^(2/3:ℝ) * ∫ X, U X - oracleLoss f X ∂sampleLaw f n ≤ ε ∧
          ∀ᵐ X ∂sampleLaw f n, ∀ pick, LineGreedy M js (fun i => a i X) (fun i => β i X) (List.ofFn X) pick →
            ∀ S, blockPool M js pick ⊆ S → oracleLoss f X ≤ poolLoss f S ∧ poolLoss f S ≤ U X := by
  classical
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f) with hg
  set G := ∫ x in (0:ℝ)..1, g x^2 with hG
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hD.cont.continuousOn
  have hv : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ max 1 V := fun x hx => (hV ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  obtain ⟨A, hA, HB⟩ := block_env
  obtain ⟨d₀, e₀, T₀, m, hMesh, hmesh⟩ := mesh_choice hA hD (by positivity : 0 < ε/2/4)
  obtain ⟨A₀, H, τ, K₀, a1, a2, a3, hn⟩ := HB (ext f) g hD (max 1 V) (ε/2/4/(1+G)) d₀ e₀ T₀ m (le_max_left _ _) hv
    (by positivity) hMesh
  refine ⟨max A₀ ((1+G)*H/(ε/2/4)), K₀, lt_max_of_lt_left (by linarith), fun A₁' => ?_⟩
  set A₁ := max A₁' 1 with hA₁
  have hA10 : 0 < A₁ := lt_max_of_lt_right one_pos
  obtain ⟨l, l0, hl⟩ := light hD (ρ := ε/2/4/A₁^2) (by positivity)
  refine ⟨τ*l/(2*A₁), by positivity, ?_⟩
  obtain ⟨M₁, hM₁⟩ := ((chords_tendsto h).eventually_le_const (by positivity : 0 < τ*l/(2*A₁^3))).exists_forall_of_atTop
  have hTT := SharpRisk.cbrt_tendsto
  have hor := (SharpRisk.oracle_tendsto h).eventually_const_le (sub_lt_self _ (half_pos hε))
  filter_upwards [hn, hmesh, hTT.eventually_gt_atTop (A₁*M₁), eventually_gt_atTop 0, hor] with
    n hn hmesh hTM hn0 hor M js hM h1 hjs hK hWA a β ha hβ hint herr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hNN := SharpRisk.blocks_pos hMesh.T_pos hn0
  have hlaw : sampleLaw f n = iidLaw (densLaw (ext f)) n := by rw [sampleLaw, h.law_ext]
  have hP := hD.prob
  have e23 : (n:ℝ)^(2/3:ℝ) = n/(n:ℝ)^(1/3:ℝ) := by
    have := SharpRisk.scaled_eq hn0 1; simpa using this
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have hT3 : T^3 = n := cube_root
  have e23' : (n:ℝ)^(2/3:ℝ) = T^2 := by rw [e23, ← hT3]; field_simp
  rw [e23'] at herr hor ⊢
  set W := T/M with hW
  have hW0 : 0 < W := by positivity
  have hWA1 : W ≤ A₁ := hWA.trans (le_max_left _ _)
  have hMW : (M:ℝ)*W = T := by rw [hW]; field_simp
  have hwT : ∀ i, (lo M (i+1)-lo M i)*T = W := fun i => by rw [lo_width hM, hW]; ring
  have hWA0 : max A₀ ((1+G)*H/(ε/2/4)) ≤ W := by have := (hjs 1 h1).2; simpa using this
  -- the error against the extended density
  have hle : ∀ a β : ℕ → ℝ, lineErr f M a β = lineErr (ext f) M a β := fun a β => by
    refine Finset.sum_congr rfl fun i hi => intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (lo_lt hM i).le] at hx
    rw [ext_eq ⟨(lo_nonneg M i).trans hx.1, hx.2.trans (lo_le_one (Finset.mem_range.mp hi))⟩]
  simp_rw [hle] at hint herr
  rw [hlaw] at hint herr hor ⊢
  obtain ⟨p, p1, p2, p3⟩ := weights hD hn0 hM a3 ha hβ hint
  have hpl : ∑ i ∈ Finset.range M, p i ≤ l*M := by
    refine p3.trans ?_
    set E := ∑ i ∈ Finset.range M, ∫ x in lo M i..lo M (i+1), (g x - chord (ext f) (lo M i) (lo M (i+1)))^2
    set R := ∫ X, lineErr (ext f) M (fun i => a i X) (fun i => β i X) ∂iidLaw (densLaw (ext f)) n
    have hMM : M₁ < M := by
      have h2 : A₁*M₁ < A₁*M := hTM.trans_le (by rw [← hMW, mul_comm]; exact mul_le_mul_of_nonneg_right hWA1 hM'.le)
      exact_mod_cast lt_of_mul_lt_mul_left h2 hA10.le
    have hE : E ≤ τ*l/(2*A₁^3) := hM₁ M hMM.le
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (lo_lt hM i).le fun x _ => sq_nonneg _
    have hR0 : 0 ≤ T^2*R := mul_nonneg (sq_nonneg _) (integral_nonneg fun X =>
      Finset.sum_nonneg fun i _ => piece_err_nonneg hM _ _ _ _)
    calc n/τ*(1/(M:ℝ)^2*E+R) = M/τ*(W^3*E + W*(T^2*R)) := by rw [← hT3, hW]; field_simp
      _ ≤ M/τ*(A₁^3*(τ*l/(2*A₁^3)) + A₁*(τ*l/(2*A₁))) := by gcongr
      _ = _ := by field_simp; ring
  have hlight := hl M hM p p1 hpl
  -- the blocks
  have hblock : ∀ i : ℕ, ∃ (Js : Finset ℕ) (c : (Fin n → ℝ) → ℝ), i < M → (∀ J ∈ Js, J < SharpRisk.blocks T₀ n ∧
        lo M i ≤ (J:ℝ)/SharpRisk.blocks T₀ n ∧ ((J:ℝ)+1)/SharpRisk.blocks T₀ n ≤ lo M (i+1)) ∧
      Integrable c (iidLaw (densLaw (ext f)) n) ∧ (∀ᵐ X ∂iidLaw (densLaw (ext f)) n, 0 ≤ c X) ∧
        n*∫ X, c X ∂iidLaw (densLaw (ext f)) n ≤
          ∑ J ∈ Js, meshCost A (ext f) g n (SharpRisk.blocks T₀ n) m (d₀/T) e₀ J +
            (1+(chord (ext f) (lo M i) (lo M (i+1)))^2)*(ε/2/4/(1+G)*W+H) +
            n*(lo M (i+1)-lo M i)^2*(∫ x in lo M i..lo M (i+1), g x^2)*p i ∧
        Serves (ext f) n (lo M i) (lo M (i+1)) js (a i) (β i) c := by
    intro i
    by_cases hiM : i < M
    · obtain ⟨Js, J1, c, c1, c2, c3, c4⟩ := hn (lo M i) (lo M (i+1)) (p i) js (a i) (β i) h1 (lo_nonneg _ _) (lo_lt hM i)
        (lo_le_one hiM) (fun j hj => ⟨(hjs j hj).1, by
          rw [hwT]
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg j)).trans (hjs j hj).2⟩) hK
        (p2 i hiM).1 (p2 i hiM).2
      rw [hwT] at c3
      exact ⟨Js, c, fun _ => ⟨J1, c1, c2, c3, c4⟩⟩
    · exact ⟨∅, 0, fun h => (hiM h).elim⟩
  choose Js c hc using hblock
  have hci : Integrable (fun X => ∑ i ∈ Finset.range M, c i X) (iidLaw (densLaw (ext f)) n) :=
    integrable_finsetSum _ fun i hi => (hc i (Finset.mem_range.mp hi)).2.1
  have hoi : Integrable (oracleLoss f) (iidLaw (densLaw (ext f)) n) := by
    have := SharpRisk.ext_integrable h n hn0
    rwa [funext (OracleCount.GeneralPilot.oracleLoss_ext (n := n) f)] at this
  have hcost : n*∫ X, ∑ i ∈ Finset.range M, c i X ∂iidLaw (densLaw (ext f)) n ≤
      T*(sharpC*(∫ x in (0:ℝ)..1, (ext f x*|g x|)^(2/3:ℝ)) + ε/2) := by
    rw [integral_finsetSum _ fun i hi => (hc i (Finset.mem_range.mp hi)).2.1, Finset.mul_sum]
    have hs := Finset.sum_le_sum fun i hi => (hc i (Finset.mem_range.mp hi)).2.2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hs
    have s1 := mesh_sum hM hNN (fun i hi => (hc i hi).1) (c := meshCost A (ext f) g n (SharpRisk.blocks T₀ n) m (d₀/T) e₀)
      fun J _ => meshCost_nonneg hA _ _ _ _ _ (div_nonneg hMesh.d_pos.le hT0.le) hMesh.ε_pos J
    have s2 := chord_sq hD hM
    have s3 : ∑ i ∈ Finset.range M, n*(lo M (i+1)-lo M i)^2*(∫ x in lo M i..lo M (i+1), g x^2)*p i =
        T*W^2*∑ i ∈ Finset.range M, (∫ x in lo M i..lo M (i+1), g x^2)*p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hwT i, ← hT3]; ring
    rw [s3] at hs
    refine total_cost (θ := ε/2/4/(1+G)) (H := H) (G := G) (A₁ := A₁) (ρ := ε/2/4/A₁^2) hT0 hW0 hMW hG0 (by positivity) a2 hmesh
      (by field_simp; exact le_rfl) ?_ hWA1 ?_ hlight (by field_simp; exact le_rfl) (hs.trans ?_)
    · have := (le_max_right _ _).trans hWA0
      rw [div_le_iff₀ (by positivity)] at this; linarith
    · exact Finset.sum_nonneg fun i _ => mul_nonneg
        (intervalIntegral.integral_nonneg (lo_lt hM i).le fun x _ => sq_nonneg _) (p1 i).1
    · refine add_le_add_left (add_le_add s1 (mul_le_mul_of_nonneg_right ?_ (by positivity))) _
      rw [mul_add, mul_one]; exact add_le_add_right s2 _
  refine ⟨fun X => ∑ i ∈ Finset.range M, c i X, hci, ?_, ?_⟩
  · rw [integral_sub hci hoi, mul_sub]
    have h2 : T^2*∫ X, ∑ i ∈ Finset.range M, c i X ∂iidLaw (densLaw (ext f)) n ≤
        sharpC*(∫ x in (0:ℝ)..1, (ext f x*|g x|)^(2/3:ℝ)) + ε/2 := by
      refine le_of_mul_le_mul_left ?_ hT0
      refine le_trans (le_of_eq ?_) hcost
      rw [← hT3]; ring
    rw [hg, SharpRisk.ext_integral] at h2
    linarith
  · have hall : ∀ᵐ X ∂iidLaw (densLaw (ext f)) n, ∀ i ∈ Finset.range M, ∀ pick : ℕ → Rule (List.ofFn X),
        (∀ j ∈ js, Greedy (lineAt (a i X) (β i X)) (pick j)) → ∀ p q : Cut (List.ofFn X), p.x = lo M i → q.x = lo M (i+1) →
        ∀ S : Set (Cut (List.ofFn X)), (∀ j ∈ js, treeOn (pick j) (lo M i) (lo M (i+1)) j ⊆ S) → Piece (ext f) S p q (c i X) :=
      (Finset.eventually_all _).mpr fun i hi => (hc i (Finset.mem_range.mp hi)).2.2.2.2
    have hop := oracle_le_pool h hn0
    rw [hlaw] at hop
    filter_upwards [hall, hop] with X hX hX2 pick hp S hS
    refine ⟨hX2 S, ?_⟩
    have h2 := join_blocks hD.cont hM hS (c := fun i => c i X) fun i hi p q hpx hqx =>
      hX i (Finset.mem_range.mpr hi) (pick i) (hp i hi) p q hpx hqx S fun j hj d hd => hS ⟨i, hi, Or.inl ⟨j, hj, hd⟩⟩
    refine le_trans (le_of_eq ?_) h2
    unfold poolLoss
    exact iInf_congr fun cs => loss_congr (fun x hx => (ext_eq hx).symm) cs.1 le_rfl zero_le_one le_rfl

end GreedyBlock
