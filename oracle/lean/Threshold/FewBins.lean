module

public import Threshold.QuietCells
public import SharpCount.Deficit
public import SharpCount.LowerCount
import Mathlib.Tactic

/-! # A partition with small excess has many bins

`few_bins_excess`: for every L there is e > 0 such that for large n, with probability at least 1/2,
every partition of excess e has more than L n^{1/3} bins. The constant e depends on the allowed
probability of failure, here 1/2. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {n : ℕ}

/-- The hypothesis on the cells of the interval q in `quiet_sum`. -/
def QuietOn (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) (w b D : ℝ) (q : ℝ × ℝ)
    (J : Finset ℕ) : Prop :=
  (J.card:ℝ) ≤ D*(n:ℝ)^(1/3:ℝ) ∧
  ∀ j ∉ J, prim f q.1+j*(w^8/(n:ℝ)^(1/3:ℝ))+w^8/(n:ℝ)^(1/3:ℝ) ≤ prim f q.2 →
    (∀ i, prim f (X i) ∈ cell (prim f q.1) (w^8/(n:ℝ)^(1/3:ℝ)) j → X i ∉ S) ∨
    NoLevel f X B b ((n:ℝ)^(1/3:ℝ)) (cell (prim f q.1) (w^8/(n:ℝ)^(1/3:ℝ)) j) ∨
    NoLevel f X B (-b) ((n:ℝ)^(1/3:ℝ)) (cell (prim f q.1) (w^8/(n:ℝ)^(1/3:ℝ)) j)

/-- Quiet cells on finitely many intervals together contain few up-crossings, with high
probability. -/
theorem quiet_event (h : H1Density f) (K : Finset (ℝ × ℝ))
    (hK : ∀ q ∈ K, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ ∀ x ∈ Icc q.1 q.2, 0 < f x)
    {hi : ℝ} (hhi : ∀ x, ext f x ≤ hi) {Λ D ε δ : ℝ} (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hε : 0 < ε)
    (hδ : 0 < δ) : ∃ w b₁ : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 < b₁ ∧ ∀ (S : Set ℝ) (b : ℝ), |b| ≤ b₁ →
      Mostly f δ fun n X => (∀ i, 0 ≤ X i) ∧ ∀ B, FreePartition B →
        n*histLoss f X B ≤ Λ*(n:ℝ)^(1/3:ℝ) → ∀ J : ℝ × ℝ → Finset ℕ,
        (∀ q ∈ K, QuietOn (ext f) X B S w b D q (J q)) →
        ∑ q ∈ K, (ups X B (S ∩ Icc q.1 q.2):ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  have hDe := h.dens
  -- one lower bound of f on all intervals
  have hlow (q : ℝ × ℝ) (hq : q ∈ K) : ∃ lo : ℝ, 0 < lo ∧ ∀ x ∈ Icc q.1 q.2, lo ≤ ext f x := by
    obtain ⟨k1, k2, k3, k4⟩ := hK q hq
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr k2.le)
      hDe.cont.continuousOn
    refine ⟨ext f x₀, ?_, fun x hx => hmin hx⟩
    rw [ext_eq ⟨k1.trans hx₀.1, hx₀.2.trans k3⟩]; exact k4 x₀ hx₀
  choose! lo₀ hlo₀ hlow using hlow
  obtain ⟨lo, hlo, -, hlo'⟩ := exists_common K lo₀ hlo₀
  have hspot (q : ℝ × ℝ) (hq : q ∈ K) : Spot (ext f) lo hi q.1 q.2 :=
    ⟨(hK q hq).1, (hK q hq).2.1, (hK q hq).2.2.1, hlo,
      fun x hx => (hlo' q hq).trans (hlow q hq x hx), fun x _ => hhi x⟩
  have hδ' : 0 < ε*δ/(K.card+1) := by positivity
  obtain ⟨w, b₁, hw, hw1, hb₁, H⟩ := quiet_sum hlo hΛ hD hδ'
  refine ⟨w, b₁, hw, hw1, hb₁, fun S b hb => ?_⟩
  refine Mostly.of_mean (P := fun n X a => (∀ i, 0 ≤ X i) ∧ ∀ B, FreePartition B →
        n*histLoss f X B ≤ Λ*(n:ℝ)^(1/3:ℝ) → ∀ J : ℝ × ℝ → Finset ℕ,
        (∀ q ∈ K, QuietOn (ext f) X B S w b D q (J q)) →
        ∑ q ∈ K, (ups X B (S ∩ Icc q.1 q.2):ℝ) ≤ a) hε
    (fun n X a a' haa h1 => ⟨h1.1, fun B hB hl J hJ => (h1.2 B hB hl J hJ).trans haa⟩) h ?_
  filter_upwards [(Finset.eventually_all K).mpr fun q hq =>
    H (ext f) _ hi q.1 q.2 hDe (hspot q hq)] with n hn
  choose! R r1 r2 r3 r4 using hn
  have hreg := hDe.reg n
  rw [h.law_ext] at r2 r3 r4 hreg
  refine ⟨fun X => ∑ q ∈ K, R q X, fun X => Finset.sum_nonneg fun q hq => r1 q hq X,
    integrable_finsetSum K r2, ?_, ?_⟩
  · rw [integral_finsetSum _ r2]
    refine (Finset.sum_le_sum r3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε hδ]
  · filter_upwards [(Finset.eventually_all K).mpr r4, hreg] with X hX hr
    refine ⟨fun i => (hr.mem i).1.le, fun B hB hl J hJ => Finset.sum_le_sum fun q hq => ?_⟩
    obtain ⟨k1, k2, k3, -⟩ := hK q hq
    refine hX q hq B hB (le_trans ?_ hl) S b hb (J q) (hJ q hq).1 (hJ q hq).2
    rw [loss_ext k1 k2.le k3]
    exact mul_le_mul_of_nonneg_left (loss_interval h X hB k1 k2.le k3) (Nat.cast_nonneg n)

/-- **Proposition A of the note.** -/
theorem few_bins_excess (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {L : ℝ}
    (hL : 0 ≤ L) : ∃ e : ℝ, 0 < e ∧ Mostly f (1/2) fun n X => ∀ B, Excess f X B e →
      L*(n:ℝ)^(1/3:ℝ) < B.card := by
  classical
  have hDe := h.dens
  obtain ⟨c₁, hc₁, hlow⟩ := ups_lower h hne
  obtain ⟨M₁, hM₁, hbud⟩ := budget_tight h (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨hi, hhi0, -, hhi⟩ := exists_max h
  obtain ⟨K, hK, hreg⟩ := exists_good h (show 0 < c₁/8*(1/8) by positivity)
  obtain ⟨w, b₁, hw, hw1, hb₁, hquiet⟩ := quiet_event h K hK hhi (Λ := M₁+1) (D := 6*L+4)
    (ε := c₁/8) (δ := 1/8) (by positivity) (by positivity) (by positivity) (by norm_num)
  obtain ⟨G, a, c, C, hc, hC, hG, hGs, hV⟩ := hreg (w^8/(32*hi)) (by positivity)
  set S : Set ℝ := ⋃ p ∈ G, Icc p.1 p.2 with hS
  let b := min b₁ (c*w^16/(8*hi^2))
  have hb : 0 < b := by positivity
  let e := min (min 1 c₁) (min (c₁/(8*(C+1))) (b*c*w^8/(8*hi)))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : C*e ≤ c₁/8 := by
    have h1 : e ≤ c₁/(8*(C+1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have he4 : e ≤ b*c*w^8/(8*hi) := (min_le_right _ _).trans (min_le_right _ _)
  have hbb₁ : |b| ≤ b₁ := by rw [abs_of_pos hb]; exact min_le_left _ _
  have hbc : b ≤ c*w^16/(8*hi^2) := min_le_right _ _
  clear_value e b
  refine ⟨e, he, ?_⟩
  -- the slopes with the extended derivative
  have hG1 (p) (hp : p ∈ G) : 0 ≤ p.1 ∧ p.2 ≤ 1 := by
    obtain ⟨-, -, q, hq, h1, h2⟩ := hG p hp
    exact ⟨(hK q hq).1.trans h1, h2.trans (hK q hq).2.2.1⟩
  have hGs' : ∑ p ∈ G, (∫ x in p.1..p.2, |(Ioc (0:ℝ) 1).indicator (deriv f) x - a p|) ≤
      w^8/(32*hi)*c := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) hGs
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le (hG p hp).1.le] at hx
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from
      ⟨(hG1 p hp).1.trans_lt hx.1, hx.2.trans (hG1 p hp).2⟩)]
  -- the four events
  have m1 := hlow.mostly (show (0:ℝ) < 1/8 by norm_num)
  have m2 : Mostly f (1/8) fun n X => Budget f M₁ n X := Mostly.of_bad hbud
  have m3 : Mostly f (1/8) fun n X => ∀ B e, Excess f X B e →
      (ups X B Sᶜ : ℝ) ≤ c₁/8*(n:ℝ)^(2/3:ℝ) + C*e*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
      (ups X B Sᶜ : ℝ) ≤ v + C*e*(n:ℝ)^(2/3:ℝ)) (by positivity)
      (fun n X v v' hvv h1 B e hB => (h1 B e hB).trans (by linarith)) h hV
  have m4 := hquiet S b hbb₁
  refine ((m1.and m2).and (m3.and m4)).transfer (by norm_num) ?_
  filter_upwards [large_root (max (max 1 (2/b)) (max (max (6*(G.card:ℝ)) (8*hi^2/(c*w^16)))
    (32*(M₁+1)/c^2/(w^8/(2*(G.card+1)*hi))^3))), eventually_gt_atTop 0]
    with n hTm hn X ⟨⟨e1, e2⟩, e3, hX, e4⟩ B hB
  simp only [max_le_iff] at hTm
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5⟩ := hTm
  by_contra! hcard
  have hn3 := root_cube n
  have hsq := root_sq n
  rw [hsq] at e1 e3 e4
  set T := (n:ℝ)^(1/3:ℝ) with hTn
  have hT0 : 0 < T := by linarith
  have hloss (Q : Bins) (hQ : FreePartition Q) : lossOf (ext f) X Q = histLoss f X Q := by
    rw [← hQ.histLoss_cont X hDe.cont, histLoss_ext]
  have hl : n*histLoss f X B ≤ (M₁+1)*T := by
    have h1 : n*histLoss f X B ≤ n*oracleLoss f X + e*T := hB.2
    have h2 : n*oracleLoss f X ≤ M₁*T := e2.1
    have h3 := mul_le_mul_of_nonneg_right he1 hT0.le
    linarith
  have hlow' : c₁*T^2 ≤ ups X B univ := e1 B ⟨hB.1, hB.2.trans (by gcongr)⟩
  have hout := e3 B e hB
  -- the exceptional cells
  have hJ (q : ℝ × ℝ) (hq : q ∈ K) : ∃ J, QuietOn (ext f) X B S w b (6*L+4) q J := by
    obtain ⟨k1, k2, k3, k4⟩ := hK q hq
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr k2.le)
      hDe.cont.continuousOn
    have hs : Spot (ext f) (ext f x₀) hi q.1 q.2 := by
      refine ⟨k1, k2, k3, ?_, fun x hx => hmin hx, fun x _ => hhi x⟩
      rw [ext_eq ⟨k1.trans hx₀.1, hx₀.2.trans k3⟩]; exact k4 x₀ hx₀
    refine quiet_cells hDe hs hhi t1 hn3 hw hc ?_ hbc ?_ G a (fun p hp => ⟨(hG p hp).1,
      (hG p hp).2.1⟩) hGs' t3 t5 hX hB.1 hcard (K := oracleLoss f X) (fun Q hQ => ?_) ?_ he4 ?_
    · rwa [div_le_iff₀' hb] at t2
    · rw [div_le_iff₀ (by positivity)] at t4 ⊢
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [hloss Q hQ]; exact oracleLoss_le f X hQ
    · rw [hloss B hB.1]; exact hB.2
    · rw [hloss B hB.1]; exact hl
  choose! J hJ using hJ
  have hin := e4 B hB.1 hl J hJ
  have hsum : (ups X B S : ℝ) ≤ ∑ q ∈ K, (ups X B (S ∩ Icc q.1 q.2) : ℝ) := by
    have hc : SubCount fun A => (ups X B A : ℝ) :=
      ⟨by simp [ups], fun h1 => Nat.cast_le.mpr (ups_mono X B h1),
        fun A A' => by exact_mod_cast ups_union X B A A'⟩
    refine le_trans (hc.mono fun x hx => ?_) (hc.biUnion K fun q => S ∩ Icc q.1 q.2)
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨-, -, q, hq, h1, h2⟩ := hG p hp
    exact mem_iUnion₂.mpr ⟨q, hq, hx, h1.trans hxp.1, hxp.2.trans h2⟩
  have htot : (ups X B univ : ℝ) ≤ ups X B S + ups X B Sᶜ := by
    rw [← union_compl_self S]; exact_mod_cast ups_union X B S Sᶜ
  have h9 : C*e*T^2 ≤ c₁/8*T^2 := by gcongr
  have h10 : 0 < c₁*T^2 := by positivity
  linarith

end OracleCount.Threshold
