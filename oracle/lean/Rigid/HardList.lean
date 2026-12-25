module

public import Rigid.HardChain
import CountClt.RunProb
import Mathlib.Tactic

/-!
# Counting the intervals that are not easy

`hardCount_le`: if each interval between neighbours in the list is easy or contains one point z of a
finite set and has at most B z bins, then the total count of the hard ones is at most the sum of
the B z. `counts_ok`: all intervals of length at least c n^(-1/4) contain 3/4 of the expected number
of observations, up to a small probability.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace Rigid

variable {g : ℝ → ℝ} {n : ℕ} {δ : ℝ} {w : Batch}

theorem hardCount_le {B : ℝ → ℝ} (hB : ∀ z, 0 ≤ B z) (K : List ℝ) (hK : K.Pairwise (· < ·)) :
    ∀ Z : Finset ℝ, (∀ a ∈ K, ∀ b ∈ K, a < b → (∀ x ∈ K, x ∉ Ioo a b) →
      Easy g n δ w a b ∨ ∃ z ∈ Z, z ∈ Ioo a b ∧ winHi g n a b w ≤ B z) →
    hardCount g n δ w K ≤ ∑ z ∈ Z, B z := by
  classical
  induction K with
  | nil => intro Z _; exact Finset.sum_nonneg fun z _ => hB z
  | cons a K ih =>
    cases K with
    | nil => intro Z _; exact Finset.sum_nonneg fun z _ => hB z
    | cons b K =>
      intro Z h
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hK
      have hab : a < b := h1 b (by simp)
      have hge : ∀ x ∈ b :: K, b ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact ((List.pairwise_cons.mp h2).1 x hx).le
      have tail (a' : ℝ) (ha' : a' ∈ b :: K) (b' : ℝ) (hb' : b' ∈ b :: K) (hlt : a' < b')
          (hno : ∀ x ∈ b :: K, x ∉ Ioo a' b') :
          Easy g n δ w a' b' ∨ ∃ z ∈ Z, z ∈ Ioo a' b' ∧ winHi g n a' b' w ≤ B z := by
        refine h a' (.tail _ ha') b' (.tail _ hb') hlt fun x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        · intro h3; linarith [h3.1, hge a' ha']
        · exact hno x hx
      have head := h a (by simp) b (by simp) hab fun x hx h3 => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt_irrefl _ h3.1
        · linarith [h3.2, hge x hx]
      rw [hardCount]
      by_cases he : Easy g n δ w a b
      · rw [ite_eq_left he, zero_add]; exact ih h2 Z tail
      · rw [ite_eq_right he]
        obtain ⟨z, hz, hzI, hzB⟩ := head.resolve_left he
        rw [← Finset.add_sum_erase _ _ hz]
        refine add_le_add hzB (ih h2 _ fun a' ha' b' hb' hlt hno => ?_)
        refine (tail a' ha' b' hb' hlt hno).imp_right ?_
        rintro ⟨z', hz', hzI', hzB'⟩
        refine ⟨z', Finset.mem_erase.mpr ⟨?_, hz'⟩, hzI', hzB'⟩
        rintro rfl
        linarith [hzI.2, hzI'.1, hge a' ha']

/-- **A finite set of knots gives a list of cuts.** -/
theorem exists_list {F Z : Finset ℝ} {B : ℝ → ℝ} (hB : ∀ z, 0 ≤ B z) (h0 : 0 ∈ F) (h1 : 1 ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc (0:ℝ) 1) (hc : ∀ x ∈ F, 0 < x → x < 1 → AllHave g n 0 1 w x)
    (h : ∀ a ∈ F, ∀ b ∈ F, a < b → (∀ x ∈ F, x ∉ Ioo a b) →
      Easy g n δ w a b ∨ ∃ z ∈ Z, z ∈ Ioo a b ∧ winHi g n a b w ≤ B z) :
    ∃ K, CutList g n w K ∧ hardCount g n δ w K ≤ ∑ z ∈ Z, B z := by
  have hs : (F.sort (· ≤ ·)).Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have hm (x : ℝ) : x ∈ F.sort (· ≤ ·) ↔ x ∈ F := Finset.mem_sort _
  refine ⟨F.sort (· ≤ ·), ⟨?_, ?_, List.isChain_iff_pairwise.mpr hs, fun τ hτ h2 h3 => ?_⟩,
    hardCount_le hB _ hs Z fun a ha b hb hab hx => h a ((hm a).mp ha) b ((hm b).mp hb) hab
      fun x hx' => hx x ((hm x).mpr hx')⟩
  · obtain ⟨a, K, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((hm 0).mpr h0))
    rw [e] at hs hm ⊢
    have h4 := (hF a ((hm a).mp (by simp))).1
    rcases List.mem_cons.mp ((hm 0).mpr h0) with h5 | h5
    · rw [← h5]; rfl
    · linarith [(List.pairwise_cons.mp hs).1 0 h5]
  · rcases List.eq_nil_or_concat (F.sort (· ≤ ·)) with e | ⟨K, a, e⟩
    · rw [e] at hm; exact absurd ((hm 0).mpr h0) (by simp)
    · rw [List.concat_eq_append] at e
      rw [e] at hs hm ⊢
      have h4 := (hF a ((hm a).mp (by simp))).2
      rcases List.mem_append.mp ((hm 1).mpr h1) with h5 | h5
      · linarith [(List.pairwise_append.mp hs).2.2 1 h5 a (by simp)]
      · rw [List.mem_singleton.mp h5]; simp
  · refine ⟨0, 1, le_rfl, le_rfl, ⟨h2, h3⟩, fun a b ha ha' hb hb' σ P hP => ?_⟩
    obtain rfl : a = 0 := le_antisymm ha' ha
    obtain rfl : b = 1 := le_antisymm hb' hb
    exact hc τ ((hm τ).mp hτ) h2 h3 σ P hP

/-! ### Enough observations -/

/-- Enough observations in all intervals of length at least ℓ. -/
def Filled (g : ℝ → ℝ) (n : ℕ) (ℓ : ℝ) (w : Batch) : Prop :=
  ∀ a b, 0 ≤ a → b ≤ 1 → ℓ ≤ b - a → 3/4 * (n * ∫ x in a..b, g x) ≤ cnt w a b

theorem counts_ok (hr : Regular g) {c : ℝ} (hc : 0 < c) (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    (poissonSample (densLaw g) n).real {w | ¬ Filled g n (c*(n:ℝ)^(-(1/4):ℝ)) w} ≤
      ((n:ℝ)^k)⁻¹ := by
  have := hr.h1.prob
  obtain ⟨lo, hi, S, hB⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hlo := hB.lo_pos
  obtain ⟨Λ, hΛ, ht⟩ := noise_tails hr.h1
  have hrate := tailRate_pos hΛ
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hT.eventually_ge_atTop (16/(lo*c)),
    exp_small (2*tailConst Λ) hrate one_pos (show (0:ℝ) < 2/3 by norm_num) k] with n hn h1 hexp
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h2f : densLaw g ≤ 2 • densLaw g := by rw [two_smul]; exact Measure.le_add_right le_rfl
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := by positivity
  obtain ⟨E, -, hE, hw⟩ := ht (densLaw g) h2f n hn 0 (fun x _ => by simp) 0 1 le_rfl zero_le_one
    le_rfl T 0
  have e1 : √(1*(n:ℝ)^(2/3:ℝ)) = T := by
    rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num [T]
  rw [e1] at hexp
  refine (measureReal_mono (s₂ := E) fun w hw' => ?_).trans (hE.trans (le_trans ?_ hexp))
  · by_contra hwE
    refine hw' fun a b ha hb hab => ?_
    have hℓ : 0 < c*(n:ℝ)^(-(1/4):ℝ) := by positivity
    have hlt : a < b := by linarith
    have key (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        |(cnt w 0 s : ℝ) - n * ∫ x in (0:ℝ)..s, g x| ≤ 2*T^2 := by
      have h3 := (hw w hwE s hs).1 (mul_nonneg hT0.le (by linarith [hs.1]))
      change |noise g n w 0 s| ≤ T + T*(s-0) at h3
      rw [noise, abs_div, abs_of_pos hT0, div_le_iff₀ hT0] at h3
      refine h3.trans ?_
      have : T*(s-0) ≤ T := mul_le_of_le_one_right hT0.le (by linarith [hs.2])
      nlinarith
    have h4 := abs_le.mp (key a ⟨ha, by linarith⟩)
    have h5 := abs_le.mp (key b ⟨by linarith, hb⟩)
    have h6 : (cnt w 0 b : ℝ) = cnt w 0 a + cnt w a b := by
      have := countIn_union (S := Ico 0 a) (S' := Ico a b)
        (Ico_disjoint_Ico_same) w
      rw [Ico_union_Ico_eq_Ico ha hlt.le] at this
      simp only [cnt]; exact_mod_cast this
    have h7 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hr.cont.intervalIntegrable 0 a) (hr.cont.intervalIntegrable a b)
    have h8 := (hB.mass hr.cont ha hlt.le hb).1
    rw [← h7, mul_add] at h5
    have h9 : 16*T^2 ≤ n*(∫ x in a..b, g x) := by
      have k1 : 16*T^2 ≤ n*(lo*(c*(n:ℝ)^(-(1/4):ℝ))) := by
        rw [div_le_iff₀ (by positivity)] at h1
        have k2 : T^2*(n:ℝ)^(1/12:ℝ) = n*(n:ℝ)^(-(1/4):ℝ) := by
          rw [hTd, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
          nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
          rw [← Real.rpow_add hn0]; norm_num
        calc 16*T^2 ≤ (n:ℝ)^(1/12:ℝ)*(lo*c)*T^2 := by gcongr
          _ = (T^2*(n:ℝ)^(1/12:ℝ))*(lo*c) := by ring
          _ = _ := by rw [k2]; ring
      refine k1.trans ?_
      gcongr
      exact (mul_le_mul_of_nonneg_left hab hlo.le).trans h8
    linarith [h4.2, h5.1]
  · have hC := tailConst_one hΛ
    have e2 : tailRate Λ*(T + 0/2 - 2*0) = tailRate Λ*T := by ring
    rw [e2]
    gcongr
    exact le_mul_of_one_le_left (Real.exp_pos _).le hn1

end Rigid
