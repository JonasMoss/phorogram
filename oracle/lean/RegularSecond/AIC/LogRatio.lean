module
public import RegularSecond.AIC.LogWhite

/-! # Cancellation of the density in the likelihood covariance
See oracle/notes/regular-ranking.md sections 13.3 and 15.5. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

def block (M m i : ℕ) := i / (M/m)

def ratio (f : ℝ → ℝ) (M m i : ℕ) :=
  (M*pr f M i)/(m*pr f m (block M m i))

theorem block_lt (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) (hi : i < M) :
    block M m i < m := by
  have e : m*(M/m) = M := Nat.mul_div_cancel' hd
  have h : 0 < M/m := Nat.div_pos (Nat.le_of_dvd hM hd) hm
  exact (Nat.div_lt_iff_lt_mul h).mpr (e.symm ▸ hi : i < m*(M/m))

private theorem endpoint (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) (i : ℕ) :
    ((i:ℝ)+1)/M ∈ ucell m (block M m i) := by
  obtain ⟨r,rfl⟩ := hd
  have hr := Nat.pos_of_mul_pos_left hM
  rw [mem_ucell,block,Nat.mul_div_cancel_left _ hm,Nat.cast_mul]
  have a := Nat.div_mul_le_self i r
  have b : i < i/r*r+r := Nat.lt_div_mul_add hr
  have a' : ((i/r:ℕ):ℝ)*r < (i:ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le a
  have b' : (i:ℝ)+1 ≤ ((i/r:ℕ):ℝ)*r+r := by exact_mod_cast b
  constructor <;> field_simp <;> linarith

private theorem heights (hf : UnitH1 f f') {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, 0 < m → ∀ j < m, ∀ x ∈ ucell m j, |m*pr f m j - f x| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  refine ⟨N,fun m hnm hm j hj x hx => ?_⟩
  have a : 1/(m:ℝ) < δ := (div_lt_comm₀ (by positivity) hδ).mpr
    (hN.trans_le (by exact_mod_cast hnm))
  have sub := ucell_subset hm hj
  have e : m*pr f m j - f x = m * ∫ y in ucell m j, (f y - f x) := by
    rw [integral_sub hf.integrable.integrableOn (integrableOn_const (volume_ucell_ne m j)),
      setIntegral_const, volume_ucell hm, smul_eq_mul]
    change _ = m * (pr f m j - _)
    field_simp
  have b := norm_setIntegral_le_of_norm_le_const (C := ε) (f := fun y => f y - f x)
    (volume_ucell_ne m j).lt_top fun y hy => by
      refine (h y (Set.Ioc_subset_Icc_self (sub hy)) x (Set.Ioc_subset_Icc_self (sub hx)) ?_).le
      rw [mem_ucell] at hx hy
      rw [Real.dist_eq,abs_lt]
      have eq : ((j:ℝ)+1)/m = j/m + 1/(m:ℝ) := by ring
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [volume_ucell hm,Real.norm_eq_abs] at b
  rw [e,abs_mul,Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m)).trans_eq (by field_simp)

theorem ratio_close (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, 0 < m → ∀ M : ℕ, 0 < M → m ∣ M →
      ∀ i < M, |ratio f M m i - 1| ≤ ε := by
  obtain ⟨N,H⟩ := heights hf (by positivity : 0 < ε*c/2)
  refine ⟨N,fun m hn hm M hM hd i hi => ?_⟩
  have j := block_lt hm hM hd hi
  have a := H m hn hm _ j _ (endpoint hm hM hd i)
  have b := H M (hn.trans (Nat.le_of_dvd hM hd)) hM i hi (((i:ℝ)+1)/M)
    ((mem_ucell _ _ _).mpr ⟨div_lt_div_of_pos_right (by linarith) (by positivity),le_rfl⟩)
  have l : c ≤ m*pr f m (block M m i) := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (pr_lower hf hb hm (mem_range.mpr j))
  have u := hc.trans_le l
  rw [ratio,div_sub_one u.ne',abs_div,abs_of_pos u,div_le_iff₀ u]
  exact (show |M*pr f M i - m*pr f m (block M m i)| ≤ ε*c from
    (abs_sub_le _ (f (((i:ℝ)+1)/M)) _).trans (by
      rw [abs_sub_comm _ (m*pr f m (block M m i))]; linarith)).trans
        (mul_le_mul_of_nonneg_left l he.le)

def hit (M m i j : ℕ) : ℝ := if block M m i = block M m j then 1 else 0

def weight (M m k i j : ℕ) : ℝ := hit M m i j * hit M k i j * (1/M:ℝ) * (1/M:ℝ)

def overlap (f : ℝ → ℝ) (M m k : ℕ) :=
  m * ∑ i ∈ range M, ∑ j ∈ range M,
    weight M m k i j * (ratio f M m i * ratio f M k j)

def flatOne := Set.indicator (Set.Icc (0:ℝ) 1) (fun _ => (1:ℝ))

theorem flatOne_flat : Flat flatOne 1 := by
  refine ⟨measurable_const.indicator measurableSet_Icc,fun x => ?_,fun x hx =>
    Set.indicator_of_notMem hx _⟩
  unfold flatOne Set.indicator
  split <;> norm_num

theorem hit_eq (M m i j : ℕ) :
    coef 0 lossWeights m (block M m i) (block M m j) = hit M m i j := by
  unfold hit coef
  split_ifs with h
  · simp [lagTotal,lossWeights]
  · rw [lossWeights,ite_eq_right (by simp only [lag]; omega)]

theorem geometry (hm : 0 < m) (hk : 0 < k) (hM : 0 < M) (hd : m ∣ M) (he : k ∣ M) :
    quadJ 0 lossWeights flatOne m k = m * ∑ i ∈ range M, ∑ j ∈ range M,
      weight M m k i j := by
  have u (i) (hi : i ∈ range M) : pr flatOne M i = 1/(M:ℝ) := by
    change (∫ x in ucell M i, flatOne x) = _
    rw [setIntegral_congr_fun (measurableSet_ucell M i) (g := fun _ => (1:ℝ))
      (fun x hx => Set.indicator_of_mem
        (Set.Ioc_subset_Icc_self (ucell_subset hM (mem_range.mp hi) hx)) _),
      setIntegral_const,volume_ucell hM,smul_eq_mul,mul_one]
  rw [quadJ_sum flatOne_flat hm hk hM hd he]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [u i hi,u j hj,weight,← hit_eq,← hit_eq]
  rfl

theorem overlap_close (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, ∀ M : ℕ, 0 < M → m ∣ M → k ∣ M →
      |overlap f M m k - quadJ 0 lossWeights flatOne m k| ≤
        3*ε*quadJ 0 lossWeights flatOne m k := by
  obtain ⟨N,H⟩ := ratio_close hf hc hb he
  refine ⟨N,fun m hm k hk M hM hd hu => ?_⟩
  have a := Nat.pos_of_dvd_of_pos hd hM
  have b := Nat.pos_of_dvd_of_pos hu hM
  rw [geometry a b hM hd hu,overlap,← mul_sub,abs_mul,Nat.abs_cast,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have p := H m hm a M hM hd i (mem_range.mp hi)
  have q := H k hk b M hM hu j (mem_range.mp hj)
  have w : 0 ≤ weight M m k i j := by unfold weight hit; split_ifs <;> positivity
  rw [← mul_sub_one,abs_mul,abs_of_nonneg w,mul_comm (3*ε)]
  apply mul_le_mul_of_nonneg_left _ w
  have t : |ratio f M m i| ≤ 2 := abs_le.mpr
    ⟨by linarith [(abs_le.mp p).1],by linarith [(abs_le.mp p).2]⟩
  have y := mul_le_mul t q (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at y
  exact abs_le.mpr ⟨by linarith [(abs_le.mp y).1,(abs_le.mp p).1],
    by linarith [(abs_le.mp y).2,(abs_le.mp p).2]⟩

end OracleCount.RegularSecond.AIC.LogScore
