import CountCurve.HalvesExists

/-! # Errors of the bin masses against the cells

All errors inside a bin are at most the sum of the cell bounds over the cells that meet the bin.
Few long bins meet one cell, so a few bins collect little noise. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {k m n : ℕ} {c : Fin (k+1) → ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ}

/-- Bins of length at least d that meet [a,b] are few. -/
theorem meet_card (hc : BinNumber.Cuts c) {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hd : 0 ≤ d) (S : Finset (Fin k)) (hS : ∀ i ∈ S, d ≤ c i.succ - c i.castSucc ∧
      c i.castSucc ≤ b ∧ a ≤ c i.succ) : (S.card:ℝ)*d ≤ b - a + 2*d := by
  let A := max 0 (a-d)
  let B := min 1 (b+d)
  have hA : A ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hB : B ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
  have hAB : A ≤ B := max_le (hB.1) (le_min (by linarith) (by linarith))
  have h := sum_clamp hc id hA hB
  simp only [id] at h
  have h1 : B - A ≤ b - a + 2*d := by
    have : B ≤ b+d := min_le_right _ _
    have : a-d ≤ A := le_max_right _ _
    linarith
  have h0 : ∀ i : Fin k, 0 ≤ clamp (c i.castSucc) (c i.succ) B - clamp (c i.castSucc) (c i.succ) A :=
    fun i => sub_nonneg.mpr (clamp_mono _ _ hAB)
  refine le_trans ?_ h1
  rw [← h, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum S _ d fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => h0 i)
  obtain ⟨h2, h3, h4⟩ := hS i hi
  have m0 := (hc.mem i.castSucc).1
  have m1 := (hc.mem i.succ).2
  have b1 : min (c i.succ) (b+d) ≤ clamp (c i.castSucc) (c i.succ) B := by
    refine le_max_of_le_right (le_min (min_le_left _ _) ?_)
    exact le_min ((min_le_left _ _).trans m1) (min_le_right _ _)
  have b2 : clamp (c i.castSucc) (c i.succ) A ≤ max (c i.castSucc) (a-d) :=
    max_le (le_max_left _ _) ((min_le_right _ _).trans
      (max_le (m0.trans (le_max_left _ _)) (le_max_right _ _)))
  have b3 : d + max (c i.castSucc) (a-d) ≤ min (c i.succ) (b+d) := by
    rw [← sub_nonneg]
    rcases max_cases (c i.castSucc) (a-d) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases min_cases (c i.succ) (b+d) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith
  linarith

/-- The cells of length 1/m that meet a bin. -/
def meets (c : Fin (k+1) → ℝ) (m : ℕ) (i : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun j => (j:ℝ)*(1/m) ≤ c i.succ ∧ c i.castSucc ≤ ((j:ℝ)+1)*(1/m)

/-- The sum of the cell bounds over the cells that meet a bin. -/
def reach (c : Fin (k+1) → ℝ) (m : ℕ) (M : ℕ → ℝ) (i : Fin k) : ℝ := ∑ j ∈ meets c m i, M j

theorem even_ends (m : ℕ) (j : Fin m) : evenCuts m j.castSucc = (j:ℝ)*(1/m) ∧
    evenCuts m j.succ = ((j:ℝ)+1)*(1/m) := by
  unfold evenCuts
  rw [Fin.val_succ, Fin.val_castSucc]; push_cast; constructor <;> ring

theorem reach_bound (hm : 0 < m) (hc : BinNumber.Cuts c) {M : ℕ → ℝ}
    (hM : CellBound f X m (1/m) M) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (c i.castSucc) (c i.succ)) :
    |massErr f X (c i.castSucc) t| ≤ reach c m M i := by
  have hE := evenCuts_cuts hm
  have m0 := hc.mem i.castSucc
  have m1 := hc.mem i.succ
  have t01 : t ∈ Icc (0:ℝ) 1 := ⟨m0.1.trans ht.1, ht.2.trans m1.2⟩
  let G := fun x => massErr f X 0 x
  have add : ∀ a b, 0 ≤ a → a ≤ b → G b - G a = massErr f X a b := fun a b ha hab => by
    have := massErr_add f X ha hab
    simp only [G]; linarith
  have h := sum_clamp hE G m0 t01
  rw [add _ _ m0.1 ht.1] at h
  rw [← h]
  unfold reach
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_subset (Finset.subset_univ (meets c m i))]
  · refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨e1, e2⟩ := even_ends m j
    have hle := (hE.lt j).le
    have c1 := clamp_mem hle (c i.castSucc)
    have c2 := clamp_mem hle t
    have c3 := clamp_mono (evenCuts m j.castSucc) (evenCuts m j.succ) ht.1
    have c0 : 0 ≤ evenCuts m j.castSucc := (hE.mem _).1
    rw [add _ _ (c0.trans c1.1) c3]
    refine hM j j.isLt _ _ ?_ c3 ?_
    · rw [← e1]; exact c1.1
    · rw [← e2]; exact c2.2
  · intro j _ hj
    obtain ⟨e1, e2⟩ := even_ends m j
    have hle := (hE.lt j).le
    simp only [meets, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
    rw [← e1, ← e2] at hj
    rw [abs_eq_zero, sub_eq_zero]
    congr 1
    rcases hj with h | h
    · rw [clamp_left (ht.2.trans h.le), clamp_left ((ht.1.trans ht.2).trans h.le)]
    · rw [clamp_right hle h.le, clamp_right hle (h.le.trans ht.1)]

theorem meets_card (hm : 0 < m) (hc : BinNumber.Cuts c) (i : Fin k) :
    ((meets c m i).card:ℝ)*(1/m) ≤ c i.succ - c i.castSucc + 2*(1/m) := by
  refine meet_card (evenCuts_cuts hm) (hc.mem _).1 (hc.lt i).le (hc.mem _).2 (by positivity) _
    fun j hj => ?_
  have := (Finset.mem_filter.mp hj).2
  obtain ⟨e1, e2⟩ := even_ends m j
  rw [evenCuts_len hm, e1, e2]
  exact ⟨le_rfl, this⟩

theorem reach_sq {M : ℕ → ℝ} (i : Fin k) :
    reach c m M i^2 ≤ ((meets c m i).card:ℝ)*∑ j ∈ meets c m i, M j^2 := by
  exact sq_sum_le_card_mul_sum_sq

/-- Exchanging the sums over bins and cells. -/
theorem meets_swap (hm : 0 < m) (hc : BinNumber.Cuts c) {d : ℝ} (hd : 0 < d) (S : Finset (Fin k))
    (hS : ∀ i ∈ S, d ≤ c i.succ - c i.castSucc) {F : ℕ → ℝ} (hF : ∀ j, 0 ≤ F j) :
    ∑ i ∈ S, ∑ j ∈ meets c m i, F j ≤ (1/m/d + 2)*∑ j ∈ Finset.range m, F j := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hE := evenCuts_cuts hm
  have e : ∀ i ∈ S, ∑ j ∈ meets c m i, F j =
      ∑ j : Fin m, if j ∈ meets c m i then F j else 0 := fun i _ => by simp
  rw [Finset.sum_congr rfl e, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF j)
  obtain ⟨e1, e2⟩ := even_ends m j
  have h := meet_card hc (hE.mem j.castSucc).1 (hE.lt j).le (hE.mem j.succ).2 hd.le
    (S.filter fun i => j ∈ meets c m i) fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      have h3 := (Finset.mem_filter.mp h2).2
      rw [e1, e2]
      exact ⟨hS i h1, h3.2, h3.1⟩
  rw [evenCuts_len hm] at h
  rw [show 1/(m:ℝ)/d + 2 = (1/m + 2*d)/d by field_simp, le_div_iff₀ hd]
  exact h

/-- The noise that k bins of width at least w collect, with cells of length 1/m. -/
theorem reach_total (hm : 0 < m) {w : ℝ} (hw : 0 < w) (hwm : w ≤ 1/m) (hc : WideCuts w c)
    {M : ℕ → ℝ} {q : ℝ} (hq : 0 < q) :
    ∑ i, reach c m M i^2/(c i.succ - c i.castSucc) ≤
      9*m*(∑ j ∈ Finset.range m, M j^2) +
        3/w*(3*k*q + (3*(1/m/w))/(4*q)*∑ j ∈ Finset.range m, M j^4) := by
  classical
  have hC := hc.cuts hw
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : (0:ℝ) < 1/m := by positivity
  let L := Finset.univ.filter fun i : Fin k => 1/(m:ℝ) ≤ c i.succ - c i.castSucc
  have hlen : ∀ i : Fin k, 0 < c i.succ - c i.castSucc := fun i => sub_pos.mpr (hC.lt i)
  have s0 : ∀ i, 0 ≤ ∑ j ∈ meets c m i, M j^2 := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have long : ∑ i ∈ L, reach c m M i^2/(c i.succ - c i.castSucc) ≤
      9*m*(∑ j ∈ Finset.range m, M j^2) := by
    have h1 : ∀ i ∈ L, reach c m M i^2/(c i.succ - c i.castSucc) ≤
        3*m*∑ j ∈ meets c m i, M j^2 := fun i hi => by
      have hl := (Finset.mem_filter.mp hi).2
      rw [div_le_iff₀ (hlen i)]
      refine reach_sq i |>.trans ?_
      have h2 := meets_card hm hC i
      have h3 : ((meets c m i).card:ℝ) ≤ 3*m*(c i.succ - c i.castSucc) := by
        rw [mul_one_div, div_le_iff₀ hm'] at h2
        have : 1 ≤ (c i.succ - c i.castSucc)*m := by rwa [div_le_iff₀ hm'] at hl
        have e : (c i.succ - c i.castSucc + 2*(1/m))*m = (c i.succ - c i.castSucc)*m + 2 := by
          field_simp
        rw [e] at h2; linarith
      calc _ ≤ 3*m*(c i.succ - c i.castSucc)*∑ j ∈ meets c m i, M j^2 :=
            mul_le_mul_of_nonneg_right h3 (s0 i)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 := meets_swap hm hC hr L (fun i hi => (Finset.mem_filter.mp hi).2)
      (F := fun j => M j^2) fun _ => sq_nonneg _
    rw [div_self hr.ne'] at h2
    calc _ ≤ 3*m*((1+2)*∑ j ∈ Finset.range m, M j^2) := by gcongr
      _ = _ := by ring
  have short : ∑ i ∈ Lᶜ, reach c m M i^2/(c i.succ - c i.castSucc) ≤
      3/w*(3*k*q + (3*(1/m/w))/(4*q)*∑ j ∈ Finset.range m, M j^4) := by
    have h1 : ∀ i ∈ Lᶜ, reach c m M i^2/(c i.succ - c i.castSucc) ≤
        3/w*(3*q + 1/(4*q)*∑ j ∈ meets c m i, M j^4) := fun i hi => by
      have hl : c i.succ - c i.castSucc < 1/m := by
        simpa [L] using hi
      have h2 := meets_card hm hC i
      have h3 : ((meets c m i).card:ℝ) ≤ 3 := by
        refine le_of_mul_le_mul_right ?_ hr
        linarith
      have h4 : ∑ j ∈ meets c m i, M j^2 ≤ 3*q + 1/(4*q)*∑ j ∈ meets c m i, M j^4 := by
        have : ∀ j ∈ meets c m i, M j^2 ≤ q + 1/(4*q)*M j^4 := fun j _ => by
          have e : q + 1/(4*q)*M j^4 - M j^2 = (2*q - M j^2)^2/(4*q) := by field_simp; ring
          have : 0 ≤ (2*q - M j^2)^2/(4*q) := by positivity
          linarith
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right h3 hq.le
        linarith
      calc _ ≤ reach c m M i^2/w := div_le_div_of_nonneg_left (sq_nonneg _) hw (hc.wide i)
        _ ≤ (3*∑ j ∈ meets c m i, M j^2)/w := by
            gcongr
            exact (reach_sq i).trans (mul_le_mul_of_nonneg_right h3 (s0 i))
        _ ≤ (3*(3*q + 1/(4*q)*∑ j ∈ meets c m i, M j^4))/w := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    have h7 : ∑ i ∈ Lᶜ, 3/w*(3*q + 1/(4*q)*∑ j ∈ meets c m i, M j^4) =
        3/w*((Lᶜ.card:ℝ)*(3*q) + 1/(4*q)*∑ i ∈ Lᶜ, ∑ j ∈ meets c m i, M j^4) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum (s := Lᶜ)]
    rw [h7]
    have h2 := meets_swap hm hC hw Lᶜ (fun i _ => hc.wide i) (F := fun j => M j^4)
      fun _ => by positivity
    have h3 : ((Lᶜ.card:ℕ):ℝ) ≤ k := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have h4 : 1 ≤ 1/m/w := by rwa [le_div_iff₀ hw, one_mul]
    have h5 : 0 ≤ ∑ j ∈ Finset.range m, M j^4 := Finset.sum_nonneg fun _ _ => by positivity
    have h6 : ∑ i ∈ Lᶜ, ∑ j ∈ meets c m i, M j^4 ≤ 3*(1/m/w)*∑ j ∈ Finset.range m, M j^4 :=
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) h5)
    calc _ ≤ 3/w*(k*(3*q) + 1/(4*q)*(3*(1/m/w)*∑ j ∈ Finset.range m, M j^4)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h3 (by positivity))
            (mul_le_mul_of_nonneg_left h6 (by positivity))) (by positivity)
      _ = _ := by ring
  rw [← Finset.sum_add_sum_compl L]
  exact add_le_add long short

end OracleCount.CountCurve
