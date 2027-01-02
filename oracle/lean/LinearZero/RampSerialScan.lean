module

public import LinearZero.RampSerialTotal

/-! # Elementary division and square roots in every independently decoded prefix -/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace LinearZero.GridPath.Meter.Serial
open Adaptive FreeCuts GapIntegral
open Scan.Q
open Scan.Q.Bits (State Start starts visits initial radicand common)

variable {n b i D : ℕ} {Y : Fin n → ℚ} {s : Start} {t : State}

private theorem floor_div (a : ℚ) : ⌊a⌋₊ = a.num.toNat / a.den := by
  by_cases h : 0 ≤ a
  · rw [← Rat.natFloor_natCast_div_natCast,← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr h),Rat.num_div_den]
  have hn : a.num < 0 := lt_of_not_ge (fun e => h (Rat.num_nonneg.mp e))
  rw [Nat.floor_of_nonpos (le_of_not_ge h),Int.toNat_of_nonpos hn.le,Nat.zero_div]

def scanRoot (w : ℕ) (a : ℚ) :=
  ratioRoot w (pack w a.num.toNat) (pack w a.den)

theorem trial_root (hn : 0 < n) (h : Query Y D) (hs : s ∈ starts Y)
    (ht : t ∈ Scan.Q.Bits.visits Y s) (hi : i ≤ t.j) (b : ℕ) :
    let a := radicand n t.U (share n i t.j)
    let r := scanRoot (word n b (common Y).size) a
    val r.out = Nat.sqrt ⌊a⌋₊ ∧ r.units ≤ 90*(word n b (common Y).size)^3 := by
  intro a r
  have hx := fun i => Set.Ioo_subset_Icc_self (h.inside i)
  have hg := Scan.Q.Bits.scan_bits_shared hn hx (Scan.Q.Bits.common_pos Y)
    (fun j => Finset.dvd_lcm (Finset.mem_univ j)) hs ht hi
  have ha := hg.2.2 _ (Finset.mem_insert_self ..) a (by
    simp [Scan.Q.Bits.operands,a])
  have hw := (word_bounds n b (common Y).size).1
  have hw' : Scan.Q.Bits.bits n (common Y).size ≤ word n b (common Y).size := by omega
  have hu : a.num.toNat < 2^(word n b (common Y).size) :=
    lt_of_le_of_lt (by omega : a.num.toNat ≤ a.num.natAbs) (Nat.size_le.mp (ha.1.trans hw'))
  have hv := Nat.size_le.mp (ha.2.trans hw')
  obtain ⟨he,hc⟩ := ratio_spec ((val_pack hu).trans_lt hu) ((val_pack hv).trans_lt hv)
    (a.den_pos.trans_eq (val_pack hv).symm)
  rw [val_pack hu,val_pack hv,← floor_div] at he
  exact ⟨he,hc⟩

/-- Allow every possible trial and repeat the chosen one for the update. -/
def stateCost (n w : ℕ) (t : State) :=
  2 * ∑ i ∈ Finset.range (t.j+1), (scanRoot w (radicand n t.U (share n i t.j))).units

def scanCost (b : ℕ) (Y : Fin n → ℚ) :=
  ∑ s ∈ starts Y, ((Scan.Q.Bits.visits Y s).map (stateCost n (word n b (common Y).size))).sum

theorem scan_le (hn : 0 < n) (h : Query Y D) (b : ℕ) :
    scanCost b Y ≤ (starts Y).card * (n*(2*((n+1)*(90*(word n b (common Y).size)^3)))) := by
  refine (Finset.sum_le_card_nsmul _ _ (n*(2*((n+1)*(90*(word n b (common Y).size)^3)))) ?_).trans_eq (smul_eq_mul ..)
  intro s hs
  let W := word n b (common Y).size
  have hl : (Scan.Q.Bits.visits Y s).length ≤ n := by
    have he := congrArg List.length (Scan.Q.Bits.trace_decode Y s.2.2 (initial n s))
    rw [List.length_map,decode_length] at he
    exact he.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_product.mp hs).2).2))
  apply (List.sum_le_length_nsmul _ (2*((n+1)*(90*W^3))) ?_).trans
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hl
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,hv⟩ := Scan.Q.Bits.visit_valid hn (fun i => Set.Ioo_subset_Icc_self (h.inside i)) hs ht
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_card_nsmul _ _ (90*W^3) (fun i hi =>
    (trial_root hn h hs ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) b).2)).trans
  rw [Finset.card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hv.count)

def scanConstant := 2*865*2*90*300^3

theorem scan_price (hn : 0 < n) : PriceBound (scanCost (n := n)) scanConstant 12 := by
  intro b Y D h
  let A := n+b+D.size+1
  have ha : n+1 ≤ A := by unfold A; omega
  have hn' : n ≤ A := by omega
  have hc : 2*n+1 ≤ 2*A := by omega
  have hg : 864*n^2+1 ≤ 865*A^2 := by
    have h1 : 1 ≤ A^2 := one_le_pow₀ (by omega)
    have := Nat.pow_le_pow_left hn' 2
    omega
  have hw : word n b (common Y).size ≤ 300*A^2 := by
    apply (word_le ..).trans
    have := Nat.size_le_size h.common_le
    unfold A
    gcongr
  have hs := start_count Y
  apply (scan_le hn h b).trans
  calc
    _ ≤ ((2*A)*((865*A^2)*A))*(A*(2*(A*(90*(300*A^2)^3)))) := by
      have hstart : (starts Y).card ≤ (2*A)*((865*A^2)*A) := hs.trans (by gcongr)
      gcongr
    _ = scanConstant*A^12 := by unfold scanConstant; ring

theorem expected_scan (hn : 0 < n) {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, totalPrice (solver (generate hn)) scanCost X ∂sampleLaw p n) ≤
      ENNReal.ofReal ((factor n scanConstant 12:ℝ) * (base n + 1 + (J:ℝ))^12 *
        (1+J+moment 12)) :=
  expected_price hn (solver_sound hn) hp hM hden hJ (scan_price hn)

end LinearZero.GridPath.Meter.Serial
