module

public import SharpCount.TwoChains

/-! # Tube mass on a good window

`Window` collects the conditions on the path. `window_tube` says that two nearly optimal partitions
with nearly equal mean slopes on the cells have nearly the same tube mass on a good window. -/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- Conditions on the path for the window of 2n cells of H mesh points that starts at y: linear
growth at the ends and at the middle, a large second difference, and a small modulus of
continuity. -/
structure Window (δ : ℝ) (W : ℕ → ℝ) (m y H n : ℕ) (Y σ : ℝ) : Prop where
  left : Grow δ W m y Y
  mid : Grow δ W m (y+n*H) Y
  right : Grow δ W m (y+2*n*H) Y
  bent : 4*(148*(1+Y)^2) + 1 < |W y - 2*W (y+n*H) + W (y+2*n*H)|
  smooth : ∀ k, k+1 < 2*n → ∀ j j', y+k*H < j → j < y+(k+2)*H → y+k*H < j' →
    j' < y+(k+2)*H → |W j - W j'| ≤ σ

/-- Bound for the energy on a window of length at most K. -/
def energyBound (Y K : ℝ) : ℝ :=
  (2*Y*(1 + (K + 144*(1+Y))))^2 + (K + 144*(1+Y))^3/12 + 1

theorem energyBound_nonneg {Y K : ℝ} (hY : 0 ≤ Y) (hK : 0 ≤ K) : 0 ≤ energyBound Y K := by
  unfold energyBound; positivity

variable {δ a : ℝ} {W : ℕ → ℝ} {π π' : Finset ℕ} {p q m y H n k x : ℕ} {Y σ K z s : ℝ}

/-- The interpolation is close to the path at a point of linear growth. -/
theorem base_close (hg : Grow δ W m x Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y)
    (hp : p ∈ π) (hq : q ∈ π) (hqm : q ≤ m) (h1 : p ≤ x) (h2 : x < q)
    (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + 1) :
    |W x - Itp δ W π x| ≤ 148*(1+Y)^2 := by
  have a1 := lo_le π x
  have a2 := lt_hi hq h2
  have a3 := hi_le hq h2
  have h3 := short_bin hg hδ hδ1 hY (u := 0) (by simp) hp hq hqm hex h1 h2 le_rfl (by omega)
  have hb (v : ℕ) (hv : lo π x ≤ v) (hv' : v ≤ hi π x) :
      |W v - W x| ≤ Y * (2 + wid δ (lo π x) (hi π x)) :=
    hg.bin hδ hY (u := 0) (by simp) (by omega) a2.le (a3.trans hqm) hv hv'
  have h4 := itp_near hδ (a1.trans_lt a2) a1 a2.le (hb _ le_rfl (by omega))
    (hb _ (by omega) le_rfl)
  rw [abs_sub_comm]
  refine h4.trans ?_
  calc _ ≤ Y * (2 + 72*(1+Y)) := by gcongr
    _ ≤ _ := by nlinarith

/-- The energy of a nearly optimal partition on the window. -/
theorem window_energy (hg : Grow δ W m y Y) (hg' : Grow δ W m (y+2*n*H) Y) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hY : 0 ≤ Y) (hp : p ∈ π) (hq : q ∈ π) (hqm : q ≤ m) (h1 : p ≤ y)
    (h2 : y+2*n*H < q) (hK1 : 1 ≤ wid δ y (y+2*n*H)) (hK : wid δ y (y+2*n*H) ≤ K)
    (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + 1) :
    ∑ x ∈ Finset.Ico y (y+2*n*H), δ * Slp δ W π x ^ 2 ≤ energyBound Y K := by
  have s1 := short_bin hg hδ hδ1 hY (u := 0) (by simp) hp hq hqm hex h1 (by omega) le_rfl
    (by omega)
  have s2 := short_bin hg' hδ hδ1 hY (u := 0) (by simp) hp hq hqm hex (by omega) h2 le_rfl
    (by omega)
  have hyq : y < q := by omega
  have hP := lo_mem hp h1
  have hQ := hi_mem hq h2
  have a1 := lo_le π y
  have a2 := lt_hi hq h2
  have a3 := hi_le hq h2
  have a4 := le_lo hp h1
  have b1 := lt_hi hq hyq
  have b2 := lo_le π (y+2*n*H)
  set P := lo π y
  set Q := hi π (y+2*n*H)
  have w1 : wid δ P y ≤ 72*(1+Y) := (wid_le hδ le_rfl b1.le).trans s1
  have w2 : wid δ (y+2*n*H) Q ≤ 72*(1+Y) := (wid_le hδ b2 le_rfl).trans s2
  have w3 := wid_add δ P y Q
  have w4 := wid_add δ y (y+2*n*H) Q
  have w5 : 1 ≤ wid δ P Q := hK1.trans (wid_le hδ a1 a2.le)
  have hB : |W Q - W P| ≤ 2*Y*(1 + (K + 144*(1+Y))) := by
    have h3 := hg Q (a3.trans hqm)
    have h4 := hg P (by omega)
    have c1 : |(Q:ℝ) - y| * δ = wid δ y Q := by
      rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 (by omega)))]; rfl
    have c2 : |(P:ℝ) - y| * δ = wid δ P y := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 a1))]; rfl
    rw [c1] at h3
    rw [c2] at h4
    have h5 : |W Q - W P| ≤ |W Q - W y| + |W P - W y| := by
      rw [show W Q - W P = (W Q - W y) - (W P - W y) by ring]; exact abs_sub _ _
    have h6 : Y*(1 + wid δ y Q) ≤ Y*(1 + (K + 144*(1+Y))) := by gcongr; linarith
    have h7 : Y*(1 + wid δ P y) ≤ Y*(1 + (K + 144*(1+Y))) := by gcongr; linarith
    linarith
  have he := energy_bound hδ (by omega) (local_excess hp hq hP hQ a4 (by omega) a3 hex) hB one_pos
    w5 (show wid δ P Q ≤ K + 144*(1+Y) by linarith)
  rw [div_one] at he
  exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico a1 a2.le)
    fun _ _ _ => by positivity).trans (energy_le hδ π P Q)).trans he

/-- A knot of π' inside a bin of π is close to an end. -/
theorem cross_knot (hδ : 0 < δ) (hp : p ∈ π) (hq : q ∈ π) (h1 : p ≤ x) (h2 : x < q)
    (hz : 0 ≤ z) (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + z) (hk : k ∈ π')
    (k1 : lo π x < k) (k2 : k < hi π x) (hw : wid δ (lo π x) (hi π x) ≤ K)
    (hs : |Itp δ W π k - Itp δ W π' k| ≤ s) :
    wid δ (lo π x) k * wid δ k (hi π x) ≤ √(4*z*K + 4*s^2) := by
  have a1 := lo_le π x
  have a2 := lt_hi hq h2
  have h3 := local_excess hp hq (lo_mem hp h1) (hi_mem hq h2) (le_lo hp h1) (by omega)
    (hi_le hq h2) hex
  rw [tot_at hp hq h1 h2] at h3
  have hb : lo π k = lo π x ∧ hi π k = hi π x :=
    ⟨lo_eq (lo_mem hp h1) k1.le k2 fun j hj h => not_lt.1 fun h' => no_knot hj h h',
      hi_eq (hi_mem hq h2) k1.le k2 fun j hj h => not_lt.1 fun h' => no_knot hj h h'⟩
  have h4 : |W k - itp δ W (lo π x) (hi π x) k| ≤ s := by
    rw [Itp_knot δ W hk, Itp, hb.1, hb.2, abs_sub_comm] at hs
    exact hs
  refine Real.le_sqrt_of_sq_le ((inner_knot hδ k1 k2 h3 hz h4).trans ?_)
  gcongr

/-- Tube masses of one cell whose bins lie in the window. -/
theorem cell_tube (ha : 0 < a) (hδ : 0 < δ) (hp : p ∈ π) (hq : q ∈ π) (hp' : p ∈ π')
    (hq' : q ∈ π') (h1 : p ≤ x) (h2 : x < q) (hz : 0 ≤ z)
    (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + z)
    (hex' : tot (cst δ W) π' p q ≤ best (cst δ W) p q + z)
    (hs : ∀ j, min (lo π x) (lo π' x) ≤ j → j ≤ max (hi π x) (hi π' x) →
      |Itp δ W π j - Itp δ W π' j| ≤ s)
    (hw : wid δ (lo π x) (hi π x) ≤ K) (hw' : wid δ (lo π' x) (hi π' x) ≤ K) :
    |tub a δ W (lo π x) (hi π x) x - tub a δ W (lo π' x) (hi π' x) x| ≤
      δ * ((s + √(4*z*K + 4*s^2))/a^2) := by
  have a1 := lo_le π x
  have a2 := lt_hi hq h2
  have a1' := lo_le π' x
  have a2' := lt_hi hq' h2
  set ζ := √(4*z*K + 4*s^2)
  have hζ : 0 ≤ ζ := Real.sqrt_nonneg _
  have hs' : ∀ j, min (lo π x) (lo π' x) ≤ j → j ≤ max (hi π x) (hi π' x) →
      |Itp δ W π' j - Itp δ W π j| ≤ s := fun j h3 h4 => by rw [abs_sub_comm]; exact hs j h3 h4
  have hI := hs x (min_le_of_left_le a1) (le_max_of_le_left a2.le)
  have e (i j : ℕ) : wid δ i j = j*δ - i*δ := by unfold wid; ring
  have cast {i j : ℕ} (h : (i:ℝ)*δ ≤ j*δ) : i ≤ j := Nat.cast_le.1 (le_of_mul_le_mul_right h hδ)
  have hb : |wid δ (lo π x) x * wid δ x (hi π x)/2 -
      wid δ (lo π' x) x * wid δ x (hi π' x)/2| ≤ ζ := by
    simp only [e]
    refine bump_close hζ (by gcongr) (by gcongr) (by gcongr) (by gcongr) (fun h => ?_)
      (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · rcases (cast h).eq_or_lt with h3 | h3
      · rw [h3]; simpa using hζ
      · have := cross_knot hδ hp hq h1 h2 hz hex (lo_mem hp' h1) h3 (by omega) hw
          (hs _ (by omega) (by omega))
        simpa only [e] using this
    · rcases (cast h).eq_or_lt with h3 | h3
      · rw [h3]; simpa using hζ
      · have := cross_knot hδ hp hq h1 h2 hz hex (hi_mem hq' h2) (by omega) h3 hw
          (hs _ (by omega) (by omega))
        simpa only [e] using this
    · rcases (cast h).eq_or_lt with h3 | h3
      · rw [h3]; simpa using hζ
      · have := cross_knot hδ hp' hq' h1 h2 hz hex' (lo_mem hp h1) h3 (by omega) hw'
          (hs' _ (by omega) (by omega))
        simpa only [e] using this
    · rcases (cast h).eq_or_lt with h3 | h3
      · rw [h3]; simpa using hζ
      · have := cross_knot hδ hp' hq' h1 h2 hz hex' (hi_mem hq h2) (by omega) h3 hw'
          (hs' _ (by omega) (by omega))
        simpa only [e] using this
  unfold tub
  rw [← mul_sub, abs_mul, abs_of_pos hδ]
  refine mul_le_mul_of_nonneg_left ((tri_lip ha _ _).trans ?_) hδ.le
  gcongr
  have h3 := abs_sub (Itp δ W π' x - Itp δ W π x) (wid δ (lo π x) x * wid δ x (hi π x)/2 -
      wid δ (lo π' x) x * wid δ x (hi π' x)/2)
  rw [abs_sub_comm] at hI
  refine le_trans (le_of_eq ?_) (h3.trans (add_le_add hI hb))
  unfold Itp
  congr 1; ring

/-- **Two nearly optimal partitions on a good window** have nearly the same tube mass. -/
theorem window_tube (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y) (hH : 0 < H)
    (hW : Window δ W m y H n Y σ) (hp : p ∈ π) (hq : q ∈ π) (hp' : p ∈ π') (hq' : q ∈ π')
    (hqm : q ≤ m) (h1 : p ≤ y) (h2 : y+2*n*H < q) (hK1 : 1 ≤ wid δ y (y+2*n*H))
    (hK : wid δ y (y+2*n*H) ≤ K) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + z)
    (hex' : tot (cst δ W) π' p q ≤ best (cst δ W) p q + z) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : 2*n^2*ρ ≤ 1) (hm : ∀ k < 2*n, |Mean δ W π y H k - Mean δ W π' y H k| ≤ ρ)
    (hs : σ + 4*n*ρ + 6*√(H*δ*energyBound Y K) ≤ s) :
    |tot (tub a δ W) π y (y+2*n*H) - tot (tub a δ W) π' y (y+2*n*H)| ≤
      K * ((s + √(4*z*K + 4*s^2))/a^2) + 288*(1+Y)/a := by
  have hx1 : tot (cst δ W) π p q ≤ best (cst δ W) p q + 1 := by linarith
  have hx1' : tot (cst δ W) π' p q ≤ best (cst δ W) p q + 1 := by linarith
  have E1 := window_energy hW.left hW.right hδ hδ1 hY hp hq hqm h1 h2 hK1 hK hx1
  have E2 := window_energy hW.left hW.right hδ hδ1 hY hp' hq' hqm h1 h2 hK1 hK hx1'
  have hmid : y+n*H ≤ y+2*n*H := by gcongr; omega
  have hB : ∀ x, x = y ∨ x = y+n*H ∨ x = y+2*n*H → |W x - Itp δ W π x| ≤ 148*(1+Y)^2 := by
    rintro x (rfl | rfl | rfl)
    · exact base_close hW.left hδ hδ1 hY hp hq hqm h1 (by omega) hx1
    · exact base_close hW.mid hδ hδ1 hY hp hq hqm (by omega) (by omega) hx1
    · exact base_close hW.right hδ hδ1 hY hp hq hqm (by omega) h2 hx1
  have hI : ∀ x, y ≤ x → x ≤ y+2*n*H → |Itp δ W π x - Itp δ W π' x| ≤ s := fun x h3 h4 =>
    (itp_close hδ hH hq hq' h2.le hρ0 hρ hm hB hW.bent E1 E2 hW.smooth h3 h4).trans hs
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hI y le_rfl (by omega))
  set c := (s + √(4*z*K + 4*s^2))/a^2
  have hc : 0 ≤ c := by positivity
  -- ends of the window
  have S (ρ' : Finset ℕ) (hr : p ∈ ρ') (hr' : q ∈ ρ')
      (hx : tot (cst δ W) ρ' p q ≤ best (cst δ W) p q + 1) :
      wid δ y (hi ρ' y) ≤ 72*(1+Y) ∧ wid δ (lo ρ' (y+2*n*H)) (y+2*n*H) ≤ 72*(1+Y) := by
    have hyq : y < q := by omega
    exact ⟨(wid_le hδ (lo_le ρ' y) le_rfl).trans (short_bin hW.left hδ hδ1 hY (u := 0) (by simp)
        hr hr' hqm hx h1 hyq le_rfl (by omega)),
      (wid_le hδ le_rfl (lt_hi hr' h2).le).trans (short_bin hW.right hδ hδ1 hY (u := 0) (by simp)
        hr hr' hqm hx (by omega) h2 le_rfl (by omega))⟩
  let bad (ρ' : Finset ℕ) (x : ℕ) : ℝ :=
    (if x < hi ρ' y then δ*(1/a) else 0) + if lo ρ' (y+2*n*H) ≤ x then δ*(1/a) else 0
  have bad0 (ρ' : Finset ℕ) (x : ℕ) : 0 ≤ bad ρ' x := by
    unfold bad; positivity
  have badsum (ρ' : Finset ℕ) (hr : p ∈ ρ') (hr' : q ∈ ρ')
      (hx : tot (cst δ W) ρ' p q ≤ best (cst δ W) p q + 1) :
      ∑ x ∈ Finset.Ico y (y+2*n*H), bad ρ' x ≤ 144*(1+Y)/a := by
    obtain ⟨w1, w2⟩ := S ρ' hr hr' hx
    have a1 := lt_hi hr' (show y < q by omega)
    have a2 := lo_le ρ' (y+2*n*H)
    unfold bad
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have b1 : ∑ x ∈ (Finset.Ico y (y+2*n*H)).filter (· < hi ρ' y), δ*(1/a) ≤
        wid δ y (hi ρ' y) * (1/a) := by
      rw [← sum_const_cells a1.le]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢; omega
    have b2 : ∑ x ∈ (Finset.Ico y (y+2*n*H)).filter (lo ρ' (y+2*n*H) ≤ ·), δ*(1/a) ≤
        wid δ (lo ρ' (y+2*n*H)) (y+2*n*H) * (1/a) := by
      rw [← sum_const_cells a2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢; omega
    have b3 : 0 ≤ 1/a := by positivity
    calc _ ≤ 72*(1+Y)*(1/a) + 72*(1+Y)*(1/a) := by
          refine add_le_add (b1.trans ?_) (b2.trans ?_) <;> gcongr
      _ = _ := by ring
  have cell : ∀ x ∈ Finset.Ico y (y+2*n*H), |tub a δ W (lo π x) (hi π x) x -
      tub a δ W (lo π' x) (hi π' x) x| ≤ δ*c + (bad π x + bad π' x) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    by_cases hin : (y ≤ lo π x ∧ hi π x ≤ y+2*n*H) ∧ (y ≤ lo π' x ∧ hi π' x ≤ y+2*n*H)
    · have h3 := cell_tube ha hδ hp hq hp' hq' (by omega) (by omega) hz hex hex' (s := s) (K := K)
        (fun j h3 h4 => hI j (by omega) (by omega))
        ((wid_le hδ hin.1.1 hin.1.2).trans hK) ((wid_le hδ hin.2.1 hin.2.2).trans hK)
      linarith [bad0 π x, bad0 π' x]
    · have h3 : |tub a δ W (lo π x) (hi π x) x - tub a δ W (lo π' x) (hi π' x) x| ≤ δ*(1/a) := by
        rw [abs_le]
        constructor <;> linarith [tub_nonneg (W := W) (i := lo π x) (j := hi π x) (x := x) ha hδ,
          tub_nonneg (W := W) (i := lo π' x) (j := hi π' x) (x := x) ha hδ,
          tub_le (W := W) (i := lo π x) (j := hi π x) (x := x) ha hδ,
          tub_le (W := W) (i := lo π' x) (j := hi π' x) (x := x) ha hδ]
      have h4 (ρ' : Finset ℕ) (hr : p ∈ ρ') (hr' : q ∈ ρ')
          (h : ¬ (y ≤ lo ρ' x ∧ hi ρ' x ≤ y+2*n*H)) : δ*(1/a) ≤ bad ρ' x := by
        have hpos : 0 ≤ δ*(1/a) := by positivity
        unfold bad
        by_cases h5 : x < hi ρ' y
        · rw [ite_eq_left h5]
          have : 0 ≤ if lo ρ' (y+2*n*H) ≤ x then δ*(1/a) else 0 := by positivity
          linarith
        · have h6 : lo ρ' (y+2*n*H) ≤ x := by
            by_contra h7
            refine h ⟨(lt_hi hr' (by omega)).le.trans (le_lo (hi_mem hr' (by omega))
              (not_lt.1 h5)), (hi_le (lo_mem hr (by omega)) (not_le.1 h7)).trans (lo_le _ _)⟩
          rw [ite_eq_left h6]
          have : 0 ≤ if x < hi ρ' y then δ*(1/a) else 0 := by positivity
          linarith
      have h5 : 0 ≤ δ*c := by positivity
      rcases not_and_or.1 hin with h6 | h6
      · linarith [h4 π hp hq h6, bad0 π' x]
      · linarith [h4 π' hp' hq' h6, bad0 π x]
  unfold tot
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum cell).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_cells (by omega)]
  have h3 : wid δ y (y+2*n*H) * c ≤ K*c := by gcongr
  have h4 := badsum π hp hq hx1
  have h5 := badsum π' hp' hq' hx1'
  have h6 : 288*(1+Y)/a = 144*(1+Y)/a + 144*(1+Y)/a := by ring
  linarith

end OracleCount.SharpCount.Mesh
