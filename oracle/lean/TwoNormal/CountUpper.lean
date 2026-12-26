module

public import TwoNormal.Interface
public import TwoNormal.CountStable
public import TameBins.FlatMove
import Mathlib.Tactic

/-!
# Knots near a line: at most as many bins as crossings

`Y` is the sample in `[α,β)`, scaled to `[0,1)`, with `k` observations. A line for `X` becomes a
line for `Y` by `line_aff`. If the knots in `[α,β]` are on one line, the number of bins is at most the
number of up-crossings of this line plus 2 (`on_line`), and all close lines have about as many
(`firm_all`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Count
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsCore knots)
open OracleCount.CLT (aff)

variable {n K k : ℕ} {X : Fin n → ℝ} {D : Set ℝ} {s : List Knot} {Y : Fin k → ℝ}
  {α β u g r d c c' d' e A η ε t : ℝ}

theorem aff_zero (α β : ℝ) : aff α β 0 = α := by unfold aff; ring

theorem aff_one (α β : ℝ) : aff α β 1 = β := by unfold aff; ring

/-- The line `u + g x`, for the scaled sample. -/
def pull (X : Fin n → ℝ) (α β u g : ℝ) : ℝ → ℝ := line (u + g * α - below X α) (g * (β - α))

theorem pull_eq (X : Fin n → ℝ) (α β u g t : ℝ) :
    pull X α β u g t = line u g (aff α β t) - below X α := line_aff X α β u g t

/-- The up-crossings in `[0,1]` are the sum over the cells. -/
theorem ups_cells (hK : 0 < K) (v : ℝ → ℝ) (Y : Fin k → ℝ) :
    ups v Y (Ioc 0 1) = ∑ i ∈ Finset.range K, ups v Y (cellAt (1 / K) i) := by
  have h1 := ups_sum v Y (h := 1 / (K : ℝ)) (by positivity) K
  rwa [mul_one_div_cancel (by positivity)] at h1

theorem cell_mem {i : ℕ} (hi : i < K) :
    (0 : ℝ) ≤ i * (1 / K) ∧ (i : ℝ) * (1 / K) + 1 / K ≤ 1 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, ← add_div, div_le_one hK]
  exact_mod_cast hi

/-- Two lines close at 0 and 1 have about as many up-crossings. -/
theorem firm_all (hK : 0 < K) (hT : Firm K A η ε Y) (h0 : |c| ≤ A * √k) (h1 : |c + d - k| ≤ A * √k)
    (h2 : |line (c' - c) (d' - d) 0| ≤ η * √k) (h3 : |line (c' - c) (d' - d) 1| ≤ η * √k) :
    |(ups (line c' d') Y (Ioc 0 1) : ℝ) - ups (line c d) Y (Ioc 0 1)| ≤ ε * √k := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have close {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |line (c' - c) (d' - d) t| ≤ η * √k := by
    have := line_close (p := 0) (h := 1) ht h2 (by rwa [zero_add])
    rwa [zero_add, one_mul] at this
  rw [ups_cells hK, ups_cells hK]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε * √k / K)
    fun i hi => ?_).trans_eq ?_)
  · have hi := Finset.mem_range.1 hi
    obtain ⟨g1, g2⟩ := cell_mem hi
    have g3 : (0 : ℝ) < 1 / K := by positivity
    exact (hT i hi c d h0 h1).2 c' d' (close ⟨g1, by linarith⟩) (close ⟨by linarith, g2⟩)
  · simp; field_simp

/-- **Knots on a line.** -/
theorem on_line (hlt : α < β) (hr : upto X β = below X β) (hY : Nice (smp α β X))
    (h : IsCore D X s) (h3 : ∀ w ∈ s, w.1 ∈ Icc α β → (w.2 : ℝ) = r + d * w.1) :
    Rest.inside (Icc α β) s ≤ ups (pull X α β r d) (smp α β X) (Ioc 0 1) + 2 := by
  classical
  have g := sub_pos.2 hlt
  have hcore := core_iff.1 h
  have hc := (inside_card (I := Icc α β) ordConnected_Icc hcore.2.1).2
  rcases hc with hc | hc
  · omega
  by_cases hd : d = 0
  · have : (counts (Icc α β) s).card ≤ 1 := by
      refine Finset.card_le_one.2 fun k hk k' hk' => ?_
      obtain ⟨w, hw, hI, rfl⟩ := mem_counts.1 hk
      obtain ⟨w', hw', hI', rfl⟩ := mem_counts.1 hk'
      have := h3 w hw hI; have := h3 w' hw' hI'
      simp only [hd, zero_mul, add_zero] at *
      exact_mod_cast (by linarith : (w.2 : ℝ) = w'.2)
    omega
  set Y := smp α β X
  let W : Finset Knot := (s.toFinset.filter fun z => z.1 ∈ Icc α β).image fun z =>
    ((z.1 - α) / (β - α), z.2 - below X α)
  have hz : ∀ z ∈ s, z.1 ∈ Icc α β → (z.1 - α) / (β - α) ∈ Icc (0 : ℝ) 1 ∧
      aff α β ((z.1 - α) / (β - α)) = z.1 ∧ below X α ≤ z.2 := by
    intro z hz hI
    have hk := (hcore.2.2.1 z hz).2
    exact ⟨⟨div_nonneg (by linarith [hI.1]) g.le, (div_le_one g).2 (by linarith [hI.2])⟩,
      by unfold aff; field_simp; ring, (FreeCuts.below_mono X hI.1).trans hk.1⟩
  have key := knots_le_ups (c := r + d * α - below X α) (d := d * (β - α)) (I := Ioc 0 1) (W := W)
    hY.inj (fun i => ⟨(hY.mem i).1, (hY.mem i).2.le⟩) fun w hw => by
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hzs, hI⟩ := Finset.mem_filter.1 hz'
      have hzs := List.mem_toFinset.1 hzs
      obtain ⟨k1, k2, k3⟩ := hz z hzs hI
      have hk := (hcore.2.2.1 z hzs).2
      have b1 := below_part hlt X k1
      have b2 := upto_part hlt X k1 hr
      rw [k2] at b1 b2
      change below Y _ + _ = _ at b1
      change _ ≤ upto Y _ + _ at b2
      have b3 := hk.1
      have b4 := hk.2
      refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      simp only
      rw [line_aff, k2, Nat.cast_sub k3, h3 z hzs hI]
  have hW : (W.image Prod.snd).card = (counts (Icc α β) s).card := by
    refine Finset.card_bij (fun κ _ => κ + below X α) (fun κ hκ => ?_)
      (fun a _ b _ hab => Nat.add_right_cancel hab) fun κ hκ => ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hκ
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hzs, hI⟩ := Finset.mem_filter.1 hz'
      have hzs := List.mem_toFinset.1 hzs
      have := (hz z hzs hI).2.2
      exact mem_counts.2 ⟨z, hzs, hI, by simp only; omega⟩
    · obtain ⟨z, hzs, hI, rfl⟩ := mem_counts.1 hκ
      have := (hz z hzs hI).2.2
      exact ⟨z.2 - below X α, Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨z, Finset.mem_filter.2
        ⟨List.mem_toFinset.2 hzs, hI⟩, rfl⟩, rfl⟩, by omega⟩
  have := hY.grid (r + d * α - below X α) (d * (β - α)) (mul_ne_zero hd g.ne')
  unfold pull
  omega

/-- The line `u + g x` is within `A √k` of the data at both ends of the interval. -/
structure Near (X : Fin n → ℝ) (α β A u g : ℝ) : Prop where
  left : |line u g α - below X α| ≤ A * √(num' α β X)
  right : |line u g β - below X β| ≤ A * √(num' α β X)

theorem Near.start (h : Near X α β A u g) :
    |u + g * α - below X α| ≤ A * √(num' α β X) := h.left

theorem Near.stop (hlt : α < β) (h : Near X α β A u g) :
    |u + g * α - below X α + g * (β - α) - num' α β X| ≤ A * √(num' α β X) := by
  have h1 : (num' α β X : ℝ) + below X α = below X β := by exact_mod_cast num_eq hlt X
  convert h.right using 2
  rw [← h1]; unfold line; ring

/-- The difference of two lines in the new coordinates. -/
theorem pull_sub (X : Fin n → ℝ) (α β u g r d t : ℝ) :
    line (r + d * α - below X α - (u + g * α - below X α)) (d * (β - α) - g * (β - α)) t =
      r + d * aff α β t - line u g (aff α β t) := by unfold line aff; ring

/-- **At most as many bins as crossings.** -/
theorem upper (hlt : α < β) (hr : upto X β = below X β) (hY : Nice (smp α β X))
    (h : IsCore D X s) (hK : 0 < K) (hε : 0 ≤ ε) (hT : Firm K A η ε (smp α β X))
    (hN : Near X α β A u g) (he : e ≤ η * √(num' α β X)) (hF : Follows n α β e (line u g) s) :
    (Rest.inside (Icc α β) s : ℝ) ≤
      ups (pull X α β u g) (smp α β X) (Ioc 0 1) + ε * √(num' α β X) + 2 := by
  rcases hF.1 with h1 | ⟨r, d, h1, h2, h3⟩
  · have hc := (inside_card (I := Icc α β) ordConnected_Icc (core_iff.1 h).2.1).2
    have : Rest.inside (Icc α β) s = 0 := by omega
    rw [this, Nat.cast_zero]
    positivity
  have h4 : (Rest.inside (Icc α β) s : ℝ) ≤ ups (pull X α β r d) (smp α β X) (Ioc 0 1) + 2 := by
    exact_mod_cast on_line hlt hr hY h h3
  have h5 := firm_all (c' := r + d * α - below X α) (d' := d * (β - α)) hK hT hN.start
    (hN.stop hlt) (by rw [pull_sub, aff_zero]; exact h1.trans he)
    (by rw [pull_sub, aff_one]; exact h2.trans he)
  have h6 := (abs_le.1 h5).2
  unfold pull at *
  linarith

end TwoNormal.Count
