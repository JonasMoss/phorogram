module

public import PseudoRegular.GridRuns
public import PseudoRegular.Rational
import PseudoRegular.TileSums
import AlmostSure.Cut
import Mathlib.Tactic

/-! Rational partitions are exact competitors on all sufficiently fine factorial grids. -/
open Filter Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk AlmostSure

-- The telescoping argument from CountClt.EnvelopeCurve only needs AlmostSure.Cut.
private theorem grid_telescope {a b : ℝ} {P : Bins} (φ : ℝ → ℝ)
    (hP : PartOn a b P) (hab : a ≤ b) :
    ∑ e ∈ P, (φ e.2 - φ e.1) = φ b - φ a := by
  induction hk : P.card using Nat.strong_induction_on generalizing a P with
  | _ k ih =>
    rcases hab.eq_or_lt with rfl | h
    · rw [sub_self, Finset.sum_eq_zero]
      intro e he
      have := hP.proper e he
      linarith
    · obtain ⟨e, he, h1⟩ := hP.covers a ⟨le_rfl, h⟩
      have h2 := hP.proper e he
      have h3 : e.1 = a := le_antisymm h1.1 h2.1
      have h4 : P.filter (fun d => d.2 ≤ e.1) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun d hd h5 => ?_
        have := hP.proper d hd
        linarith
      have h5 : (P.filter fun d => e.2 ≤ d.1).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨e, he, ?_⟩)
        linarith
      rw [hP.sum_three he, h4, Finset.sum_empty, ih _ h5 (hP.right_of he) h2.2.2 rfl, h3]
      ring

private theorem rational_grid (x : ℚ) (hx : 0 ≤ (x:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ i : ℕ, (i:ℝ) = x * ((n+1).factorial:ℝ) := by
  filter_upwards [eventually_ge_atTop x.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial x.den_pos (Nat.le_succ_of_le hn)
  have hnum := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hx))
  have he : (x.num.toNat:ℝ) = x.num := by exact_mod_cast hnum
  have hden : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  refine ⟨x.num.toNat*k,?_⟩
  rw [hk,Rat.cast_def,Nat.cast_mul,Nat.cast_mul,he]
  field_simp

private theorem region_step (c : ℝ × ℝ → ℝ) (s : ℝ) {m : ℕ} (hm : 0 < m)
    (e : ℝ × ℝ) (q : ℕ) (hd : 0 < rateWidth e q) (hq : 0 < q)
    (hend : e.1 + q * rateWidth e q = e.2)
    (hl : ∃ i : ℕ, (i:ℝ) = e.1 * m)
    (hr : ∃ j : ℕ, (j:ℝ) = (e.1 + rateWidth e q) * m) :
    let f := fun i j : ℕ => c ((i:ℝ)/m,(j:ℝ)/m)
    let V := fun x : ℝ => SharpRisk.opt (fun i j => runEdge f i j + s) ⌊x*m⌋₊
    V e.2 - V e.1 ≤ (∑ k ∈ Finset.range q, c (piece e q k)) + s := by
  intro f V
  obtain ⟨i,hi⟩ := hl
  obtain ⟨j,hj⟩ := hr
  have hm' : (0:ℝ) < m := by positivity
  have hij : i < j := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    nlinarith
  let w := j-i
  have hw : 0 < w := Nat.sub_pos_of_lt hij
  have hw' : (w:ℝ) = rateWidth e q * m := by
    rw [show w = j-i from rfl,Nat.cast_sub hij.le]
    linarith
  have he (k : ℕ) : ((i+k*w:ℕ):ℝ) = (e.1 + k*rateWidth e q) * m := by
    rw [Nat.cast_add,Nat.cast_mul,hi,hw']; ring
  have hs : stretch f i w q = ∑ k ∈ Finset.range q, c (piece e q k) := by
    apply Finset.sum_congr rfl
    intro k _
    unfold f piece tile
    rw [he,he,mul_div_cancel_right₀ _ hm'.ne',mul_div_cancel_right₀ _ hm'.ne']
  have ht := he q
  rw [hend] at ht
  unfold V
  rw [← ht,← hi,Nat.floor_natCast,Nat.floor_natCast,← hs,sub_le_iff_le_add,add_comm _ (SharpRisk.opt _ _)]
  exact (opt_le _ (Nat.lt_add_of_pos_right (Nat.mul_pos hq hw))).trans
    (add_le_add le_rfl (add_le_add (runEdge_le _ hw hq rfl) le_rfl))

theorem grid_recover (c : ℝ × ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) {B : Bins}
    (hb : FreePartition B) (hr : B ∈ rationalBins) :
    ∀ᶠ n : ℕ in atTop, SharpRisk.opt (fun i j => runEdge
      (fun i j => c ((i:ℝ)/((n+1).factorial:ℝ),(j:ℝ)/((n+1).factorial:ℝ))) i j + s)
        (n+1).factorial ≤ ∑ e ∈ B, c e + s*runs B := by
  have hgrid : ∀ᶠ n : ℕ in atTop, ∀ e ∈ B,
      (∃ i : ℕ, (i:ℝ) = e.1 * ((n+1).factorial:ℝ)) ∧
      (∃ j : ℕ, (j:ℝ) = e.2 * ((n+1).factorial:ℝ)) := by
    refine (Finset.eventually_all _).mpr fun e he => ?_
    obtain ⟨hl,hw,_⟩ := hb.proper _ he
    obtain ⟨U,hu⟩ := hr
    rw [← hu] at he
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    exact (rational_grid p.1 hl).and (rational_grid p.2 (hl.trans hw.le))
  obtain ⟨R,hR,hnum,M,hM,heq⟩ := (run_budget_iff hb (runs B)).mp le_rfl
  filter_upwards [hgrid] with n hn
  let m := (n+1).factorial
  let f := fun i j : ℕ => c ((i:ℝ)/m,(j:ℝ)/m)
  let V := fun x : ℝ => SharpRisk.opt (fun i j => runEdge f i j + s) ⌊x*m⌋₊
  have hsum : ∑ e ∈ R, (V e.2 - V e.1) ≤
      ∑ e ∈ R, ((∑ k ∈ Finset.range (M e), c (piece e (M e) k)) + s) := by
    refine Finset.sum_le_sum fun e he => ?_
    have hf : piece e (M e) 0 ∈ B := by
      rw [← heq]
      exact Finset.mem_biUnion.mpr ⟨e,he,mem_tiles.mpr ⟨0,hM e he,rfl⟩⟩
    have hg := hn _ hf
    simp only [piece,tile,Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul] at hg
    obtain ⟨hd,hend⟩ := width_spec hR hM he
    exact region_step c s (Nat.factorial_pos _) e _ hd (hM e he) hend hg.1 hg.2
  have hP : PartOn 0 1 R := ⟨hR.proper,hR.sep,hR.covers⟩
  rw [grid_telescope V hP zero_le_one,Finset.sum_add_distrib,← subdivision_sum hR hM,
    heq,Finset.sum_const,nsmul_eq_mul] at hsum
  simp only [V,one_mul,Nat.floor_natCast,zero_mul,Nat.floor_zero,opt_zero,sub_zero] at hsum
  exact hsum.trans (add_le_add le_rfl ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnum) hs)))

end OracleCount.PseudoRegular
