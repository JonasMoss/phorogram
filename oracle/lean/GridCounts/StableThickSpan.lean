module
public import GridCounts.StableThickLocal
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # Runs with many edges have positive span

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A short run fits in two adjacent dyadic blocks. Count the wider bins
there by visits and the thinner ones by deletion. The last edge has
no following turn, so allow one additional bin.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {S : Set ℝ} {x : ℕ → ℝ} {j d a b : ℕ} {R L s g B ε q : ℝ}

private theorem block_pair {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (h : z-y ≤ width d) :
    cellOf d y = cellOf d z ∨ cellOf d y = cellOf d z-1 := by
  have hm := width_mul d
  push_cast at hm
  have h₁ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^d)).trans_eq hm
  have h₂ := mul_le_mul_of_nonneg_right hyz (by positivity : 0 ≤ (2:ℝ)^d)
  obtain ⟨hl,hr⟩ := cellOf_spec (N:=d) hy
  obtain ⟨hl',hr'⟩ := cellOf_spec (N:=d) (hy.trans_le hyz)
  have ha : cellOf d y < cellOf d z+1 := by exact_mod_cast (hl.trans_le (h₂.trans hr'))
  have hb : cellOf d z < cellOf d y+2 := by
    exact_mod_cast (show (cellOf d z:ℝ) < (cellOf d y:ℝ)+2 by linarith only [h₁,hl',hr])
  omega

theorem Route.thick_span (hx : Route S 0 L x j) (hL : 1 ≤ L) (W : ℝ → ℝ) (g : ℝ)
    (hm : ∀ k < 2^d, ((thickBins L s d k x j).card:ℝ) ≤ B)
    (hab : a < b) (hb : b ≤ j) (h : x b-x a ≤ width d) :
    ((b-a:ℕ):ℝ) ≤ ((deleteExceptions W s g x j).card:ℝ)+1+2*B := by
  have hp := zero_lt_one.trans_le hL
  let k := cellOf d (x b/L)
  have hk : k < 2^d := cellOf_lt (div_pos
    ((hx.site (hab.le.trans hb)).2.1.trans_lt (hx.mono (hab.le.trans hb) hb hab)) hp)
      ((div_le_one hp).mpr (hx.site hb).2.2)
  have hs : Finset.Ico a b ⊆ insert (j-1) (deleteExceptions W s g x j ∪
      (thickBins L s d k x j ∪ thickBins L s d (k-1) x j)) := by
    intro i hi
    obtain ⟨hai,hib⟩ := Finset.mem_Ico.mp hi
    have hij := hib.trans_le hb
    by_cases he : i = j-1
    · exact Finset.mem_insert.mpr (Or.inl he)
    apply Finset.mem_insert_of_mem
    rcases le_or_gt (x (i+1)-x i) s with hw|hw
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),Or.inl hw⟩)
    apply Finset.mem_union_right
    have hi' : i ∈ longBins x j s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij,hw⟩
    have hpos : 0 < x (i+1)/L := div_pos
      (((hx.site hij.le).2.1).trans_lt (hx.inc i hij)) hp
    have hle := div_le_div_of_nonneg_right (hx.mono.monotoneOn hij hb hib) hp.le
    have hdiff : x b/L - x (i+1)/L ≤ width d := by
      rw [← sub_div]
      have ha := hx.mono.monotoneOn (hab.le.trans hb) hij (show a ≤ i+1 by omega)
      exact (div_le_div_of_nonneg_right ((sub_le_sub_left ha _).trans h) hp.le).trans
        (div_le_self (width_pos d).le hL)
    rcases block_pair hpos hle hdiff with hi|hi
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi',hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi',hi⟩)
  have hc := (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  rw [Nat.card_Ico] at hc
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc'
  linarith only [hc',hm k hk,hm (k-1) (by omega)]

theorem stable_thick_span (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
            ∀ ⦃a b : ℕ⦄, b ≤ j → ε*t ≤ ((b-a:ℕ):ℝ) → ρ < x b-x a := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨s,hs,δ,hδ,h₁⟩ := stable_delete hR (show 0 < ε/5/R by positivity) (half_pos hq)
  obtain ⟨d,h₂⟩ := (stable_thick_local hR hs (show 0 < ε/5 by positivity) (half_pos hq)).exists
  refine ⟨width (d+1),width_pos _,δ,hδ,?_⟩
  filter_upwards [h₁,h₂,stable_large_scale.eventually_ge_atTop (1/(ε/5)),
    Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/(δ*R) by positivity)] with u h₁ h₂ ht hu k hk hl hr t L
  have hu' := hu.1
  have ht' : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hδ' : δ*L*u ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hδ.le) hu'.le).trans ?_
    exact (lt_div_iff₀' (mul_pos hδ hR')).mp hu.2 |>.le
  have hL' : 1 ≤ u*(k:ℝ) := by rwa [mul_comm]
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ (u*k) (zero_lt_one.trans_le hL') (by rwa [mul_comm])
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx a b hb hn
  have hba := Nat.cast_pos.mp ((mul_pos hε ht').trans_le hn)
  have hab : a < b := by omega
  have hc := he p (fun h => hp (Or.inl h)) hx
  have hm := hf p (fun h => hp (Or.inr h)) (hx.mono hδ')
  by_contra! h
  have hh := hx.1.thick_span hL' (linePath p) (s/t^2) hm hab hb h
  have hε' : ε/5/R*L*t ≤ ε/5*t := by
    apply mul_le_mul_of_nonneg_right _ ht'.le
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ ε/5/R)).trans_eq
      (div_mul_cancel₀ _ hR'.ne')
  have ht₀ : 1 ≤ ε/5*t := (div_le_iff₀' (by positivity)).mp ht
  linarith only [hn,hc,hh,hε',ht₀]

end OracleCount.GridCone
