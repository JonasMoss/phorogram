module
public import GridCounts.StableRegionalLight
public import GridCounts.StableRegionalSlide
import Mathlib.Tactic

/-! # Controlling starts whose next edges fit in one block width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A short interval meets at most two time blocks. Each contributes at
most N/4 retained edges, so half of the edges must be exceptional.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset OracleCount.Penalised.Local

variable {S : Set ℝ} {x : ℕ → ℝ} {j d a b N : ℕ} {R L s ρ B ε q : ℝ}

private theorem regional_pair {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (h : z-y ≤ width d) :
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

theorem Route.regional_mass {K J : Finset ℕ} (hx : Route S 0 L x j) (hL : 1 ≤ L)
    (hn : 0 < N) (hs : ∀ i < j, x (i+1)-x i ≤ s → i ∈ K)
    (hJ : 2*((K.card:ℝ)+J.card) ≤ B)
    (h : ρ < s ∨ (ρ ≤ width d ∧ ∀ l < 2^d,
      (((thickBins L s d l x j) \ J).card:ℝ) ≤ (N:ℝ)/4)) :
    ∃ I : Finset ℕ, (I.card:ℝ) ≤ B ∧ ∀ a ∉ I, a+N ≤ j → ρ < x (a+N)-x a := by
  have hu : 2*((K ∪ J).card:ℝ) ≤ B := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le K J)
    rw [Nat.cast_add] at hh
    linarith only [hh,hJ]
  obtain ⟨I,hI,hi⟩ := regional_sparse hn hu j
  refine ⟨I,hI,?_⟩
  intro a ha hb
  by_contra! h'
  let b := a+N
  have hab : a < b := by unfold b; omega
  have hp := zero_lt_one.trans_le hL
  let k := cellOf d (x b/L)
  have hk : k < 2^d := cellOf_lt (div_pos
    ((hx.site (hab.le.trans hb)).2.1.trans_lt (hx.mono (hab.le.trans hb) hb hab)) hp)
      ((div_le_one hp).mpr (hx.site hb).2.2)
  let U := (Finset.Ico a b).filter (· ∈ K ∪ J)
  have hsmall : (U.card:ℝ) < (N:ℝ)/2 := hi a ha hb
  let V l := (thickBins L s d l x j) \ J
  have hsub : Finset.Ico a b ⊆ U ∪ (V k ∪ V (k-1)) := by
    intro i hi
    obtain ⟨hai,hib⟩ := Finset.mem_Ico.mp hi
    have hij := hib.trans_le hb
    by_cases he : i ∈ K ∪ J
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he⟩)
    have hiJ : i ∉ J := fun h => he (mem_union_right _ h)
    have hw : s < x (i+1)-x i :=
      lt_of_not_ge fun hf => he (mem_union_left _ (hs _ hij hf))
    have hwi : x (i+1)-x i ≤ ρ :=
      (sub_le_sub (hx.mono.monotoneOn hij hb hib)
        (hx.mono.monotoneOn (hab.le.trans hb) hij.le hai)).trans h'
    obtain ⟨hd,_⟩ := h.resolve_left (hw.trans_le hwi).not_gt
    apply Finset.mem_union_right
    have h : x b-x a ≤ width d := h'.trans hd
    have hi' : i ∈ longBins x j s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij,hw⟩
    have hpos : 0 < x (i+1)/L := div_pos
      (((hx.site hij.le).2.1).trans_lt (hx.inc i hij)) hp
    have hle := div_le_div_of_nonneg_right (hx.mono.monotoneOn hij hb hib) hp.le
    have hdiff : x b/L - x (i+1)/L ≤ width d := by
      rw [← sub_div]
      have ha := hx.mono.monotoneOn (hab.le.trans hb) hij (show a ≤ i+1 by omega)
      exact (div_le_div_of_nonneg_right ((sub_le_sub_left ha _).trans h) hp.le).trans
        (div_le_self (width_pos d).le hL)
    rcases regional_pair hpos hle hdiff with hi|hi
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi',hi⟩,hiJ⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi',hi⟩,hiJ⟩)
  rcases h with ht|⟨_,hh⟩
  · have he : Finset.Ico a b ⊆ U := by
      intro i h
      obtain ⟨hai,hib⟩ := mem_Ico.mp h
      have hij := hib.trans_le hb
      exact mem_filter.mpr ⟨h,mem_union_left _ (hs _ hij
        ((sub_le_sub (hx.mono.monotoneOn hij hb hib)
          (hx.mono.monotoneOn (hab.le.trans hb) hij.le hai)).trans (h'.trans ht.le)))⟩
    have hc := Finset.card_le_card he
    rw [Nat.card_Ico,show b-a = N by unfold b; omega] at hc
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hc,hsmall,Nat.cast_nonneg (α:=ℝ) N]
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Nat.card_Ico,show b-a = N by unfold b; omega] at hc
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc'
  unfold V at hc'
  linarith only [hc',hsmall,hh k hk,hh (k-1) (by omega)]

theorem stable_regional_span (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∀ N : ℕ, 0 < N → (N:ℝ) ≤ t →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*t ∧ ∀ a ∉ I, a+N ≤ j → ρ*(N:ℝ)^2/t^2 < x (a+N)-x a := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨a,ha,δ,hδ,h₁⟩ := stable_delete hR (show 0 < ε/8/R by positivity) (half_pos hq)
  obtain ⟨ρ,hρ,h₂⟩ := stable_regional_light hR ha (show 0 < ε/8 by positivity) (half_pos hq)
  refine ⟨ρ,hρ,δ,hδ,?_⟩
  filter_upwards [h₁,stable_large_scale.eventually_ge_atTop (1/(ε/8)),
    Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/(δ*R) by positivity)] with u h₁ ht hu k hk hl hr t L N hN hn
  have hu' := hu.1
  have ht' : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hδ' : δ*L*u ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hδ.le) hu'.le).trans ?_
    exact (lt_div_iff₀' (mul_pos hδ hR')).mp hu.2 |>.le
  have hL' : 1 ≤ u*(k:ℝ) := by rwa [mul_comm]
  have ht₀ : 1 ≤ ε/8*t := (div_le_iff₀' (by positivity)).mp ht
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr
  have hf : ∃ F : Set (Path × Path), lineLaw.real F ≤ q/2 ∧ ∀ p ∉ F, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
      turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      ∃ J : Finset ℕ, (J.card:ℝ) ≤ ε/8*t ∧ ∃ d : ℕ,
        ρ*(N:ℝ)^2/t^2 < a^2/t^2 ∨ (ρ*N^2/t^2 ≤ width d ∧ ∀ l < 2^d,
          (((thickBins (u*k) (a^2/t^2) d l x j) \ J).card:ℝ) ≤ (N:ℝ)/4) := by
    by_cases hbig : a^2/t^2 ≤ 2*ρ*(N:ℝ)^2/t^2
    · obtain ⟨h,hh,F,hF,hf⟩ := h₂ hu' (zero_lt_one.trans_le hL') (by rwa [mul_comm]) ht' hN hn hbig
      refine ⟨F,hF,?_⟩
      intro p hp x j hx
      obtain ⟨J,hJ,hj⟩ := hf p hp hx
      exact ⟨J,hJ,1+h,Or.inr ⟨hh,hj⟩⟩
    refine ⟨∅,by simp; positivity,?_⟩
    intro p _ x j _
    refine ⟨∅,by simp; positivity,0,Or.inl ?_⟩
    exact lt_of_le_of_lt (by gcongr; linarith) (not_le.mp hbig)
  obtain ⟨F,hF,hf⟩ := hf
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx
  obtain ⟨J,hJ,d,hd⟩ := hf p (fun h => hp (Or.inr h)) (hx.mono hδ')
  let K := deleteExceptions (linePath p) (a^2/t^2) (a/t^2) x j
  have hK : (K.card:ℝ) ≤ ε/8*t := by
    refine (he p (fun h => hp (Or.inl h)) hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ ht'.le
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ ε/8/R)).trans_eq
      (div_mul_cancel₀ _ hR'.ne')
  refine hx.1.regional_mass (K:=insert (j-1) K) hL' hN ?_ ?_ hd
  · intro i hi hw
    by_cases hi' : i = j-1
    · exact mem_insert.mpr (Or.inl hi')
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl hw⟩)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_insert_le (j-1) K)
  push_cast at hi
  linarith only [hK,hJ,ht₀,hi]

end OracleCount.GridCone
