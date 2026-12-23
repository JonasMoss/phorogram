module

public import GridFine.OffCross
public import GridFine.BlockHeights
public import GridFine.OffBlocks

/-! Lemma D4 in the form in which it is used. Outside a small deterministic set
of cells every minimizer has many observations with small drift that lie in
bins of nearly the right height. No rate in the size of the set is needed. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

private theorem cube_tendsto' : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

/-- Many observations with drift at most a, off the cells of I, in bins whose
height is within M/T of the density. The constants do not depend on I. -/
theorem off_strip : ∃ c D M θ : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 ≤ M ∧ 0 < θ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : ℕ) (I : Finset ℕ),
    D*(n:ℝ)^(1/3:ℝ) ≤ G → I ⊆ Finset.range G → (I.card:ℝ) ≤ θ*G →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
    ∀ X ∈ E, (∀ i, X i ∈ Ioo (0:ℝ) 1) → Function.Injective (sampleTimes n X).2 →
    ∀ B, GridMinimizer X G B → ∀ a : ℝ, D ≤ a → a ≤ (n:ℝ)^(1/3:ℝ) →
      c*a*((n:ℝ)^(1/3:ℝ))^2 ≤ ((Finset.univ.filter fun i : Fin n =>
        (⌊(G:ℝ)*X i⌋₊ ∉ I ∧ ∃ e ∈ B, X i ∈ Ico e.1 e.2 ∧
          |sampleHeight X e.1 e.2 - density (X i)| ≤ M/(n:ℝ)^(1/3:ℝ)) ∧
        |drift X B (X i)| ≤ a).card:ℝ) := by
  obtain ⟨A,η,β,hA,hη,hβ,hoff⟩ := off_blocks
  let L := 100*(A+131)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨d,ρ,γ,a⟩ := buffer_params (half_pos hη) (show 1 ≤ A+131 by linarith) (le_refl L)
  have hd := a.hd
  have hρ := a.fine
  have hγ := a.tube
  obtain ⟨α,θ,hα,hθ,hf⟩ := hoff L d γ hL a.hd a.hd1 a.tube
  let κ := min (1/2) (η*√d/2)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ1 : κ ≤ 1/2 := min_le_left _ _
  have hκ2 : κ ≤ η*√d/2 := min_le_right _ _
  let D := max (4/ρ) (2/κ)
  have hD2 : 4 ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hκ]; linarith
  refine ⟨α*(κ/2)*β*√d,D,48*L+18,θ,by positivity,by linarith,by positivity,hθ,?_⟩
  intro ε hε
  filter_upwards [cube_tendsto'.eventually_ge_atTop (max (1/(γ/2)) (1/d+1)),hf ε hε] with n hn' hf'
  intro G I hG hI hcard
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn'
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hn1
  have hn : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hj : 1/T ≤ γ/2 :=
    (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hn1)
  have hT1 : 1 ≤ T := by have : 0 < 1/d := by positivity
                         linarith
  have hdT : 1 ≤ d*T := by
    have : 1/d ≤ T := by linarith
    rw [div_le_iff₀ hd] at this; linarith
  have hm : 1 ≤ (n:ℝ)*(d/T) := by
    rw [hn,show T^3*(d/T) = T*(d*T) by field_simp]
    nlinarith
  have hG' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  obtain ⟨E,hE,hp,hgoodE⟩ := hf' G I hG0 hI hcard
  refine ⟨E,hE,hp,?_⟩
  intro X hXE hx hi B hB b hDb hbT
  obtain ⟨s,hs,hdis,hblock⟩ := hgoodE X hXE
  have hmesh : 2*T/(G:ℝ) ≤ ρ/2 := by
    rw [div_le_iff₀ hG']
    have h1 : 4/ρ*T ≤ G := (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le).trans hG
    have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
    have h3 : ρ*(4/ρ*T) = 4*T := by field_simp
    linarith
  have hκb : 2 ≤ κ*b := by
    have h1 : 2/κ ≤ b := (le_max_right _ _).trans hDb
    rw [div_le_iff₀ hκ] at h1; linarith
  have hb0 : 0 < b := by linarith
  let J := ⌊κ*b⌋₊
  have hJ1 : (J:ℝ) ≤ κ*b := Nat.floor_le (by positivity)
  have hJ2 : κ*b/2 ≤ J := by
    have := Nat.lt_floor_add_one (κ*b)
    change κ*b < (J:ℝ)+1 at this
    linarith
  have hJ3 : (J:ℝ)+1 ≤ b := by nlinarith
  have hJε : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2 := by
    have hsd : 0 < √d := by positivity
    rw [block_sqrt ht hn,mul_one_div,div_le_iff₀ (by positivity)]
    calc (J:ℝ) ≤ κ*b := hJ1
      _ ≤ (η*√d/2)*T := by gcongr
      _ = _ := by ring
  let Good (X : Fin n → ℝ) (B : Bins) (i : Fin n) : Prop := ⌊(G:ℝ)*X i⌋₊ ∉ I ∧
    ∃ e ∈ B, X i ∈ Ico e.1 e.2 ∧ |sampleHeight X e.1 e.2 - density (X i)| ≤ (48*L+18)/T
  let S (q : ℝ) := Finset.univ.filter fun i : Fin n => T*cdf (X i) ∈ Ioc q (q+d) ∧ Good X B i ∧
      |drift X B (X i)| ≤ J+1
  have hS (q : ℝ) (hq : q ∈ s) : J*(β*T*√d) ≤ ((S q).card:ℝ) := by
    have hgood := (hblock q hq).1.good a ht hn hj hA hi hx ⟨(hblock q hq).2.good.1,
      fun u hu ha => (hblock q hq).2.good.2 u (hu.mono le_rfl le_rfl (by nlinarith))
        fun t ht => (ha t ht).trans (by linarith)⟩
    obtain ⟨l,r,hl,hlr,hr,hk,hk',hl₀,hl₁,hr₁,hr₂,hz,hcost⟩ :=
      buffer_knots hB a hgood.1 (fun _ => id) hG0 ht hn hmesh (by rw [mul_zero]; positivity)
    obtain ⟨hu,ha⟩ := hB.valid.buffer_energy hl hlr hr hk hk' ht hn hx hcost hz
      hl₀ hl₁ hr₁ a.hd a.hd1 a.eta a.anchor a.energy a.swing
    refine (shifted_crossings_off ht hn hd hm hx hi hβ (hblock q hq).2 hu ha J hJε).trans ?_
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi' => ?_)
    obtain ⟨_,h1,h2,h3⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,
      ⟨fun hk => h2 (mem_cellTimes ht hd hG0 hI (Ioo_subset_Ico_self (hx i)) hk),
        block_height hn0 hG0 ht hn hB hl hlr hr hk hk' hd a.hd1 hl₀ hl₁ hr₁ hr₂ hcost
          (Ioo_subset_Ico_self (hx i)) h1⟩,h3⟩
  have hSdis : (s : Set ℝ).PairwiseDisjoint S := by
    intro q hq q' hq' hne
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    exact Set.disjoint_left.mp (hdis hq hq' hne) (Finset.mem_filter.mp h1).2.1
        (Finset.mem_filter.mp h2).2.1
  have hsub : s.biUnion S ⊆ Finset.univ.filter fun i : Fin n => Good X B i ∧ |drift X B (X i)| ≤
      b := by
    intro i hi'
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.2.1,
        (Finset.mem_filter.mp hq).2.2.2.trans hJ3⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hSdis] at hc
  have hc' : ∑ q ∈ s, ((S q).card:ℝ) ≤ ((Finset.univ.filter fun i : Fin n => Good X B i ∧
      |drift X B (X i)| ≤ b).card:ℝ) := by
    exact_mod_cast hc
  refine le_trans ?_ hc'
  calc _ = α*T*((κ*b/2)*(β*T*√d)) := by ring
    _ ≤ (s.card:ℝ)*(J*(β*T*√d)) := by gcongr
    _ = ∑ _ ∈ s, J*(β*T*√d) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hS

end OracleCount.GridFine
