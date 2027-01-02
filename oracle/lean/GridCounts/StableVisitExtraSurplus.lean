module
public import GridCounts.StableVisitListed
public import GridCounts.StableVisitExtraCompared
public import GridCounts.StableSignedBudget
import Mathlib.Tactic

/-! # A signed surplus forces an exchange covering unused sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Set the contact cap first with list exponent one. The increased
mark budget then fixes the actual list exponent and the exchange width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_extra_surplus {R ε c q κ₀ A₀ B₀ τ : ℝ} (hR : 1 ≤ R)
    (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q) (hκ₀ : 0 < κ₀)
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), κ ≤ κ₀ ∧ ∃ v > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (hu : 0 < u) (k : ℕ) [NeZero k], 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a → ∀ σ : ℝ, |σ| ≤ 1 → ∀ N : ℝ,
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            N ≤ σ*((j:ℝ)-m) → ∃ w ∉ Z,
              visitExtraCompared k hu (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
                (C*t) (c*t) σ (N-ε*t) β (A₀/t^4) (B₀/t^2) (τ*t) n₀ p w := by
  have hq' : 0 < q/5 := by positivity
  obtain ⟨C,hC,hg⟩ := stable_visit_regular hR hε hq'
  obtain ⟨K₀,hK₀,hbud⟩ := stable_signed_budget hR hq'
  obtain ⟨a₀,h₀,ha₀⟩ := ((hbud 1 one_pos).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨n₀,hn₀,hop⟩ := stable_visit_opposite hK₀ hτ zero_le_one hA₀ hB₀ one_pos hq'
  let C₀ := (1+(n₀:ℝ))*C
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  obtain ⟨ρ,hρ,hρ',b,hb,hb₀,hpartner⟩ := stable_visit_extra_compared hc hC₀ hq'
  obtain ⟨b',hb',hlists⟩ := stable_visit_listed hR hρ hq'
  let d := min b b'
  have hd : 0 < d := lt_min hb hb'
  obtain ⟨n,hn,hskip⟩ := visit_trace_budget hC hd
  obtain ⟨Q,hQ,K,hK,J,hJ,H,hH,v,hv,hg⟩ := hg n hn
  obtain ⟨κ',hκ',hcost'⟩ := visit_density_rate hJ hH hn hρ
  let κ := min κ' κ₀
  have hκ : 0 < κ := lt_min hκ' hκ₀
  have hcost (t : ℝ) (ht : 0 < t) : 4*(n*t*J)*κ*(H+κ) ≤ ρ*t :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left κ' κ₀) (by positivity))
      (add_le_add le_rfl (min_le_left κ' κ₀)) (by positivity) (by positivity)).trans (hcost' t ht)
  obtain ⟨P,hP,hKP,hskip⟩ := hskip K
  obtain ⟨a,ha,hav,hKa,hg⟩ := hg κ hκ
  obtain ⟨a',ha',hlists⟩ := hlists P hP
  refine ⟨n₀,hn₀,C₀,hC₀,Q,hQ,K,hK,n*J,by positivity,H,hH,κ,hκ,min_le_right _ _,v,hv,min (min a a') a₀,
    lt_min (lt_min ha ha') ha₀.1,?_⟩
  filter_upwards [hg,hlists,hskip,hpartner d hd (min_le_left _ _),h₀,hop]
    with u hg hlists hskip hpartner h₀ hop hu k hk hl hr β hβ σ hσ N t L Z hZ
  have ht : 0 < t := by unfold t; positivity
  have hk' := NeZero.pos k
  have hD : 0 < Q/t^2 := by positivity
  obtain ⟨h₁₂,h₀'⟩ := le_min_iff.mp hβ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h₁₂
  obtain ⟨F,hF,hf⟩ := hg k hl hr β h₁
  obtain ⟨G,hG,hh⟩ := hlists k hk' hl hr β h₂
  obtain ⟨I,hI,hb'⟩ := h₀ k hk' hl hr
  obtain ⟨O,hO,hopp⟩ := hop hu k (ρ/21) (Q/t^2)
  let B := toMeasurable lineLaw ((F ∪ G) ∪ (I ∪ O))
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hs : (F ∪ G) ∪ (I ∪ O) ⊆ B := subset_toMeasurable _ _
  have hprice : |linePrice u β| ≤ linePrice u v := by
    rw [linePrice,linePrice,abs_mul,abs_of_pos (by positivity : 0 < (u^3)^((2:ℝ)/5))]
    exact mul_le_mul_of_nonneg_right (h₁.trans hav) (by positivity)
  have hscale := visit_tube_price hu ht rfl hK (h₁.trans ((le_div_iff₀' hK).mpr hKa))
  let A (l r : ℕ) (a : VisitFlag k l r) (p : Path × Path) (U : Finset (Fin k)) :=
    p ∉ B ∧ p ∉ Z ∧
    visitExtraSource hu (A₀/t^4) n₀ (Q/t^2) K J H κ (n*t) (ε*t) β σ N P a p U
  have hm (l r) (a : VisitFlag k l r) U : MeasurableSet {p | A l r a p U} :=
    hB.compl.inter (hZ.compl.inter (measurableSet_visitExtraSource ..))
  have hcert (l r : ℕ) (hl : 1 ≤ l) (hr : 1 ≤ r) (hl' : (l:ℝ) ≤ d*t)
      (hr' : (r:ℝ) ≤ d*t)
      (hflag : (Fintype.card (Finset (Fin l)):ℝ) ≤ exp (1*t)) (a : VisitFlag k l r) p U (h : A l r a p U) :
      visitExtraCertified hu t (Q/t^2) K (n*t*J) H κ (linePrice u v) (ε*L*t) ρ C₀ σ (N-ε*t) β
        (A₀/t^4) (B₀/t^2) (τ*t) n₀ a p U :=
    h.2.2.certify ht hD hJ hσ hprice hscale hl hr hl' hr'
      ((hh p (fun he => h.1 (hs (.inl (.inr he))))).mono ht (min_le_right _ _))
      (hf p (fun he => h.1 (hs (.inl (.inl he))))) hρ' hflag (h₀'.trans ha₀.2.le)
      (fun _ _ hx ho => (hb' p (fun he => h.1 (hs (.inr (.inl he)))) h₀' hx ho).1)
      (hopp p (fun he => h.1 (hs (.inr (.inr he)))) l r hl hr
        (hl'.trans (mul_le_mul_of_nonneg_right ((min_le_left b b').trans hb₀) ht.le))
        (hr'.trans (mul_le_mul_of_nonneg_right ((min_le_left b b').trans hb₀) ht.le)))
  obtain ⟨E,hE,he⟩ := hpartner hu A hκ hH hK.le hσ (hcost t ht) hm hcert
  refine ⟨B ∪ E,(measureReal_union_le _ _).trans ?_,?_⟩
  · have heq : lineLaw.real B = lineLaw.real ((F ∪ G) ∪ (I ∪ O)) := by
      unfold B
      rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    rw [heq]
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hF hG))
      ((measureReal_union_le _ _).trans (add_le_add hI hO)))) hE).trans_eq (by ring)
  intro p hp hz x y j m hx hy hN
  have h₀ : p ∉ B := fun h => hp (.inl h)
  obtain ⟨l,r,hl,hr,hl',hr',a,U,hU⟩ := (hf p (fun h => h₀ (hs (.inl (.inl h))))).source
    hu (by positivity) hD hP hKP hskip hx hy hN
  obtain ⟨U',hU'⟩ := hU.extra hu (A₀/t^4) n₀
  obtain ⟨w,V,hw,hw'⟩ := he p (fun h => hp (.inr h)) l r hl hr hl' hr' a U' ⟨h₀,hz,hU'⟩
  refine ⟨w,hw.2.1,?_⟩
  rw [mul_right_comm n J t]
  exact hw'


end OracleCount.GridCone
