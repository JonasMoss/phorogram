module
public import GridCounts.StableVisitListed
public import GridCounts.StableVisitCompared
import Mathlib.Tactic

/-! # A signed surplus forces a large remainder after exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the permitted number of misses first. The same measurable
exclusion can be imposed on both samples. The price interval is fixed
before the mesh, and both optimizers can be chosen after the sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_surplus {R ε c q κ₀ : ℝ} (hR : 1 ≤ R)
    (hε : 0 < ε) (hc : 0 < c) (hq : 0 < q) (hκ₀ : 0 < κ₀) :
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), κ ≤ κ₀ ∧ ∃ v > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero k], 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a → ∀ σ : ℝ, |σ| ≤ 1 → ∀ N : ℝ,
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            N ≤ σ*((j:ℝ)-m) → ∃ w ∉ Z,
              visitCompared k u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
                (C*t) (c*t) σ (N-ε*t) β p w := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨C,hC,hg⟩ := stable_visit_regular hR hε hq'
  obtain ⟨ρ,hρ,b,hb,hpartner⟩ := stable_visit_compared hc hC hq'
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
  refine ⟨C,hC,Q,hQ,K,hK,n*J,by positivity,H,hH,κ,hκ,min_le_right _ _,v,hv,min a a',lt_min ha ha',?_⟩
  filter_upwards [hg,hlists,hskip,hpartner d hd (min_le_left _ _),self_mem_nhdsWithin]
    with u hg hlists hskip hpartner hu k hk hl hr β hβ σ hσ N t L Z hZ
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hk' := NeZero.pos k
  have hD : 0 < Q/t^2 := by positivity
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  obtain ⟨F,hF,hf⟩ := hg k hl hr β h₁
  obtain ⟨G,hG,hh⟩ := hlists k hk' hl hr β h₂
  let B := toMeasurable lineLaw (F ∪ G)
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hs : F ∪ G ⊆ B := subset_toMeasurable _ _
  have hprice : |linePrice u β| ≤ linePrice u v := by
    rw [linePrice,linePrice,abs_mul,abs_of_pos (by positivity : 0 < (u^3)^((2:ℝ)/5))]
    exact mul_le_mul_of_nonneg_right (h₁.trans hav) (by positivity)
  have hscale := visit_tube_price hu ht rfl hK (h₁.trans ((le_div_iff₀' hK).mpr hKa))
  let A (l r : ℕ) (a : VisitFlag k l r) (p : Path × Path) (U : Finset (Fin k)) :=
    p ∉ B ∧ p ∉ Z ∧
    visitSource u (Q/t^2) K J H κ (n*t) (ε*t) β σ N P a p U
  have hm (l r) (a : VisitFlag k l r) U : MeasurableSet {p | A l r a p U} :=
    hB.compl.inter (hZ.compl.inter (measurableSet_visitSource ..))
  have hcert (l r : ℕ) (hl : 1 ≤ l) (hr : 1 ≤ r) (hl' : (l:ℝ) ≤ d*t)
      (hr' : (r:ℝ) ≤ d*t) (a : VisitFlag k l r) p U (h : A l r a p U) :
      visitCertified u t (Q/t^2) K (n*t*J) H κ (linePrice u v) (ε*L*t) ρ C σ (N-ε*t) β a p U :=
    h.2.2.certify hu hD hJ hσ hprice hscale hl hr hl' hr'
      ((hh p (fun he => h.1 (hs (.inr he)))).mono ht (min_le_right _ _))
      (hf p (fun he => h.1 (hs (.inl he))))
  obtain ⟨E,hE,he⟩ := hpartner A hκ hH hK.le hσ (hcost t ht) hm hcert
  refine ⟨B ∪ E,(measureReal_union_le _ _).trans ?_,?_⟩
  · have heq : lineLaw.real B = lineLaw.real (F ∪ G) := by
      unfold B
      rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    rw [heq]
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add hF hG)) hE).trans_eq (by ring)
  intro p hp hz x y j m hx hy hN
  have h₀ : p ∉ B := fun h => hp (.inl h)
  obtain ⟨l,r,hl,hr,hl',hr',a,U,hU⟩ := (hf p (fun h => h₀ (hs (.inl h)))).source
    hu (by positivity) hD hP hKP hskip hx hy hN
  obtain ⟨w,V,hw,hw'⟩ := he p (fun h => hp (.inr h)) l r hl hr hl' hr' a U ⟨h₀,hz,hU⟩
  refine ⟨w,hw.2.1,?_⟩
  rw [mul_right_comm n J t]
  exact hw'

end OracleCount.GridCone
