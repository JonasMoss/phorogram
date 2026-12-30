module
public import GridCounts.StableVisitPair
public import GridCounts.StableScaleWindow
import Mathlib.Tactic

/-! # Recovering the count gap with prices near the optimal knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose one price scale before seeing the Gaussian sample. Both signs
can be supported on the union of microscopic intervals about the knots
of any zero-price optimum. Count every bin of the resulting minimizers.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visitPair_attained {n : ℕ} {u D : ℝ} {p : Path × Path} {z : ℕ → ℝ} {l : ℕ}
    {P Q : Set ℝ} (hu : 0 < u) (hz : Route (latticeSites 0 u) 0 (u*n) z l)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id 0) z l)
    (hP : visitCover P D z l) (hQ : visitCover Q D z l) (b : ℝ) :
    ∃ x j y m, visitPair n u b D p x j y m ∧
      BestPath (latticeSites 0 u) (visitFee (linePath p) P (-linePrice u b)) x j ∧
      BestPath (latticeSites 0 u) (visitFee (linePath p) Q (linePrice u b)) y m := by
  have attain (F : ℝ → ℝ → ℝ) : ∃ x j, Route (latticeSites 0 u) 0 (u*n) x j ∧
      BestPath (latticeSites 0 u) F x j := by
    have h := hz.minimum (P:=fun _ _ => True) trivial (sampleSites_finite _ _ _ hu) F
    obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp h.1
    refine ⟨x,j,hx,hx.mem,hx.inc,?_⟩
    intro y m h₁ h₂ hm hi
    rw [he]
    exact h.2 (mem_routeCosts.mpr ⟨y,m,⟨h₁.trans hx.left,h₂.trans hx.right,hm,hi⟩,trivial,rfl⟩)
  obtain ⟨x,j,hx,hx'⟩ := attain (visitFee (linePath p) P (-linePrice u b))
  obtain ⟨y,m,hy,hy'⟩ := attain (visitFee (linePath p) Q (linePrice u b))
  exact ⟨x,j,y,m,⟨hx,hy,z,l,P,Q,hz,hb,hP,hQ,hx',hy'⟩,hx',hy'⟩

theorem stable_visit_profile {R ε q r : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q)
    (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ B > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) r, ∃ N : ℕ, ∃ a₀ > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
      ∀ a ∈ Set.Ioc (0:ℝ) a₀, ∃ i < N,
        let h := ρ^i*a
        let t := (1/u)^((1:ℝ)/5)
        let L := (n:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ b ∈ Icc (r*h) (h/2), ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄,
            visitPair n u b (B/t^2) p x j y m →
            pairExcess n u p x j y m ≤ b*ε*L*u ∧
              |((j:ℝ)-m) - lineBinsGap n u h p| ≤ ε*L*t := by
  obtain ⟨B,hB,a₀,ha₀,hf⟩ := stable_visit_pair hR (by positivity : 0 < ε/4) (half_pos hq)
  obtain ⟨ρ,hρ,N,he⟩ := stable_scale_pair hε (half_pos hq) hr
  have hr₁ : r ≤ 1 := by linarith
  rw [min_eq_left hr₁] at hρ
  refine ⟨B,hB,ρ,hρ,N,min a₀ 1,lt_min ha₀ one_pos,?_⟩
  filter_upwards [hf,he] with u hf he n hn hl hR₁ a ha
  obtain ⟨i,hi,h⟩ := he n hn hl a ⟨ha.1,ha.2.trans (min_le_right _ _)⟩
  refine ⟨i,hi,?_⟩
  intro h' t L
  obtain ⟨F,hF,hf⟩ := hf n hn hl hR₁
  obtain ⟨E,hE,he⟩ := h
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp b hb x j y m hpair
  have hpos : 0 < h' := mul_pos (pow_pos hρ.1 i) ha.1
  have hb₀ := (mul_pos hr hpos).trans_le hb.1
  have hb₁ : b ≤ a₀ := hb.2.trans ((half_le_self hpos.le).trans
    ((mul_le_of_le_one_left ha.1.le (pow_le_one₀ hρ.1.le (hρ.2.le.trans hr₁))).trans
      (ha.2.trans (min_le_left _ _))))
  exact he p (fun h => hp (.inl h)) b hb (hf p (fun h => hp (.inr h)) b ⟨hb₀.le,hb₁⟩ hpair)

end OracleCount.GridCone
