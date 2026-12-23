module

public import Threshold.Cells
public import Threshold.Gain
public import GridH1.FewLoss
import Mathlib.Tactic

/-! # The exceptional cells

A partition with few bins and small excess is given, and finitely many intervals p on which f' is
close to a slope a p. All but few cells of a longer interval either miss all p, or miss one of the
levels b and -b. The exceptional cells are of five kinds: close to a knot, close to an end of some
p, inside bins with a profitable split, inside the sets where f' is not close to a p at all scales,
and close to an end of p inside a bin that is not contained in p. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T b c lo hi l r h : ℝ} {N : ℕ}
  {x : ℕ → ℝ}

theorem not_near {e t h : ℝ} (hn : ¬ e ∈ Ioc (t-h) (t+2*h)) : e ≤ t-h ∨ t+2*h < e := by
  by_contra! hc; exact hn ⟨hc.1, hc.2⟩

/-- A cell that is not close to an end of a bin lies well inside one bin. -/
theorem cell_bin (hD : Dens f g) (s : Spot f lo hi l r) (hhi : ∀ z, f z ≤ hi)
    (k : Cuts f l r h N x) (hh : 0 < h) (hB : FreePartition B) {j : ℕ} (hj : j < N)
    (hn : ∀ e ∈ endsOf B, ¬ prim f e ∈ Ioc (prim f l+j*h-h) (prim f l+j*h+2*h)) :
    ∃ β ∈ B, ∀ y ∈ Ioc (x j) (x (j+1)), h/hi ≤ y - β.1 ∧ h/hi ≤ β.2 - y := by
  have h1 := k.length hD s hhi hh hj
  have m1 := k.mem j hj.le
  have m2 := k.mem (j+1) hj
  have t1 := k.time j hj.le
  have t2 := k.time (j+1) hj
  push_cast at t2
  obtain ⟨β, hβ, h2, h3⟩ := hB.covers (x j) ⟨s.left.trans m1.1, h1.1.trans_le (m2.2.trans s.right)⟩
  have p1 := hD.mono h2
  have p2 := hD.mono h3.le
  refine ⟨β, hβ, fun y hy => ?_⟩
  have p3 := hD.mono hy.1.le
  have p4 := hD.mono hy.2
  have q1 : prim f β.1 ≤ prim f l+j*h-h := by
    rcases not_near (hn _ (fst_endsOf hβ)) with h4 | h4
    · exact h4
    · linarith
  have q2 : prim f l+j*h+2*h < prim f β.2 := by
    rcases not_near (hn _ (snd_endsOf hβ)) with h4 | h4
    · linarith
    · exact h4
  constructor
  · rw [div_le_iff₀' s.hi_pos]
    have h5 : β.1 ≤ y := h2.trans hy.1.le
    linarith [time_le hD hhi h5]
  · rw [div_le_iff₀' s.hi_pos]
    have h5 : y ≤ β.2 := by
      by_contra! h6
      have := hD.mono h6.le
      linarith
    linarith [time_le hD hhi h5]

/-- A cell that meets p and is not close to an end of p lies inside p. -/
theorem cell_inside (hD : Dens f g) (s : Spot f lo hi l r) (k : Cuts f l r h N x) (hh : 0 < h)
    {j : ℕ} (hj : j < N) {p : ℝ × ℝ} {y : ℝ} (hy : y ∈ Ioc (x j) (x (j+1))) (hp : y ∈ Icc p.1 p.2)
    (h1 : ¬ prim f p.1 ∈ Ioc (prim f l+j*h-h) (prim f l+j*h+2*h))
    (h2 : ¬ prim f p.2 ∈ Ioc (prim f l+j*h-h) (prim f l+j*h+2*h)) :
    p.1 < x j ∧ x (j+1) < p.2 := by
  have t1 := k.time j hj.le
  have t2 := k.time (j+1) hj
  push_cast at t2
  have p1 := hD.mono hp.1
  have p2 := hD.mono hp.2
  have p3 := hD.mono hy.1.le
  have p4 := hD.mono hy.2
  constructor
  · rw [← hD.lt_iff (s.fpos (k.mem j hj.le)), t1]
    rcases not_near h1 with h4 | h4 <;> linarith
  · rw [← hD.lt_iff' (s.fpos (k.mem (j+1) hj)), t2]
    rcases not_near h2 with h4 | h4 <;> linarith

/-- The part of a bin on which f' is close to a slope is short if the loss is small. -/
theorem part_short (hD : Dens f g) (hB : FreePartition B) {β : ℝ × ℝ} (hβ : β ∈ B) {a u v m Λ : ℝ}
    (hu : β.1 ≤ u) (huv : u < v) (hv : v ≤ β.2) (hc : 0 < c) (ha : c ≤ |a|)
    (hs : NearSlope g a u v) (hl : lossOf f X B ≤ Λ) (hm0 : 0 ≤ m) (hm : 32*Λ/c^2 ≤ m^3) :
    v - u ≤ m := by
  have h1 := GridH1.slope_loss hD huv hs (sampleHeight X β.1 β.2)
  have hnn (d : ℝ × ℝ) (hd : d ∈ B) : 0 ≤ binLossOf f X d.1 d.2 :=
    intervalIntegral.integral_nonneg (hB.proper d hd).2.1.le fun _ _ => sq_nonneg _
  have h2 : (∫ z in u..v, (f z - sampleHeight X β.1 β.2)^2) ≤ binLossOf f X β.1 β.2 := by
    refine intervalIntegral.integral_mono_interval hu huv.le hv
      (ae_of_all _ fun _ => sq_nonneg _) ?_
    exact ((hD.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  have h3 : binLossOf f X β.1 β.2 ≤ lossOf f X B :=
    Finset.single_le_sum (f := fun d : ℝ × ℝ => binLossOf f X d.1 d.2) hnn hβ
  have h4 : c^2 ≤ a^2 := by rw [← sq_abs a]; gcongr
  have h5 : 0 < v - u := sub_pos.mpr huv
  have h6 : c^2*(v-u)^3 ≤ 32*Λ := by
    have : c^2*(v-u)^3 ≤ a^2*(v-u)^3 := by gcongr
    linarith
  have h7 : (v-u)^3 ≤ m^3 := by
    refine le_trans ?_ hm
    rw [le_div_iff₀ (by positivity)]; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) hm0 h7

/-- Section 3.6 of the note. The five terms of the bound belong to the five kinds of cells. -/
theorem bad_cells (hD : Dens f g) (s : Spot f lo hi l r) (hhi : ∀ z, f z ≤ hi)
    (k : Cuts f l r h N x) (hh : 0 < h) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hc : 0 < c) (hbT : 2 ≤ b*T)
    (hb : b + 1/T ≤ c*(T*(h/hi))^2/4)
    {K η : ℝ} (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q) (hl : n*lossOf f X B ≤ n*K + η*T)
    {Λ m : ℝ} (hΛ : lossOf f X B ≤ Λ) (hm0 : 0 ≤ m) (hm : 32*Λ/c^2 ≤ m^3)
    (G : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) (O : ℝ × ℝ → Set ℝ)
    (ha : ∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|)
    (hO : ∀ p ∈ G, Calm g (a p) p.1 p.2 (O p)) {M : ℝ}
    (hOf : volume (⋃ p ∈ G, O p) ≠ ⊤) (hOm : volume.real (⋃ p ∈ G, O p) ≤ M) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ 6*B.card + 6*G.card + 8*η/(b*c)/(h/hi) + M/(h/hi) +
        2*G.card*m/(h/hi) ∧
      ∀ j ∉ J, j < N → (∀ i, prim f (X i) ∈ cell (prim f l) h j → X i ∉ ⋃ p ∈ G, Icc p.1 p.2) ∨
        NoLevel f X B b T (cell (prim f l) h j) ∨ NoLevel f X B (-b) T (cell (prim f l) h j) := by
  classical
  have hρ : 0 < h/hi := div_pos hh s.hi_pos
  let near (E : Finset ℝ) (j : ℕ) : Prop :=
    ∃ e ∈ E.image (prim f), e ∈ Ioc (prim f l+j*h-h) (prim f l+j*h+2*h)
  let F := B.filter fun e => Gains g X B T b c (h/hi) e
  let E₃ : Set ℝ := ⋃ e ∈ F, Ioc e.1 e.2
  let E₄ : Set ℝ := ⋃ p ∈ G, O p
  let E₅ : Set ℝ := ⋃ p ∈ G, (Ioc p.1 (p.1+m) ∪ Ioc (p.2-m) p.2)
  let J₁ := (Finset.range N).filter (near (endsOf B))
  let J₂ := (Finset.range N).filter (near (endsOf G))
  let I (E : Set ℝ) := (Finset.range N).filter fun j => Ioc (x j) (x (j+1)) ⊆ E
  have cnear (E : Finset ℝ) : ((Finset.range N).filter (near E)).card ≤ 3*E.card :=
    (cells_near _ hh (prim f l) fun j hj => (Finset.mem_filter.mp hj).2).trans
      (Nat.mul_le_mul_left _ Finset.card_image_le)
  have cin (E : Set ℝ) (hE : volume E ≠ ⊤) : ((I E).card:ℝ) ≤ volume.real E/(h/hi) :=
    k.card_le hD s hhi hh hE fun j hj =>
      ⟨Finset.mem_range.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  have c1 : (J₁.card:ℝ) ≤ 6*B.card := by
    have h1 := cnear (endsOf B)
    have h2 := endsOf_card B
    have : J₁.card ≤ 6*B.card := by simp only [J₁]; omega
    exact_mod_cast this
  have c2 : (J₂.card:ℝ) ≤ 6*G.card := by
    have h1 := cnear (endsOf G)
    have h2 := endsOf_card G
    have : J₂.card ≤ 6*G.card := by simp only [J₂]; omega
    exact_mod_cast this
  have c3 : ((I E₃).card:ℝ) ≤ 8*η/(b*c)/(h/hi) := by
    have hfin : volume E₃ ≠ ⊤ :=
      (measure_biUnion_lt_top F.finite_toSet fun e _ => by simp).ne
    refine (cin E₃ hfin).trans (div_le_div_of_nonneg_right ?_ hρ.le)
    refine (measureReal_biUnion_finset_le F _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_))
      (gaining_length hD hB hX hT hn hc hρ hbT hb hK hl (Finset.filter_subset _ _)
        fun e he => (Finset.mem_filter.mp he).2)
    exact Real.volume_real_Ioc_of_le (hB.proper e (Finset.mem_filter.mp he).1).2.1.le
  have c4 : ((I E₄).card:ℝ) ≤ M/(h/hi) :=
    (cin E₄ hOf).trans (div_le_div_of_nonneg_right hOm hρ.le)
  have c5 : ((I E₅).card:ℝ) ≤ 2*G.card*m/(h/hi) := by
    have hfin : volume E₅ ≠ ⊤ :=
      (measure_biUnion_lt_top G.finite_toSet fun p _ => measure_union_lt_top (by simp) (by simp)).ne
    refine (cin E₅ hfin).trans (div_le_div_of_nonneg_right ?_ hρ.le)
    refine (measureReal_biUnion_finset_le G _).trans ?_
    refine (Finset.sum_le_card_nsmul G _ (2*m) fun p _ => ?_).trans
      (le_of_eq (by rw [nsmul_eq_mul]; ring))
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ioc_of_le (by linarith)]
    linarith
  refine ⟨J₁ ∪ J₂ ∪ I E₃ ∪ I E₄ ∪ I E₅, ?_, fun j hj hjN => ?_⟩
  · have u1 := Finset.card_union_le (J₁ ∪ J₂ ∪ I E₃ ∪ I E₄) (I E₅)
    have u2 := Finset.card_union_le (J₁ ∪ J₂ ∪ I E₃) (I E₄)
    have u3 := Finset.card_union_le (J₁ ∪ J₂) (I E₃)
    have u4 := Finset.card_union_le J₁ J₂
    have : (J₁ ∪ J₂ ∪ I E₃ ∪ I E₄ ∪ I E₅).card ≤
        J₁.card + J₂.card + (I E₃).card + (I E₄).card + (I E₅).card := by omega
    have : ((J₁ ∪ J₂ ∪ I E₃ ∪ I E₄ ∪ I E₅).card:ℝ) ≤
        J₁.card + J₂.card + (I E₃).card + (I E₄).card + (I E₅).card := by exact_mod_cast this
    linarith
  · simp only [Finset.mem_union, not_or] at hj
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hj
    have hjr := Finset.mem_range.mpr hjN
    have out {E : Set ℝ} (hE : j ∉ I E) : ∃ y ∈ Ioc (x j) (x (j+1)), y ∉ E := by
      by_contra! h1; exact hE (Finset.mem_filter.mpr ⟨hjr, h1⟩)
    have far {E : Finset ℝ} (hE : j ∉ (Finset.range N).filter (near E)) (e) (he : e ∈ E) :
        ¬ prim f e ∈ Ioc (prim f l+j*h-h) (prim f l+j*h+2*h) := fun h1 =>
      hE (Finset.mem_filter.mpr ⟨hjr, _, Finset.mem_image_of_mem _ he, h1⟩)
    refine or_iff_not_imp_left.mpr fun hmeet => ?_
    push Not at hmeet
    obtain ⟨i, hi1, hi2⟩ := hmeet
    obtain ⟨p, hp, hip⟩ := mem_iUnion₂.mp hi2
    rw [k.cell_iff hD s hjN] at hi1
    obtain ⟨g1, g2⟩ := cell_inside hD s k hh hjN hi1 hip (far n2 _ (fst_endsOf hp))
      (far n2 _ (snd_endsOf hp))
    obtain ⟨β, hβ, hin⟩ := cell_bin hD s hhi k hh hB hjN (far n1)
    have hlt := (k.length hD s hhi hh hjN).1
    obtain ⟨y, hy, hyO⟩ := out n4
    have hyO' : y ∉ O p := fun h1 => hyO (mem_iUnion₂.mpr ⟨p, hp, h1⟩)
    obtain ⟨hp12, hca⟩ := ha p hp
    have ha0 : 0 < |a p| := hc.trans_le hca
    have hr1 := (hin _ (right_mem_Ioc.mpr hlt)).2
    -- points of the cell close to its left end
    have hl1 : β.1 ≤ x j := by
      by_contra! h1
      have h2 : min β.1 (x (j+1)) ∈ Ioc (x j) (x (j+1)) := ⟨lt_min h1 hlt, min_le_right _ _⟩
      linarith [(hin _ h2).1, min_le_left β.1 (x (j+1))]
    have near' {u v : ℝ} (hu : p.1 ≤ u) (hu' : u ≤ x j) (hv : v ≤ p.2) (hv' : x (j+1) ≤ v) :
        NearSlope g (a p) u v := by
      refine (hO p hp y hyO' u v hu (hu'.trans hy.1.le) (hy.2.trans hv') hv).trans ?_
      have : 0 ≤ v - u := by linarith
      gcongr; norm_num
    obtain ⟨z, hz, hzE⟩ := out n5
    have hsub1 : p.1 ≤ β.1 := by
      by_contra! h1
      have h2 := part_short (u := p.1) (v := min β.2 p.2) hD hB hβ h1.le
        (lt_min (by linarith) hp12) (min_le_left _ _) hc hca
        (near' le_rfl g1.le (min_le_right _ _) (le_min (by linarith) g2.le)) hΛ hm0 hm
      have h3 : x (j+1) ≤ min β.2 p.2 := le_min (by linarith) g2.le
      exact hzE (mem_iUnion₂.mpr ⟨p, hp, .inl ⟨g1.trans hz.1, by linarith [hz.2]⟩⟩)
    have hsub2 : β.2 ≤ p.2 := by
      by_contra! h1
      have h2 := part_short (u := β.1) (v := p.2) hD hB hβ le_rfl (by linarith) h1.le hc hca
        (near' hsub1 hl1 le_rfl g2.le) hΛ hm0 hm
      exact hzE (mem_iUnion₂.mpr ⟨p, hp, .inr ⟨by linarith [hz.1], hz.2.trans g2.le⟩⟩)
    have hns := near' hsub1 hl1 hsub2 (by linarith)
    have hng : ¬ Gains g X B T b c (h/hi) β := fun h1 => by
      refine n3 (Finset.mem_filter.mpr ⟨hjr, fun z hz => ?_⟩)
      refine mem_iUnion₂.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, h1⟩, ?_⟩
      have := hin z hz
      exact ⟨by linarith, by linarith⟩
    have hlev (i') (hi' : prim f (X i') ∈ cell (prim f l) h j) : ¬ AtLevel X B b T (a p) (X i') :=
      fun h1 => by
        rw [k.cell_iff hD s hjN] at hi'
        exact hng ⟨a p, X i', hca, hns, (hin _ hi').1, (hin _ hi').2, h1⟩
    rcases lt_or_gt_of_ne (abs_pos.mp ha0) with h0 | h0
    · exact .inl fun i' hi' h1 => hlev i' hi' (.inr ⟨h0, h1⟩)
    · exact .inr fun i' hi' h1 => hlev i' hi' (.inl ⟨h0, h1⟩)

end OracleCount.Threshold
