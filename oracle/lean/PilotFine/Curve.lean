module

public import PilotFine.Few
public import PilotFine.Gap
public import GridH1.VisitCells
public import GridH1.UniformCells
public import LineUpper.Consec

/-! # The curve of a best fit to a pilot has few cells of large energy

Cut the bins of a best fit B at the 2^d + 1 points z i with F(z i) = i 2^(-d). In the interval from
z i to z (i+1) the new partition has at most three gaps: from z i to the first knot of B, from there
to the last knot of B, and from there to z (i+1). The outer gaps are single bins. In the middle gap
B is best for the pilot, so its histogram is close to one bin. Now `gap_cells` counts the cells of
large energy in each gap. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1 SharpRisk
variable {f g φ t : ℝ → ℝ} {lam hi T : ℝ} {n G d J : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The histogram as a curve in probability time, with a local bound for its energy. -/
theorem local_curve (hf : PosDens f g lam) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) {allowed : ℝ → Prop} (hB : PartitionOn allowed B) :
    ∃ v : ℝ → ℝ, (∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → HasEnergyOn v (prim f l) (prim f r)
        ((n:ℝ)*(∫ z in l..r, (histogram X B z - f z)^2)/lam)) ∧
      ∀ e ∈ B, √(n:ℝ)*v (prim f e.1) = before (times f X) (prim f e.1) - (n:ℝ)*prim f e.1 := by
  obtain ⟨hi, s⟩ := hf.spot
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  refine ⟨fun t => curve f X B T 0 1 (T*t)/√T, fun l r hl hlr hr => ?_, fun e he => ?_⟩
  · have hu := s.curve_energy (X := X) hf.toDens hT hn hB hl hlr hr
    refine ⟨hu.nonneg, fun {ι} _ {p q} h => ?_⟩
    have h' : DisjointIntervals (T*prim f l) (T*prim f r) (fun i => T*p i) (fun i => T*q i) := by
      refine ⟨fun i => mul_le_mul_of_nonneg_left (h.left i) hT.le,
        fun i => mul_lt_mul_of_pos_left (h.lt i) hT,
        fun i => mul_le_mul_of_nonneg_left (h.right i) hT.le, fun i j hij => ?_⟩
      exact (h.sep hij).imp (fun h => mul_le_mul_of_nonneg_left h hT.le)
        fun h => mul_le_mul_of_nonneg_left h hT.le
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (hu.bound h')
    have h1 : 0 < q i - p i := sub_pos.mpr (h.lt i)
    rw [← sub_div, div_pow, sq_sqrt hT.le, ← mul_sub, div_div]
  · have hL : e.1 ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h₁, h₂, h₃⟩ := hB.proper _ he
      exact ⟨h₁, h₂.le.trans h₃⟩
    have hsf : √(n:ℝ) = T*√T := by
      rw [hn, show T^3 = T^2*T by ring, sqrt_mul (sq_nonneg _), sqrt_sq hT.le]
    simp only
    rw [before_times hf X (by exact_mod_cast hn0), s.curve_eq hf.toDens hT hL,
      hB.integral_eq_fittedCDF (fun i => (hX i).1.le) he ⟨le_rfl, (hB.proper _ he).2.1.le⟩,
      fittedCDF, sub_self, zero_mul, add_zero, hsf]
    have : √T ≠ 0 := (sqrt_pos.mpr hT).ne'
    field_simp
    rw [hn]; ring

theorem cell_inside {d j i k : ℕ} (h : k/2^j = i) :
    left d i ≤ left (d+j) k ∧ right (d+j) k ≤ right d i := by
  have e : (2^j:ℝ)*width (d+j) = width d := by
    unfold width; rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
  have h2 : 0 < 2^j := by positivity
  have hw := (width_pos (d+j)).le
  subst h
  constructor
  · unfold left
    rw [← e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self k _) hw
  · unfold right left
    rw [← e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw
    have := Nat.lt_div_mul_add (a := k) h2
    exact_mod_cast (by rw [add_mul, one_mul]; exact this : k+1 ≤ (k/2^j+1)*2^j)

/-- At most one cell of a given depth has a given point inside. -/
theorem straddle_card {N : ℕ} (S : Finset ℕ) (y : ℝ)
    (h : ∀ k ∈ S, left N k < y ∧ y < right N k) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hne
  have key (a b : ℕ) (h1 : y < right N a) (h2 : left N b < y) (hab : a < b) : False := by
    have : right N a ≤ left N b := (left_mono N).monotone hab
    linarith
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact key a b (h a ha).2 (h b hb).1 hab
  · exact key b a (h b hb).2 (h a ha).1 hab

/-- The bound for the cells of one gap in the interval i. -/
def gapBound (lam hi : ℝ) (n d j : ℕ) (I R : ℝ) : ℝ :=
  6*n/lam*((width d/lam)^2*I) + 108*(hi/lam)^2*((21/20:ℝ)^j + R)

theorem refined_few (hf : PosDens f g lam) (s : Spot f lam hi 0 1) (hφ : SqInt φ) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hTd : T ≤ 2^d) {R : ℕ → ℝ} (hR : ∀ i, 0 ≤ R i) (hX : Reg f X)
    (hnoise : ∀ i < 2^d, ∀ j ≤ J, ∀ u u', left d i ≤ u → u ≤ u' → u' ≤ right d i →
      u' - u ≤ width (d+j) →
      (disc f X u' - disc f X u)^2 ≤ 9*((21/20:ℝ)^j + R i)*((n:ℝ)*width (d+j)))
    (ht : Continuous t) (hs : SlopeBound φ t) (hB : GridFit t X G B) :
    ∃ v, Few v d J (2*2^d + 18*(4*(∫ x in (0:ℝ)..1, φ x ^ 2) + ∫ x in (0:ℝ)..1, g x ^ 2)/lam^3*T +
        324*(hi/lam)^2*(2^d + ∑ i ∈ Finset.range (2^d), R i)) ∧
      Knots f X v ((posKnots B).image (prim f)) := by
  have hlam := hf.pos
  have hhi := s.hi_pos
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn' : 0 < n := by exact_mod_cast hn0
  have hG : 0 < G := gridFit_pos hB
  have hX0 : ∀ i, 0 ≤ X i := fun i => (hX.mem i).1.le
  let z (i : ℕ) : ℝ := hf.quant (left d i)
  have hzm : StrictMono z := hf.quant.strictMono.comp (left_mono d)
  have hFz (i) : prim f (z i) = left d i := hf.prim_quant _
  have hz0 : z 0 = 0 := by
    have : left d 0 = prim f 0 := by rw [prim_zero]; simp [left]
    simp only [z, this, hf.quant_prim]
  have hz1 : z (2^d) = 1 := by
    have : left d (2^d) = prim f 1 := by rw [hf.prim_one]; exact width_mul d
    simp only [z, this, hf.quant_prim]
  let L := B.image Prod.fst
  let Z := (Finset.range (2^d+1)).image z
  let E := L ∪ Z
  have hL (x) (hx : x ∈ L) : x ∈ Ico (0:ℝ) 1 ∧ IsKnot B x := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p1, p2, p3⟩ := hB.1.proper e he
    exact ⟨⟨p1, p2.trans_le p3⟩, GridGeneral.knot_left hB.1 (r := e.2) he⟩
  have hLk (x) (hx : x ∈ Ico (0:ℝ) 1) (hk : IsKnot B x) : x ∈ L := by
    obtain ⟨e, he, h1⟩ := hB.1.covers x hx
    exact Finset.mem_image.mpr ⟨e, he, h1.1.eq_or_lt.resolve_right fun h => h1.2.not_ge (hk e he h)⟩
  have hZE (i) (hi : i ≤ 2^d) : z i ∈ E := Finset.mem_union_right _
    (Finset.mem_image_of_mem z (Finset.mem_range_succ_iff.mpr hi))
  have hLE (x) (hx : x ∈ L) : x ∈ E := Finset.mem_union_left _ hx
  have hzI (i) (hi : i ≤ 2^d) : 0 ≤ z i ∧ z i ≤ 1 :=
    ⟨hz0 ▸ hzm.monotone (Nat.zero_le i), hz1 ▸ hzm.monotone hi⟩
  have hE01 (x) (hx : x ∈ E) : 0 ≤ x ∧ x ≤ 1 := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨(hL x h).1.1, (hL x h).1.2.le⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact hzI i (Finset.mem_range_succ_iff.mp hi)
  have hP := consec_patch (hz0 ▸ hZE 0 (Nat.zero_le _)) (hz1 ▸ hZE _ le_rfl) hE01
  have hB' : PartitionOn (fun _ => True) (consec E) := ⟨hP.proper, hP.knots, hP.sep, hP.covers⟩
  set B' := consec E
  obtain ⟨v, hv, hvk⟩ := local_curve hf hX.mem hT hn hB'
  refine ⟨v, fun j hj => ?_, fun y hy => ?_⟩
  swap
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1⟩ := posKnots_mem hB.1 hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have heL : e.1 ∈ L := Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1
    have h3 := hf.strict h0
    have h4 := hf.strict.monotone h1
    rw [prim_zero] at h3
    rw [hf.prim_one] at h4
    refine ⟨⟨h3, h4⟩, ?_⟩
    obtain ⟨e', he', h5⟩ := hB'.covers e.1 (hL _ heL).1
    have h6 : e'.1 = e.1 := by
      rcases (mem_consec.mp he').2.2.2 _ (hLE _ heL) with h | h
      · exact le_antisymm h5.1 h
      · exact absurd h5.2 (not_lt.mpr h)
    rw [← h6]
    exact hvk e' he'
  -- the count at depth d+j
  set Bad := (Finset.range (2^(d+j))).filter fun k =>
    ¬ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1
  let a (k : ℕ) := hf.quant (left (d+j) k)
  let b (k : ℕ) := hf.quant (right (d+j) k)
  have hbad (k) (hk : k ∈ Bad) :
      lam < n*∫ x in a k..b k, (histogram X B' x - f x)^2 := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    by_contra! hle
    apply h2
    have h0 : 0 ≤ a k := by
      have := hf.quant.monotone (left_nonneg (d+j) k)
      rwa [← prim_zero (f := f), hf.quant_prim] at this
    have h3 : b k ≤ 1 := by
      have := hf.quant.monotone (right_le (Finset.mem_range.mp h1))
      rwa [← hf.prim_one, hf.quant_prim] at this
    have h4 := hv (a k) (b k) h0 (hf.quant.strictMono (left_lt_right _ _)).le h3
    simp only [a, b, hf.prim_quant] at h4
    exact h4.mono le_rfl le_rfl ((div_le_one hlam).mpr hle)
  let I (i : ℕ) := 4*(∫ x in z i..z (i+1), φ x ^ 2) + ∫ x in z i..z (i+1), g x ^ 2
  have hwin (i : ℕ) (hid : i < 2^d) : ((Bad.filter fun k => k/2^j = i).card:ℝ) ≤
      2 + 3*gapBound lam hi n d j (I i) (R i) := by
    set S := Bad.filter fun k => k/2^j = i
    have hSB : S ⊆ Bad := Finset.filter_subset _ _
    have hzi := hzI i hid.le
    have hzi' := hzI (i+1) hid
    have hzz : z i < z (i+1) := hzm (Nat.lt_succ_self i)
    have hφ0 : 0 ≤ ∫ x in z i..z (i+1), φ x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hzz.le fun _ => sq_nonneg _
    have hg0 : 0 ≤ ∫ x in z i..z (i+1), g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hzz.le fun _ => sq_nonneg _
    have hRi := hR i
    have hb0 : 0 ≤ gapBound lam hi n d j (I i) (R i) := by
      unfold gapBound; positivity
    have hgap (p q : ℝ) (h1 : z i ≤ p) (hpq : p < q) (h2 : q ≤ z (i+1))
        (hE : ∫ x in p..q, (histogram X B' x - sampleHeight X p q)^2 ≤
          4*((q-p)^2*∫ x in p..q, φ x ^ 2)) (U : Finset ℕ) (hU : U ⊆ Bad)
        (hUI : ∀ k ∈ U, prim f p ≤ left (d+j) k ∧ right (d+j) k ≤ prim f q) :
        (U.card:ℝ) ≤ gapBound lam hi n d j (I i) (R i) := by
      have hp0 := hzi.1.trans h1
      have hq1 := h2.trans hzi'.2
      have hF1 : left d i ≤ prim f p := by rw [← hFz]; exact hf.strict.monotone h1
      have hF2 : prim f q ≤ right d i := by
        change _ ≤ left d (i+1); rw [← hFz]; exact hf.strict.monotone h2
      have hF : prim f q - prim f p ≤ width d := by linarith [right_sub_left d i]
      have hsq : IntervalIntegrable (fun x => histogram X B' x ^ 2) volume 0 1 :=
        (hB'.integrate X (fun a _ => a^2) fun _ => continuous_const).1
      have h3 := gap_cells hf s hn' hp0 hpq hq1
        (restrict_interval (hB'.histogram_integrable X) hp0 hpq.le hq1)
        (restrict_interval hsq hp0 hpq.le hq1) hE hRi hF
        (fun k hk hw => hnoise i hid k (hk.trans hj.le) _ _ hF1 (hf.strict.monotone hpq.le) hF2 hw)
        U fun k hk => ⟨(hUI k hk).1, (hUI k hk).2, hbad k (hU hk)⟩
      refine h3.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
      have hlen : q-p ≤ width d/lam := by
        rw [le_div_iff₀ hlam, mul_comm]
        exact (hf.mass_ge hpq.le).trans hF
      have m1 : ∫ x in p..q, φ x ^ 2 ≤ ∫ x in z i..z (i+1), φ x ^ 2 :=
        intervalIntegral.integral_mono_interval h1 hpq.le h2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hφ.sq _ _)
      have m2 : ∫ x in p..q, g x ^ 2 ≤ ∫ x in z i..z (i+1), g x ^ 2 :=
        intervalIntegral.integral_mono_interval h1 hpq.le h2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hf.sq _ _)
      have m3 : 0 ≤ ∫ x in p..q, φ x ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall hpq.le fun _ => sq_nonneg _
      have m4 : 0 ≤ ∫ x in p..q, g x ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall hpq.le fun _ => sq_nonneg _
      calc _ = (q-p)^2*(4*(∫ x in p..q, φ x ^ 2) + ∫ x in p..q, g x ^ 2) := by ring
        _ ≤ (width d/lam)^2*I i := by
          have h4 : 0 ≤ q-p := (sub_pos.mpr hpq).le
          simp only [I]
          gcongr
    have hbin (p q : ℝ) (h : (p,q) ∈ B') : ∫ x in p..q, (histogram X B' x - sampleHeight X p q)^2 ≤
          4*((q-p)^2*∫ x in p..q, φ x ^ 2) := by
      have hpq : p < q := (hB'.proper _ h).2.1
      have h0 : ∫ x in p..q, (histogram X B' x - sampleHeight X p q)^2 = 0 := by
        rw [intervalIntegral.integral_of_le hpq.le, ← integral_Ico_eq_integral_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        rw [hB'.histogram_eq X h hx]; simp
      rw [h0]
      have := intervalIntegral.integral_nonneg_of_forall (μ := volume) hpq.le
        fun x => sq_nonneg (φ x)
      positivity
    have hin (k) (hk : k ∈ S) : prim f (z i) ≤ left (d+j) k ∧
        right (d+j) k ≤ prim f (z (i+1)) := by
      rw [hFz, hFz]; exact cell_inside (Finset.mem_filter.mp hk).2
    let K := L.filter fun x => z i < x ∧ x < z (i+1)
    have hout (x) (hx : x ∈ E) : x ≤ z i ∨ x ∈ K ∨ z (i+1) ≤ x := by
      by_cases h1 : x ≤ z i
      · exact .inl h1
      by_cases h2 : z (i+1) ≤ x
      · exact .inr (.inr h2)
      right; left
      push Not at h1 h2
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_filter.mpr ⟨h, h1, h2⟩
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp h
        have g1 := hzm.lt_iff_lt.mp h1
        have g2 := hzm.lt_iff_lt.mp h2
        omega
    rcases K.eq_empty_or_nonempty with hK | hK
    · have hmem : (z i, z (i+1)) ∈ B' := mem_consec.mpr ⟨hZE i hid.le, hZE (i+1) hid, hzz,
        fun x hx => by
          rcases hout x hx with h | h | h
          · exact .inl h
          · rw [hK] at h; simp at h
          · exact .inr h⟩
      have := hgap _ _ le_rfl hzz le_rfl (hbin _ _ hmem) S hSB hin
      linarith
    let p := K.min' hK
    let q := K.max' hK
    have hpK : p ∈ K := K.min'_mem hK
    have hqK : q ∈ K := K.max'_mem hK
    obtain ⟨hpL, hp1, hp2⟩ := Finset.mem_filter.mp hpK
    obtain ⟨hqL, hq1, hq2⟩ := Finset.mem_filter.mp hqK
    have hpq : p ≤ q := K.min'_le _ hqK
    have m1 : (z i, p) ∈ B' := mem_consec.mpr ⟨hZE i hid.le, hLE _ hpL, hp1, fun x hx => by
      rcases hout x hx with h | h | h
      · exact .inl h
      · exact .inr (K.min'_le _ h)
      · exact .inr (hp2.le.trans h)⟩
    have m2 : (q, z (i+1)) ∈ B' := mem_consec.mpr ⟨hLE _ hqL, hZE (i+1) hid, hq2, fun x hx => by
      rcases hout x hx with h | h | h
      · exact .inl (h.trans hq1.le)
      · exact .inl (K.le_max' _ h)
      · exact .inr h⟩
    let S₁ := S.filter fun k => right (d+j) k ≤ prim f p
    let S₂ := S.filter fun k => prim f p ≤ left (d+j) k ∧ right (d+j) k ≤ prim f q
    let S₃ := S.filter fun k => prim f q ≤ left (d+j) k
    let S₄ := S.filter fun k => left (d+j) k < prim f p ∧ prim f p < right (d+j) k
    let S₅ := S.filter fun k => left (d+j) k < prim f q ∧ prim f q < right (d+j) k
    have hsub : S ⊆ S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅))) := by
      intro k hk
      simp only [S₁, S₂, S₃, S₄, S₅, Finset.mem_union, Finset.mem_filter, hk, true_and]
      by_contra hnot
      simp only [not_or, not_and, not_le, not_lt] at hnot
      obtain ⟨n1, n2, n3, n4, n5⟩ := hnot
      have g1 : prim f p ≤ left (d+j) k := by
        by_contra! h; linarith [n4 h]
      linarith [n2 g1, n5 n3]
    have hsubS (U : Finset ℕ) (hU : U ⊆ S) : U ⊆ Bad := hU.trans hSB
    have c1 : (S₁.card:ℝ) ≤ gapBound lam hi n d j (I i) (R i) :=
      hgap _ _ le_rfl hp1 hp2.le (hbin _ _ m1) S₁ (hsubS _ (Finset.filter_subset _ _))
        fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
          exact ⟨(hin k h1).1, h2⟩
    have c3 : (S₃.card:ℝ) ≤ gapBound lam hi n d j (I i) (R i) :=
      hgap _ _ hq1.le hq2 le_rfl (hbin _ _ m2) S₃ (hsubS _ (Finset.filter_subset _ _))
        fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
          exact ⟨h2, (hin k h1).2⟩
    have c4 : (S₄.card:ℝ) ≤ 1 := by
      exact_mod_cast straddle_card S₄ _ fun k hk => (Finset.mem_filter.mp hk).2
    have c5 : (S₅.card:ℝ) ≤ 1 := by
      exact_mod_cast straddle_card S₅ _ fun k hk => (Finset.mem_filter.mp hk).2
    have c2 : (S₂.card:ℝ) ≤ gapBound lam hi n d j (I i) (R i) := by
      rcases hpq.eq_or_lt with he | hlt
      · have : S₂ = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k _ h => ?_
          rw [← he] at h
          linarith [h.1, h.2, left_lt_right (d+j) k]
        rw [this, Finset.card_empty, Nat.cast_zero]; exact hb0
      · refine hgap p q hp1.le hlt hq2.le ?_ S₂ (hsubS _ (Finset.filter_subset _ _))
          fun k hk => (Finset.mem_filter.mp hk).2
        have hnear := fit_near ht hs hφ hB hX0 (hL _ hpL).1.1 hlt (hL _ hqL).1.2 (hL _ hpL).2
          (hL _ hqL).2
        refine le_of_eq_of_le ?_ hnear
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
        have hx01 : x ∈ Ico (0:ℝ) 1 := ⟨(hL _ hpL).1.1.trans hx.1, hx.2.trans (hL _ hqL).1.2⟩
        obtain ⟨e, he, hxe⟩ := hB.1.covers x hx01
        have e1 : p ≤ e.1 := by
          by_contra! h
          exact absurd (hxe.2.trans_le ((hL _ hpL).2 e he h)) (not_lt.mpr hx.1)
        have e2 : e.2 ≤ q := (hL _ hqL).2 e he (hxe.1.trans_lt hx.2)
        have e3 := (hB.1.proper e he).2.1
        have e2L : e.2 ∈ L := hLk _ ⟨(hB.1.proper e he).1.trans e3.le,
          e2.trans_lt (hL _ hqL).1.2⟩ (GridGeneral.knot_right hB.1 (l := e.1) he)
        have heB : e ∈ B' := by
          refine mem_consec.mpr ⟨hLE _ (Finset.mem_image_of_mem _ he), hLE _ e2L, e3,
            fun y hy => ?_⟩
          rcases hout y hy with h | h | h
          · exact .inl (h.trans (hp1.le.trans e1))
          · rcases le_or_gt y e.1 with h' | h'
            · exact .inl h'
            · exact .inr ((hL y (Finset.mem_filter.mp h).1).2 e he h')
          · exact .inr (e2.trans (hq2.le.trans h))
        simp only [hB'.histogram_eq X heB hxe, hB.1.histogram_eq X he hxe]
    have hc : (S.card:ℝ) ≤ S₁.card + (S₂.card + (S₃.card + (S₄.card + S₅.card))) := by
      have u1 := Finset.card_le_card hsub
      have u2 := Finset.card_union_le S₁ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅)))
      have u3 := Finset.card_union_le S₂ (S₃ ∪ (S₄ ∪ S₅))
      have u4 := Finset.card_union_le S₃ (S₄ ∪ S₅)
      have u5 := Finset.card_union_le S₄ S₅
      exact_mod_cast (by omega : S.card ≤ S₁.card + (S₂.card + (S₃.card + (S₄.card + S₅.card))))
    linarith
  have hfib : (Bad.card:ℝ) = ∑ i ∈ Finset.range (2^d), ((Bad.filter fun k => k/2^j = i).card:ℝ) := by
    rw [← Nat.cast_sum]
    refine congrArg _ (Finset.card_eq_sum_card_fiberwise fun k hk => ?_)
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [pow_add] at h1
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])))
  rw [hfib]
  refine (Finset.sum_le_sum fun i hi => hwin i (Finset.mem_range.mp hi)).trans ?_
  set Φ := ∫ x in (0:ℝ)..1, φ x ^ 2
  set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΦ : 0 ≤ Φ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hI : ∑ i ∈ Finset.range (2^d), I i = 4*Φ+Γ := by
    simp only [I]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      intervalIntegral.sum_integral_adjacent_intervals fun i _ => hφ.sq _ _,
      intervalIntegral.sum_integral_adjacent_intervals fun i _ => hf.sq _ _, hz0, hz1]
  set Rs := ∑ i ∈ Finset.range (2^d), R i
  have hRs : 0 ≤ Rs := Finset.sum_nonneg fun i _ => hR i
  set ρ := (21/20:ℝ)^j
  have hρ : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hsum : ∑ i ∈ Finset.range (2^d), (2 + 3*gapBound lam hi n d j (I i) (R i)) =
      2*2^d + 18*(4*Φ+Γ)/lam^3*(n*width d^2) + 324*(hi/lam)^2*(2^d*ρ+Rs) := by
    unfold gapBound
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hI]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hsum]
  have hw : n*width d^2 ≤ T := by
    have h1 := width_mul d
    push_cast at h1
    have h2 : T*width d ≤ 1 := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hTd (width_pos d).le
    have h3 : 0 ≤ T*width d := mul_nonneg hT.le (width_pos d).le
    rw [hn]
    calc T^3*width d^2 = T*(T*width d)^2 := by ring
      _ ≤ T*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h3 h2) hT.le
      _ = T := mul_one T
  have h2d : (0:ℝ) < 2^d := by positivity
  have t1 : (2:ℝ)*2^d ≤ ρ*(2*2^d) := le_mul_of_one_le_left (by positivity) hρ
  have t2 : 18*(4*Φ+Γ)/lam^3*(n*width d^2) ≤ ρ*(18*(4*Φ+Γ)/lam^3*T) :=
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hρ)
  have t3 : 324*(hi/lam)^2*(2^d*ρ+Rs) ≤ ρ*(324*(hi/lam)^2*(2^d+Rs)) := by
    have : Rs ≤ ρ*Rs := le_mul_of_one_le_left hRs hρ
    calc _ ≤ 324*(hi/lam)^2*(2^d*ρ+ρ*Rs) := by gcongr
      _ = _ := by ring
  exact (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq (by ring))

/-- **One bound for the curves of all pilots.** The variable D has mean of order n^(1/3), and for
almost every sample it controls the best fits to all targets whose slope bound φ has ∫φ² ≤ Φ, at
once. Here φ may depend on the sample too. -/
theorem pilot_curve (hf : PosDens f g lam) {Φ : ℝ} (hΦ : 0 ≤ Φ) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 0 < T → T ≤ 2^d → Scales n T d J →
    ∃ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) ∧ Integrable D (iidLaw (densLaw f) n) ∧
      ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ φ, SqInt φ → ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ Φ →
        ∀ t, Continuous t → SlopeBound φ t → ∀ G B, GridFit t X G B →
        ∃ v, Few v d J (D X) ∧ Knots f X v ((posKnots B).image (prim f)) := by
  obtain ⟨hi, s⟩ := hf.spot
  have hlam := hf.pos
  have hhi := s.hi_pos
  obtain ⟨M, hM, hnoise⟩ := noise_total
  set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨4 + 18*(4*Φ+Γ)/lam^3 + 324*(hi/lam)^2*(2+M), by positivity, ?_⟩
  intro n T d J hT hTd hs
  have := hf.prob
  obtain ⟨R, hR0, hRi, hRm, hRa⟩ := hnoise hf.toDens n T d J hT hs
  have hS (X) : 0 ≤ ∑ i ∈ Finset.range (2^d), R i X := Finset.sum_nonneg fun i _ => hR0 i X
  refine ⟨fun X => 2*2^d + 18*(4*Φ+Γ)/lam^3*T +
    324*(hi/lam)^2*(2^d + ∑ i ∈ Finset.range (2^d), R i X), fun X => by
      have := hS X; positivity,
    (integrable_const _).add (((integrable_const _).add hRi).const_mul _), ?_, ?_⟩
  · have i1 : Integrable (fun X => 2^d + ∑ i ∈ Finset.range (2^d), R i X) (iidLaw (densLaw f) n) :=
      (integrable_const _).add hRi
    rw [integral_add (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_add (integrable_const _) hRi, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    have h1 := hs.root
    have h2 : 324*(hi/lam)^2*(2^d + ∫ X, ∑ i ∈ Finset.range (2^d), R i X ∂iidLaw (densLaw f) n) ≤
        324*(hi/lam)^2*(2*T+M*T) := by gcongr
    linarith
  · filter_upwards [hRa, hf.reg n] with X hX hreg φ hφ hφΦ t ht hst G B hB
    obtain ⟨v, hv, hk⟩ := refined_few hf s hφ hT hs.cube hTd (fun i => hR0 i X) hreg hX ht hst hB
    refine ⟨v, hv.mono ?_, hk⟩
    gcongr

end OracleCount.PilotFine
