import TameRate.Sing

/-! # The special places of a density

`Places f E` says that f is differentiable with a monotone derivative between the points of the finite set E, and that
each side of each of these points is mild or a pole. Then one distance r and one constant K do for all of them
(`Places.scale`). Definable densities in L² have such places (`places_tame`), and so does the pole (`places_pow`). -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {E : Finset ℝ} {s : Bool} {p R r k C K x y : ℝ}

structure Places (f : ℝ → ℝ) (E : Finset ℝ) : Prop where
  unit : ∀ p ∈ E, p ∈ Icc (0:ℝ) 1
  zero : (0:ℝ) ∈ E
  one : (1:ℝ) ∈ E
  free : ∀ a b, 0 ≤ a → b ≤ 1 → Disjoint (Ioo a b) (E : Set ℝ) →
    DifferentiableOn ℝ f (Ioo a b) ∧ Mono (deriv f) (Ioo a b)
  kind : ∀ p ∈ E, ∀ s, ∀ R, 0 < R → 0 ≤ lft s p 0 R → rgt s p 0 R ≤ 1 → ∃ r, 0 < r ∧ Kind f s p r

/-- The same with one distance r and one constant K. -/
structure Scaled (f : ℝ → ℝ) (E : Finset ℝ) (r K : ℝ) : Prop where
  pos : 0 < r
  le_one : r ≤ 1
  one_le : 1 ≤ K
  unit : ∀ p ∈ E, p ∈ Icc (0:ℝ) 1
  sep : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → 4*r ≤ |p-q|
  kind : ∀ p ∈ E, ∀ s, 0 ≤ lft s p 0 r → rgt s p 0 r ≤ 1 → Mild f s p r K ∨ PoleAt f s p r K⁻¹
  mid : ∀ x ∈ Ioo (0:ℝ) 1, (∀ p ∈ E, r/4 ≤ |x-p|) → DifferentiableAt ℝ f x ∧ |deriv f x| ≤ K ∧ f x ≤ K
  zero : (0:ℝ) ∈ E
  one : (1:ℝ) ∈ E

theorem Mild.mono (h : Mild f s p R C) (hCK : C ≤ K) : Mild f s p R K := fun y hy => by
  have h2 : 0 ≤ y^(-(1/5):ℝ) := Real.rpow_nonneg hy.1.le _
  have h3 := mul_le_mul_of_nonneg_right hCK h2
  exact ⟨(h y hy).1, (h y hy).2.1.trans h3, (h y hy).2.2.trans h3⟩

theorem PoleAt.lower (h : PoleAt f s p R k) {c : ℝ} (hc : 0 < c) (hck : c ≤ k) : PoleAt f s p R c :=
  ⟨⟨h.pos, h.left, h.right, hc, hck.trans h.kone, h.toSteady.mono, h.diff, h.fpos, fun y hy =>
    ⟨(mul_le_mul_of_nonneg_right hck (h.fpos y hy).le).trans (h.slope y hy).1, (h.slope y hy).2⟩⟩, h.falls⟩

/-- Away from E, f and f' are bounded. -/
theorem Places.mid (h : Places f E) (hr : 0 < r) :
    ∃ C, ∀ x ∈ Ioo (0:ℝ) 1, (∀ p ∈ E, r ≤ |x-p|) → DifferentiableAt ℝ f x ∧ |deriv f x| ≤ C ∧ f x ≤ C := by
  set S : Set ℝ := Icc 0 1 ∩ ⋂ p ∈ E, {x | r ≤ |x-p|} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right <| isClosed_biInter fun p _ =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have key : ∃ C, ∀ x ∈ S, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ C ∧ f x ≤ C := by
    refine hSc.induction_on (p := fun S => ∃ C, ∀ x ∈ S, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ C ∧ f x ≤ C)
      ⟨0, by simp⟩ (fun A B hAB ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hAB hx)⟩) (fun A B ⟨C, hC⟩ ⟨D, hD⟩ =>
      ⟨max C D, fun x hx => ?_⟩) fun x hx => ?_
    · rcases hx with hx | hx
      · obtain ⟨a, b, c⟩ := hC x hx
        exact ⟨a, b.trans (le_max_left _ _), c.trans (le_max_left _ _)⟩
      · obtain ⟨a, b, c⟩ := hD x hx
        exact ⟨a, b.trans (le_max_right _ _), c.trans (le_max_right _ _)⟩
    · obtain ⟨hx1, hx2⟩ := hx
      have hx2 : ∀ p ∈ E, r ≤ |x-p| := by simpa using hx2
      have a0 := hx2 0 h.zero
      have a1 := hx2 1 h.one
      rw [sub_zero, abs_of_nonneg hx1.1] at a0
      rw [abs_of_nonpos (by linarith [hx1.2])] at a1
      have hdis : Disjoint (Ioo (x-r) (x+r)) (E : Set ℝ) := Set.disjoint_left.mpr fun q hq hqE => by
        have h3 := hx2 q hqE
        have : |x-q| < r := abs_lt.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
        linarith
      obtain ⟨b1, b2⟩ := h.free (x-r) (x+r) (by linarith) (by linarith) hdis
      have hd {z} (hz : z ∈ Ioo (x-r) (x+r)) : DifferentiableAt ℝ f z := (b1 z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)
      have m0 : x - r/2 ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
      have m1 : x + r/2 ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
      have mx : x ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
      have hV : ∀ᶠ z in 𝓝 x, z ∈ Ioo (x-r/2) (x+r/2) ∧ f z < f x + 1 :=
        (Filter.eventually_mem_set.mpr (Ioo_mem_nhds (by linarith) (by linarith))).and ((hd mx).continuousAt.eventually_lt_const (by linarith))
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hV, |deriv f (x-r/2)| + |deriv f (x+r/2)| + |f x + 1|, fun z hz => ?_⟩
      obtain ⟨hz, hz2⟩ := hz
      have mz : z ∈ Ioo (x-r) (x+r) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have c0 := abs_nonneg (deriv f (x-r/2))
      have c1 := abs_nonneg (deriv f (x+r/2))
      have c2 := abs_nonneg (f x + 1)
      refine ⟨hd mz, ?_, by linarith [le_abs_self (f x + 1)]⟩
      have d0 := neg_abs_le (deriv f (x-r/2))
      have d1 := neg_abs_le (deriv f (x+r/2))
      have d2 := le_abs_self (deriv f (x-r/2))
      have d3 := le_abs_self (deriv f (x+r/2))
      rcases b2 with b2 | b2
      · have := b2 m0 mz hz.1.le; have := b2 mz m1 hz.2.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have := b2 m0 mz hz.1.le; have := b2 mz m1 hz.2.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun x hx h1 => hC x ⟨⟨hx.1.le, hx.2.le⟩, by simpa using h1⟩⟩

theorem Places.scale (h : Places f E) : ∃ r K, Scaled f E r K := by
  have e1 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ E, ∀ q ∈ E, p ≠ q → 4*r ≤ |p-q| := by
    refine (Finset.eventually_all E).mpr fun p _ => (Finset.eventually_all E).mpr fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => absurd hpq h
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < |p-q|/4 by have := abs_pos.mpr (sub_ne_zero.mpr hpq); linarith)] with r hr _
      linarith [hr.2]
  have e2 : ∀ p ∈ E, ∀ s : Bool, ∃ C, 1 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ lft s p 0 r → rgt s p 0 r ≤ 1 →
      Mild f s p r C ∨ PoleAt f s p r C⁻¹ := by
    intro p hp s
    by_cases hR : ∃ R, 0 < R ∧ 0 ≤ lft s p 0 R ∧ rgt s p 0 R ≤ 1
    · obtain ⟨R, hR, a1, a2⟩ := hR
      obtain ⟨r0, hr0, hk⟩ := h.kind p hp s R hR a1 a2
      rcases hk with ⟨C, hC, hk⟩ | ⟨k, hk⟩
      · refine ⟨max C 1, le_max_right _ _, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hr0] with r hr _ _
        exact Or.inl ((hk.shrink hr.2.le).mono (le_max_left _ _))
      · refine ⟨k⁻¹, (one_le_inv₀ hk.kpos).mpr hk.kone, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hr0] with r hr _ _
        rw [inv_inv]; exact Or.inr (hk.shrink hr.1 hr.2.le)
    · refine ⟨1, le_rfl, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr a1 a2
      exact absurd ⟨r, hr, a1, a2⟩ hR
  choose! C hC1 hC using e2
  have e3 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ E, ∀ s ∈ (Finset.univ : Finset Bool), 0 ≤ lft s p 0 r → rgt s p 0 r ≤ 1 →
      Mild f s p r (C p s) ∨ PoleAt f s p r (C p s)⁻¹ :=
    (Finset.eventually_all E).mpr fun p hp => (Finset.eventually_all _).mpr fun s _ => hC p hp s
  obtain ⟨r, a1, a3, hr⟩ := (e1.and (e3.and (Ioo_mem_nhdsGT zero_lt_one))).exists
  obtain ⟨D, hD⟩ := h.mid (r := r/4) (by linarith [hr.1])
  set K := 1 + |D| + ∑ p ∈ E, ∑ s : Bool, C p s with hK
  have c0 : 0 ≤ ∑ p ∈ E, ∑ s : Bool, C p s :=
    Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun s _ => zero_le_one.trans (hC1 p hp s)
  have cK (p) (hp : p ∈ E) (s) : C p s ≤ K := by
    have b1 : C p s ≤ ∑ s : Bool, C p s :=
      Finset.single_le_sum (fun s _ => zero_le_one.trans (hC1 p hp s)) (Finset.mem_univ s)
    have b2 : ∑ s : Bool, C p s ≤ ∑ p ∈ E, ∑ s : Bool, C p s :=
      Finset.single_le_sum (f := fun p => ∑ s : Bool, C p s)
        (fun p hp => Finset.sum_nonneg fun s _ => zero_le_one.trans (hC1 p hp s)) hp
    linarith [abs_nonneg D]
  refine ⟨r, K, hr.1, hr.2.le, by linarith [abs_nonneg D], h.unit, a1, fun p hp s b1 b2 => ?_, fun x hx h1 => ?_,
    h.zero, h.one⟩
  · have c1 := zero_lt_one.trans_le (hC1 p hp s)
    refine (a3 p hp s (Finset.mem_univ s) b1 b2).imp (·.mono (cK p hp s)) fun h => ?_
    exact h.lower (inv_pos.mpr (c1.trans_le (cK p hp s))) (inv_anti₀ c1 (cK p hp s))
  · obtain ⟨b1, b2, b3⟩ := hD x hx h1
    have := le_abs_self D
    exact ⟨b1, by linarith, by linarith⟩

/-! ### Definable densities, and the pole -/

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]

theorem Piece.le_one (h : Piece f s p R) : R ≤ 1 := by
  have h1 : rgt s p 0 R - lft s p 0 R = R - 0 := rgt_sub_lft
  linarith [h.left, h.right]

theorem places_tame (hL : OMinimal L) (hf : DefinableFun L f) (h : L2Dens f) : ∃ E, Places (cut f) E := by
  have hS := Infinite.cut_sDens h
  have hf := hf.dfun
  have hd := hf.deriv hL
  obtain ⟨E1, hE1⟩ := Shape.mono_pieces hL hf
  obtain ⟨E2, hE2⟩ := Shape.mono_pieces hL hd
  have hP : Pieces f := by
    obtain ⟨F, hF⟩ := Shape.mono_pieces hL (hf.sq hL)
    obtain ⟨G, hG⟩ := Shape.mono_pieces hL ((hf.sq hL).deriv hL)
    refine ⟨E1 ∪ F ∪ G, fun a b _ _ _ h => ?_⟩
    simp only [Finset.coe_union, disjoint_union_right] at h
    exact ⟨(hE1 a b h.1.1).1, (hF a b h.1.2).2, (hG a b h.2).2⟩
  have hfree : ∀ a b, 0 ≤ a → b ≤ 1 → Disjoint (Ioo a b) ((E1 ∪ E2 : Finset ℝ) : Set ℝ) →
      DifferentiableOn ℝ (cut f) (Ioo a b) ∧ Mono (deriv (cut f)) (Ioo a b) := by
    intro a b ha hb hj
    simp only [Finset.coe_union, disjoint_union_right] at hj
    have hn {x} (hx : x ∈ Ioo a b) := Infinite.cut_near (f := f) ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    refine ⟨fun x hx => ?_, (hE2 a b hj.2).2.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_⟩
    · exact (((hE1 a b hj.1).1 x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq (hn hx)
        |>.differentiableWithinAt
    · rw [(hn hx).deriv_eq, (hn hy).deriv_eq]; exact h hx hy hxy
    · rw [(hn hx).deriv_eq, (hn hy).deriv_eq]; exact h hx hy hxy
  refine ⟨insert 0 (insert 1 ((E1 ∪ E2).filter (· ∈ Icc (0:ℝ) 1))), ?_, by simp, by simp, fun a b ha hb hj => ?_,
    fun p _ s R hR h0 h1 => ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_filter] at hp
    rcases hp with rfl | rfl | hp
    · simp
    · simp
    · exact hp.2
  · refine hfree a b ha hb (Set.disjoint_left.mpr fun x hx hxE => Set.disjoint_left.mp hj hx ?_)
    have : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter]
    exact Or.inr (Or.inr ⟨hxE, this⟩)
  · obtain ⟨r1, hr1, hr1R, hq⟩ := piece_near (pieces_cut hP) hR h0 h1
    obtain ⟨r, hr, hrr, hj⟩ := free_near (E1 ∪ E2) s p hr1
    have hq := hq.shrink hr hrr
    have hm' := (hfree _ _ hq.left hq.right hj).2
    have hside : Side (𝓝[>] (0:ℝ)) := Or.inr ⟨0, Or.inl rfl⟩
    have hp : DFun L (pt s p) := by
      cases s
      · change DFun L fun y : ℝ => p-y
        definable
      · change DFun L fun y : ℝ => p+y
        definable
    have hF : DFun L fun y => f (pt s p y) := hf.comp hp
    have hG : DFun L fun y => deriv f (pt s p y) := hd.comp hp
    have d1 : Def L fun y => 0 < f (pt s p y) := by definable
    have d2 : Def L fun y => y*|deriv f (pt s p y)| ≤ f (pt s p y)/5 := by definable
    have d3 : Def L fun y => y*|deriv f (pt s p y)| ≤ f (pt s p y) := by definable
    have he {t : ℝ} (ht : Piece (cut f) s p t) {y : ℝ} (hy : y ∈ Ioo 0 t) :
        cut f (pt s p y) = f (pt s p y) ∧ deriv (cut f) (pt s p y) = deriv f (pt s p y) := by
      have h2 : pt s p y ∈ Ioo (lft s p 0 t) (rgt s p 0 t) := pt_mem.mpr hy
      have h3 := Infinite.cut_near (f := f) ⟨ht.left.trans_lt h2.1, h2.2.trans_le ht.right⟩
      exact ⟨h3.eq_of_nhds, h3.deriv_eq⟩
    rcases d2.side hL hside with c2 | c2
    · obtain ⟨t, ht, htr, h2⟩ := small c2 hr
      have hq := hq.shrink ht htr
      exact ⟨t/2, half_pos ht, hq.kind_slow hS fun y hy => by rw [(he hq hy).1, (he hq hy).2]; exact h2 y hy⟩
    · rcases d1.side hL hside with c1 | c1
      · rcases d3.side hL hside with c3 | c3
        · obtain ⟨t, ht, htr, h2⟩ := small (c1.and (c2.and c3)) hr
          have hq := hq.shrink ht htr
          refine ⟨t/2, half_pos ht, hq.kind_steady hS hq.le_one (k := 1/5) (by norm_num) (by norm_num)
            (fun y hy => ?_) fun y hy => ?_⟩
          · rw [(he hq hy).1]; exact (h2 y hy).1
          · rw [(he hq hy).1, (he hq hy).2]
            exact ⟨by linarith [not_le.mp (h2 y hy).2.1], (h2 y hy).2.2⟩
        · obtain ⟨t, ht, htr, h2⟩ := small (c1.and c3) hr
          have hj' := side_in (s := s) (p := p) le_rfl htr
          have hs := Ioo_subset_Ioo hj'.1 hj'.2
          have hq := hq.shrink ht htr
          refine ⟨t/2, half_pos ht, hq.kind_fast hS hq.le_one (fun y hy => ?_) (fun y hy => ?_)
            (hm'.imp (·.mono hs) (·.mono hs))⟩
          · rw [(he hq hy).1]; exact (h2 y hy).1
          · rw [(he hq hy).1, (he hq hy).2]; exact not_le.mp (h2 y hy).2
      · obtain ⟨t, ht, htr, h2⟩ := small c1 hr
        have hq := hq.shrink ht htr
        have hz {y} (hy : y ∈ Ioo 0 t) : cut f (pt s p y) = 0 := by
          rw [(he hq hy).1]; exact le_antisymm (not_lt.mp (h2 y hy)) (h.nonneg _)
        refine ⟨t/2, half_pos ht, hq.kind_slow hS fun y hy => ?_⟩
        have hev : (fun y => cut f (pt s p y)) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hw using hz hw
        obtain ⟨D, e1, e2⟩ := pt_deriv (hq.diffAt hy)
        have : D = 0 := e1.unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev)
        rw [← e2, this, hz hy]; simp

end OracleCount.TameRate
