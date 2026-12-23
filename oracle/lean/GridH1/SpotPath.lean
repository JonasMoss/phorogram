module

public import GridH1.SpotLevels
public import GridH1.LowerPath

/-! # The lower bound on one sample, with one interval

The bins of a minimizer that lie in [A,B] are consecutive. All rewarded points lie in these bins, so
they are paid for by the number of bins and by the levels in [A,B]. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam hi A₀ B₀ : ℝ} {a₀ b₀ : ℕ}

/-- The bins between a₀ and b₀ are consecutive. -/
theorem exists_segment {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {k : ℕ → ℕ} (hP : GridFit f X G P)
    (hf : Continuous f) (hn : 0 < n) (hG : 0 < G) (s : GridSeq P G m k) (ha₀ : 0 < a₀) :
    (∀ i < m, ¬ (a₀ ≤ k i ∧ k (i+1) ≤ b₀)) ∨ ∃ i₀ r, 0 < i₀ ∧ i₀+r ≤ m ∧
      Segment f X G a₀ b₀ r (fun i => k (i₀+i)) ∧
      ∀ i < m, a₀ ≤ k i → k (i+1) ≤ b₀ → i₀ ≤ i ∧ i < i₀+r := by
  by_cases h : ∀ i < m, ¬ (a₀ ≤ k i ∧ k (i+1) ≤ b₀)
  · exact .inl h
  push Not at h
  obtain ⟨i, hi, h1, h2⟩ := h
  let S := (Finset.range (m+1)).filter fun i => a₀ ≤ k i ∧ k i ≤ b₀
  have hS {i : ℕ} : i ∈ S ↔ i ≤ m ∧ a₀ ≤ k i ∧ k i ≤ b₀ := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hin (i) (hi : i < m) (h1 : a₀ ≤ k i) (h2 : k (i+1) ≤ b₀) : i ∈ S ∧ i+1 ∈ S := by
    have := s.lt i hi
    exact ⟨hS.mpr ⟨hi.le, h1, by omega⟩, hS.mpr ⟨hi, by omega, h2⟩⟩
  have hne : S.Nonempty := ⟨i, (hin i hi h1 h2).1⟩
  obtain ⟨m1, m2, -⟩ := hS.mp (S.min'_mem hne)
  obtain ⟨m3, -, m4⟩ := hS.mp (S.max'_mem hne)
  have hle : S.min' hne ≤ S.max' hne := S.min'_le_max' hne
  refine .inr ⟨S.min' hne, S.max' hne - S.min' hne, ?_, by omega, ⟨?_, m2, ?_, ?_⟩, ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, s.zero] at m2; omega
  · exact fun j hj => s.lt _ (by omega)
  · rwa [show S.min' hne + (S.max' hne - S.min' hne) = S.max' hne by omega]
  · exact fun j hj => fit_mergeable s hP hf hn hG (by omega)
  · intro j hj h3 h4
    obtain ⟨h5, h6⟩ := hin j hj h3 h4
    have := S.min'_le _ h5
    have := S.le_max' _ h6
    omega

/-- Rewarded points lie in the segment. -/
theorem rewarded_shift {d : Walker} {N : ℕ → ℕ → Prop} {X : Fin d.n → ℝ} {w : Batch} {m i₀ r : ℕ}
    {k : ℕ → ℕ} (hN : ∀ i < m, N (k i) (k (i+1)) → i₀ ≤ i ∧ i < i₀+r) (dir : Bool) :
    rewarded d N X w m k dir ≤ rewarded d N X w r (fun i => k (i₀+i)) dir := by
  unfold rewarded
  set F : ℕ → ℕ := fun i => if N (k i) (k (i+1)) then
    nearIn d dir (if dir then k i else k (i+1)) (k (i+1)-k i) (binRate X d.G (k i) (k (i+1))) w
    else 0
  have h1 : ∑ i ∈ Finset.range m, F i ≤ ∑ i ∈ Finset.Ico i₀ (i₀+r), F i := by
    refine Finset.sum_le_sum_of_ne_zero fun i hi h0 => ?_
    have hNi : N (k i) (k (i+1)) := by
      by_contra hc; exact h0 (ite_eq_right hc)
    obtain ⟨h1, h2⟩ := hN i (Finset.mem_range.mp hi) hNi
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rfl

/-- The levels of a segment in [A,B]. -/
theorem segment_levels {n G K k₁ m i₀ r : ℕ} {X : Fin n → ℝ} {k : ℕ → ℕ} (hi₀ : 0 < i₀)
    (hm : i₀+r ≤ m) (s : Segment f X G a₀ b₀ r (fun i => k (i₀+i)))
    (ha : A₀ ≤ (a₀:ℝ)/G) (hb : (b₀:ℝ)/G ≤ B₀) :
    ∑ j ∈ Finset.range (r-1), locLev f g 1 n G K (k (i₀+j)) (k (i₀+(j+2))) ≤
      k₁*m + ∑ j ∈ pairsIn A₀ B₀ G m k, locLev f g (2^k₁) n G K (k j) (k (j+2)) := by
  refine (Finset.sum_le_sum fun j _ => locLev_shift f g k₁ n G K _ _).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  refine add_le_add (Nat.mul_le_mul_left _ (by omega)) ?_
  refine (Finset.sum_image (s := Finset.range (r-1)) (g := fun j => i₀+j)
    (f := fun j => locLev f g (2^k₁) n G K (k j) (k (j+2)))
    fun x _ y _ h => Nat.add_left_cancel h).ge.trans ?_
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hj' := Finset.mem_range.mp hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_, ?_⟩
  · exact ha.trans (grid_le G (s.first.trans (s.mono (Nat.zero_le j) (by omega))))
  · exact (grid_le G ((s.mono (show j+2 ≤ r by omega) le_rfl).trans s.last)).trans hb

theorem spot_path {d : Walker} {X : Fin d.n → ℝ} {B : Bins} {m : ℕ} {t : ℕ → ℕ}
    {T M α ν c₁ A₂ D₀ Z lv lo : ℝ} {Kc : ℕ → ℝ} {p : ℕ → Prop} {N : ℕ → ℕ → Prop}
    (hf : Dens f g) (sp : Spot f lo hi A₀ B₀) (hi1 : 1 ≤ hi) (hM : 2*M ≤ hi)
    (w : Scale d.n d.G d.Q T ν M α) (hd : d.Good lam hi) (hτ : Agrees f d.G d.τ a₀ b₀)
    (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ))
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hC : Counted f d.G X) (hB : GridFit f X d.G B)
    (s : GridSeq B d.G m t)
    (hstrip : c₁*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4)*T^2 ≤ ((Finset.univ.filter fun i : Fin d.n =>
      p ⌊X i*d.G⌋₊ ∧ |drift X B (X i)| ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4).card:ℝ))
    (hp : ∀ e, p e → InSpot A₀ B₀ d.G e)
    (hN : ∀ i < m, ∀ e, p e → t i+d.Q ≤ e → e+d.Q ≤ t (i+1) →
      N (t i) (t (i+1)) ∧ a₀ ≤ t i ∧ t (i+1) ≤ b₀)
    (hKc : CellSupOn f X d.G hi A₀ B₀ Kc) (hKc0 : ∀ e, 0 ≤ Kc e)
    (hloss : (d.n:ℝ)*lossOf f X B ≤ D₀)
    (hch : ∀ dir, (rewarded d N X (times f X) m t dir:ℝ) ≤ Z + A₂*d.Q*(m+lv)) :
    c₁/(8*hi)*√(T*d.G/d.Q) ≤ 64*hi*(∑ e ∈ Finset.range d.G, Kc e)/d.Q^2 + 64*D₀/d.Q^2 +
      2*Z/d.Q + 2*D₀ + 2*A₂*(m+lv) + 6*m := by
  have hG := hd.clock.gpos
  have hn := hd.clock.npos
  have hQ0 := hd.qpos
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
  have hQ : (0:ℝ) < d.Q := by exact_mod_cast hQ0
  have hhi : 0 < hi := by linarith
  have h1 := active_count_spot (p := p) hf sp hi1 hB.1 hn hG hQ0
    (w.size.trans (mul_le_mul_of_nonneg_right hM (by positivity))) hKc hKc0 hX hp
  have h2 := active_rewarded_spot hf hd hτ hda hX hC s hB.1 hN
  rw [hda] at h2
  set Ac := ((activeAt p X B d.G (√((d.n:ℝ)/d.G)*√(d.Q:ℝ))).card:ℝ)
  set R := √(T*d.G/d.Q)
  set SK := ∑ e ∈ Finset.range d.G, Kc e
  have h3 : c₁/(8*hi)*(d.Q*R) ≤ 64*hi*SK/d.Q + 64*(d.n*lossOf f X B)/d.Q + Ac := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*hi*((d.n:ℝ)/d.G))
    calc 2*hi*((d.n:ℝ)/d.G)*(c₁/(8*hi)*(d.Q*R)) = c₁/4*((d.n:ℝ)/d.G*(d.Q*R)) := by
          field_simp; ring
      _ = c₁*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4)*T^2 := by rw [← w.balance]; ring
      _ ≤ _ := hstrip.trans h1
  have h4 : (rewarded d N X (times f X) m t true:ℝ) + rewarded d N X (times f X) m t false ≤
      2*Z + 2*A₂*d.Q*(m+lv) := by linarith [hch true, hch false]
  have h5 : c₁/(8*hi)*(d.Q*R) ≤ 64*hi*SK/d.Q + 64*D₀/d.Q + 2*Z + 2*A₂*d.Q*(m+lv) +
      6*d.Q*m + 2*(d.Q*D₀) := by
    have e1 : 64*(d.n*lossOf f X B)/d.Q ≤ 64*D₀/d.Q := by gcongr
    have e2 : 2*(d.Q*(d.n*lossOf f X B)) ≤ 2*(d.Q*D₀) := by gcongr
    linarith
  refine le_of_mul_le_mul_left ?_ hQ
  calc d.Q*(c₁/(8*hi)*R) = c₁/(8*hi)*(d.Q*R) := by ring
    _ ≤ _ := h5
    _ = _ := by field_simp; ring

/-- The rewarded points of a minimizer, from the bound for segments. -/
theorem spot_paid {d : Walker} {X : Fin d.n → ℝ} {B : Bins} {m K k₁ : ℕ} {t : ℕ → ℕ}
    {A₂ Z V : ℝ} {N : ℕ → ℕ → Prop} (hf : Continuous f) (hn : 0 < d.n) (hG : 0 < d.G)
    (hA₂ : 0 ≤ A₂) (hZ : 0 ≤ Z) (hV : 0 ≤ V)
    (hB : GridFit f X d.G B) (s : GridSeq B d.G m t) (ha₀ : 0 < a₀)
    (ha : A₀ ≤ (a₀:ℝ)/d.G) (hb : (b₀:ℝ)/d.G ≤ B₀)
    (hN : ∀ u v, N u v → a₀ ≤ u ∧ v ≤ b₀)
    (hsafe : ∀ i < m, N (t i) (t (i+1)) → SafeBin d X (t i) (t (i+1)))
    (hlev : ((∑ j ∈ pairsIn A₀ B₀ d.G m t, locLev f g (2^k₁) d.n d.G K (t j) (t (j+2)) : ℕ):ℝ) ≤ V)
    (hch : ∀ r k, Segment f X d.G a₀ b₀ r k →
        (∀ i < r, N (k i) (k (i+1)) → SafeBin d X (k i) (k (i+1))) → ∀ dir,
        (rewarded d N X (times f X) r k dir:ℝ) ≤ Z + A₂*d.Q*
          (r + (∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (k j) (k (j+2)) : ℕ)))
    (dir : Bool) :
    (rewarded d N X (times f X) m t dir:ℝ) ≤ Z + A₂*d.Q*(m+(k₁*m+V)) := by
  have hQ : (0:ℝ) ≤ d.Q := Nat.cast_nonneg _
  rcases exists_segment (b₀ := b₀) hB hf hn hG s ha₀ with h | ⟨i₀, r, h0, hr, hs, hin⟩
  · have : rewarded d N X (times f X) m t dir = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_right fun hc => h i (Finset.mem_range.mp hi) (hN _ _ hc)
    rw [this]; push_cast; positivity
  · have h1 := rewarded_shift (d := d) (N := N) (X := X) (w := times f X) (m := m) (i₀ := i₀)
      (r := r) (k := t) (fun i hi hc => hin i hi (hN _ _ hc).1 (hN _ _ hc).2) dir
    have h2 := hch r _ hs (fun i hi hc => hsafe (i₀+i) (by omega) hc) dir
    have h3 : ((∑ j ∈ Finset.range (r-1), locLev f g 1 d.n d.G K (t (i₀+j)) (t (i₀+(j+2))) : ℕ):ℝ) ≤
        k₁*m+V := by
      refine (Nat.cast_le.mpr (segment_levels (k₁ := k₁) h0 hr hs ha hb)).trans ?_
      push_cast at hlev ⊢
      linarith
    have h4 : (r:ℝ) ≤ m := by exact_mod_cast (show r ≤ m by omega)
    refine (Nat.cast_le.mpr h1).trans (h2.trans ?_)
    gcongr

end OracleCount.GridH1
