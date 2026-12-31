import MenuOrder.Supply
import SharpCount.LowerReplace

/-! # The excess on one sample

A good block without a nearly lowest menu point gives a gain. The gains of disjoint blocks add up
(`sample_excess`). Best histograms exist for every finite menu (`best_exists`). -/

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {P : Bins} {O : Set ℝ}
  {a lo hi A B w R H K ζ μ ε η κ L d T Q m h : ℝ}

theorem best_exists (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Finset ℝ) {C : Bins}
    (hC : PartitionOn (· ∈ (S : Set ℝ)) C) : ∃ P, Best f X S P := by
  let F := (S ×ˢ S).powerset.filter fun P => PartitionOn (· ∈ (S : Set ℝ)) P
  have mem {P : Bins} (h : PartitionOn (· ∈ (S : Set ℝ)) P) : P ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun e he => ?_, h⟩
    have := h.knots e he
    exact Finset.mem_product.2 ⟨Finset.mem_coe.1 this.1, Finset.mem_coe.1 this.2⟩
  obtain ⟨P, hP, hm⟩ := F.exists_min_image (lossOf f X) ⟨C, mem hC⟩
  exact ⟨P, (Finset.mem_filter.1 hP).2, fun D hD => hm D (mem hD)⟩

/-- The nearly lowest places on a menu. -/
def nearPts (S : Finset ℝ) (E : ℝ → Set (Fin n → ℝ)) (X : Fin n → ℝ) : Finset ℝ :=
  S.filter fun y => X ∈ E y

/-- **The gains of the good blocks add up.** -/
theorem sample_excess {S : Finset ℝ} (C : Consts a lo hi w R H K ζ μ ε η κ L d) (hD : Dens f g)
    (hX : Reg f X) (hn : (n:ℝ) = T^3) (sp : Spot f lo hi A B) (N : Large f a lo hi A B R μ ε T m S)
    (hc : Calm g a A B O) (hP : Best f X S P)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hno : ∀ i, X i ∉ (S : Set ℝ)) (hh : 0 < h) {s : Finset ℝ}
    (hdis : (s : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d))
    (hs : ∀ p ∈ s, ∃ c z, T*prim f c = p+d/2 ∧ Good f g X a A B hi O H K μ ε κ L d T Q c z)
    {U : Finset ℝ} (hU : ∀ y ∈ S, y ∈ Icc A B → 1 ≤ T*prim f y → T*prim f y ≤ T-1 →
      NearLow (batchZ n T (times f X)) (T*prim f y) (tol a lo*h) (tol a lo*(h+1/T))
        (slo a lo hi) (lo/(4*hi)) (rise a lo H) → y ∈ U)
    {K₀ : ℝ} (hK : ∀ Q, FreePartition Q → K₀ ≤ lossOf f X Q) :
    a^2/hi^3*(h/10^4)*(s.card - U.card) ≤ n*(lossOf f X P - K₀) := by
  have hT : 0 < T := by linarith [N.T1]
  have hRR := C.R2.2
  have hd := C.d_eq
  have hL := C.L1
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hhi := sp.hi_pos
  set G := a^2/hi^3*(h/10^4) with hG
  have hG0 : 0 ≤ G := by positivity
  have mo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have lt_of {x y : ℝ} (h : T*prim f x < T*prim f y) : x < y :=
    lt_of_not_ge fun hle => (mo hle).not_gt h
  let Gain (p : ℝ) : Prop := ∃ l r x, SharpRisk.IsKnot P l ∧ SharpRisk.IsKnot P r ∧ l < x ∧ x < r ∧
    A ≤ l ∧ r ≤ B ∧ p ≤ T*prim f l ∧ T*prim f r ≤ p+d ∧
    n*(binLossOf f X l x + binLossOf f X x r) + G ≤ n*SharpRisk.sqErr f X P l r
  have two : ∀ p ∈ s, ¬ Gain p → ∃ y ∈ U, T*prim f y ∈ Ioc p (p+d) := by
    intro p hp hno'
    obtain ⟨c, z, hcp, F⟩ := hs p hp
    rcases F.outcome C hD hX hn sp N hc hP hin hno hh with
      ⟨l, r, x, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨y, hy, h1, h2, h3⟩
    · exact (hno' ⟨l, r, x, h1, h2, h3, h4, h5, h6, by linarith, by linarith, h9⟩).elim
    · have h2 := abs_le.1 h2
      have b0 := hD.mono (show 0 ≤ A+(B-A)/4 by linarith [sp.left, sp.lt])
      have b1 := hD.mono (show B-(B-A)/4 ≤ 1 by linarith [sp.right, sp.lt])
      rw [prim_zero] at b0
      rw [hD.prim_one] at b1
      have c0 : 0 ≤ T*prim f (A+(B-A)/4) := by positivity
      have c1 : T*prim f (B-(B-A)/4) ≤ T := by nlinarith
      have := F.start
      have := F.stop
      exact ⟨y, hU y hy h1 (by linarith) (by linarith) h3, by linarith, by linarith⟩
  let s₁ := s.filter Gain
  have hcard : (s.card:ℝ) - U.card ≤ s₁.card := by
    choose! y hyU hyt using fun p (hp : p ∈ s.filter fun p => ¬ Gain p) =>
      two p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    have h1 : (s.filter fun p => ¬ Gain p).card ≤ U.card := by
      refine Finset.card_le_card_of_injOn y (fun p hp => hyU p hp) fun p hp q hq hpq => ?_
      by_contra hne
      refine Set.disjoint_left.1 (hdis (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hne)
        (hyt p hp) ?_
      rw [hpq]; exact hyt q hq
    have h2 := Finset.card_filter_add_card_filter_not (s := s) Gain
    have h3 : (s₁.card:ℝ) + (s.filter fun p => ¬ Gain p).card = s.card := by exact_mod_cast h2
    have h4 : ((s.filter fun p => ¬ Gain p).card:ℝ) ≤ U.card := by exact_mod_cast h1
    linarith
  choose! l r x k1 k2 lx xr hAl hrB t1 t2 hg using fun p (hp : p ∈ s₁) => (Finset.mem_filter.1 hp).2
  have hPf := hP.valid.free
  have hadd := SharpCount.gains_le (X := X) hK (l := l) (r := r)
    (C := fun p => {(l p, x p)} ∪ {(x p, r p)}) s₁ hPf
    (fun p hp => ⟨sp.left.trans (hAl p hp), (lx p hp).trans (xr p hp), (hrB p hp).trans sp.right,
      (k1 p hp).sep hPf, (k2 p hp).sep hPf,
      (SharpCount.split_patch (f := f) (X := X) (lx p hp) (xr p hp)).1⟩)
    (fun p hp q hq hpq => by
      have hds := hdis (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hpq
      rcases le_or_gt (p+d) q with h | h
      · refine .inl (not_lt.1 fun hlt => ?_)
        have := mul_lt_mul_of_pos_left (hD.prim_lt hlt (.inl (sp.fpos
          ⟨hAl q hq, (hlt.le.trans (hrB p hp))⟩))) hT
        linarith [t2 p hp, t1 q hq]
      rcases le_or_gt (q+d) p with h' | h'
      · refine .inr (not_lt.1 fun hlt => ?_)
        have := mul_lt_mul_of_pos_left (hD.prim_lt hlt (.inl (sp.fpos
          ⟨hAl p hp, (hlt.le.trans (hrB q hq))⟩))) hT
        linarith [t2 q hq, t1 p hp]
      · exfalso
        rcases lt_or_gt_of_ne hpq with h2 | h2
        · exact Set.disjoint_left.1 hds (show p+d ∈ Ioc p (p+d) from ⟨by linarith, le_rfl⟩)
            ⟨h, by linarith⟩
        · exact Set.disjoint_left.1 hds (show q+d ∈ Ioc p (p+d) from ⟨h', by linarith⟩)
            ⟨by linarith, le_rfl⟩)
  have hsum : G*s₁.card ≤ n*∑ p ∈ s₁, (lossOf f X (insideBins P (l p) (r p)) -
      lossOf f X ({(l p, x p)} ∪ {(x p, r p)})) := by
    rw [Finset.mul_sum, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [(SharpCount.split_patch (f := f) (X := X) (lx p hp) (xr p hp)).2,
      hP.valid.inside_lossOf hD.cont X (sp.left.trans (hAl p hp)) ((lx p hp).trans (xr p hp))
        ((hrB p hp).trans sp.right) ((k1 p hp).sep hPf) ((k2 p hp).sep hPf), mul_sub]
    have := hg p hp
    rw [SharpRisk.sqErr] at this
    linarith
  calc G*(s.card - U.card) ≤ G*s₁.card := mul_le_mul_of_nonneg_left hcard hG0
    _ ≤ _ := hsum
    _ ≤ _ := mul_le_mul_of_nonneg_left hadd hn0.le

end OracleCount.MenuOrder
