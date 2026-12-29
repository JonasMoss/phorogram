module
public import GridCounts.ConeBlocks

/-! Near ties between two blocks. Reserve every step of [b,c) for the comparison
of the two minima. The two exterior conditions use disjoint sets of steps. -/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {a b c d N m : ℕ} {C δ h : ℝ}

/-- Blocks [a,b], [c,d], gap m, both far from the ends. The bound pays
one factor √(m/N) for each flank and one small-ball factor for the gap. -/
theorem ConeInputs.pair (w : ConeInputs μ X N C δ)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d ≤ N)
    (hl : N ≤ 8*a) (hr : N ≤ 8*(N-d))
    (hgap : c-b = m) (hw : b-a ≤ 9*m) (hv : d-c ≤ 9*m)
    (hh : 0 ≤ h) (hsm : h ≤ √m) :
    μ.real (compete X N a b c d h) ≤
      (5*C^2*√m/√N) * (5*C^2*√m/√N) * (C*(h+δ)/√m) := by
  let L := fun ω => depth X 0 a a ω - depth X a b a ω
  let R := fun ω => depth X d N d ω - depth X c d d ω
  let D := fun ω => depth X c d c ω - depth X a b b ω
  let Z := fun ω => X c ω - X b ω
  have hL (s : Set ℕ) (ht : Iio b ⊆ s) : Measurable[fieldOf X s] L := by
    let _ := fieldOf X s
    exact (local_depth (Nat.zero_le a) le_rfl (fun k hk => ht (show k < b from
      lt_of_lt_of_le hk.2 hab))).sub (local_depth le_rfl hab (fun _ hk => ht hk.2))
  have hR (s : Set ℕ) (ht : Ici c ⊆ s) : Measurable[fieldOf X s] R := by
    let _ := fieldOf X s
    exact (local_depth le_rfl hd (fun _ hk => ht (hcd.trans hk.1))).sub
      (local_depth hcd le_rfl (fun _ hk => ht hk.1))
  let S := (Ico b c)ᶜ
  have hs : Iio b ⊆ S := fun k hk hk' => not_lt_of_ge hk'.1 hk
  have ht : Ici c ⊆ S := fun k hk hk' => not_lt_of_ge hk hk'.2
  have hD : Measurable[fieldOf X S] D := by
    let _ := fieldOf X S
    exact (local_depth le_rfl hcd (fun _ hk => ht hk.1)).sub
      (local_depth hab le_rfl (fun _ hk => hs hk.2))
  have hZ : Measurable[fieldOf X (Ico b c)] Z := local_diff (Subset.refl _) hbc.le
  have hI : IndepFun (fun ω => (D ω, max (L ω) (R ω))) Z μ := by
    apply w.separate (s := S) (t := Ico b c) disjoint_compl_left _ hZ
    let _ := fieldOf X S
    exact hD.prodMk ((hL S hs).max (hR S ht))
  have hLR := w.separate (s := Iio b) (t := Ici c)
    (Set.disjoint_left.mpr fun k hk hk' => not_lt_of_ge (hbc.le.trans hk') hk)
    (hL _ (Subset.refl _)) (hR _ (Subset.refl _))
  have bound := strip_bound (hD.mono (w.le_space _) le_rfl)
    ((hL S hs).mono (w.le_space _) le_rfl) ((hR S ht).mono (w.le_space _) le_rfl)
    (hZ.mono (w.le_space _) le_rfl) hI hLR (fun u => w.small b c hbc (hcd.trans hd) u h hh)
  rw [hgap] at bound
  refine le_trans (measureReal_mono ?_) (bound.trans ?_)
  · rintro ω ⟨i,j,hai,hib,hcj,hjd,hmin⟩
    have h1 := compare_depths (X := X) (j := c) hai hib hcd hd (fun k hk => (hmin k hk).1) b
    have h2 := compare_depths (X := X) (j := b) hcj hjd hab (by omega : b ≤ N) (fun k hk => (hmin k hk).2) c
    have h3 := compare_depths (X := X) (j := a) hai hib (Nat.zero_le a) (by omega : a ≤ N) (fun k hk => (hmin k hk).1) a
    have h4 := compare_depths (X := X) (j := d) hcj hjd hd (le_refl N) (fun k hk => (hmin k hk).2) d
    change |Z ω - D ω| ≤ h ∧ max (L ω) (R ω) ≤ h
    dsimp [Z,D,L,R]
    rw [abs_le,max_le_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have hC := w.one
    have hδ := w.mesh
    have hm : 0 < m := by omega
    have : 0 < C := by linarith
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ measureReal_nonneg
      (by positivity)) (by positivity)
    · exact w.flank (.inl rfl) (.inr rfl) hab (by omega) (Nat.zero_le a) (by omega)
        (Set.disjoint_left.mpr fun _ hk hk' => not_lt_of_ge hk.1 hk'.2)
        (by simpa using hl) hw hm hh hsm
    · exact w.flank (.inr rfl) (.inl rfl) hcd hd hd le_rfl
        (Set.disjoint_left.mpr fun _ hk hk' => not_lt_of_ge hk'.1 hk.2) hr hv hm hh hsm

end OracleCount.GridCone
