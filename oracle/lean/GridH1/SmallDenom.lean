module
public import GridH1.StopCell
public import H1Counts.Inject
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Dyadic probability cells met by the exceptional small denominators
of the capped first row. Only one Calm witness per extreme pair is needed. -/
open Set Real MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {f g : ℝ → ℝ} {A B a w M c ρ ν T H K B₀ : ℝ} {O : Set ℝ}
  {N G : ℕ} {S : Finset ℕ}

private theorem calm_pair_span {l r y : ℝ}
    (hf : Dens f g) (hc : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hl : A ≤ l) (hlr : l ≤ r) (hr : r ≤ B)
    (hy : y ∈ Icc A B) (ho : y ∉ O) (hw : |y-l| ≤ w)
    (left : |f l-c| ≤ ρ) (right : |f r-c| ≤ ρ) :
    r-l ≤ w + 4*ρ/|a| := by
  have hp := abs_pos.mpr ha
  have hw0 := (abs_nonneg _).trans hw
  have hρ := (abs_nonneg _).trans left
  rcases le_or_gt (r-l) w with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have near := hc.near hf hl (by linarith) hr hy ho
    (by linarith [(abs_le.mp hw).1]) (by linarith [(abs_le.mp hw).2])
  have lin : |f r - f l - a*(r-l)| ≤ |a|/4*(r-l) := by
    have e : f r - f l - a*(r-l) = ∫ x in l..r, (g x - a) := by
      rw [intervalIntegral.integral_sub (hf.int _ _) intervalIntegrable_const, ← hf.ftc,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e]
    exact (intervalIntegral.abs_integral_le_integral_abs hlr).trans near
  have d : |f r-f l| ≤ ρ+ρ := by
    simpa [abs_sub_comm c (f l)] using
      (abs_sub_le (f r) c (f l)).trans (add_le_add right (by rwa [abs_sub_comm]))
  have t := abs_sub_le (a*(r-l)) (f r-f l) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr hlr),abs_sub_comm] at t
  refine le_trans ?_ (le_add_of_nonneg_left hw0)
  rw [le_div_iff₀ hp]
  linarith only [t,lin,d,hρ]

private theorem cell_sandwich {z : ℝ} (hz : 0 ≤ z) :
    (cellOf N z:ℝ) ≤ z*2^N ∧ z*2^N ≤ (cellOf N z:ℝ)+1 := by
  rcases hz.eq_or_lt with e|h
  · simp [← e,cellOf]
  exact ⟨(cellOf_spec h).1.le,(cellOf_spec h).2⟩

/-- A common height interval confines all good sites to a short stretch
in probability time, including sites at zero. -/
theorem calm_height_cells (hf : Dens f g) (hc : OracleCount.Calm g a A B O)
    (ha : a ≠ 0) (hm : 0 ≤ M) (bound : ∀ x ∈ Icc A B, f x ≤ M)
    (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (depth : (2:ℝ)^N ≤ T)
    (sites : ∀ i ∈ S, (i:ℝ)/G ∈ Icc A B ∧ |f ((i:ℝ)/G)-c| ≤ ρ ∧
      ∃ y ∈ Icc A B, y ∉ O ∧ |y-(i:ℝ)/G| ≤ w) :
    ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤
      M*(w + 4*ρ/|a|)*T + 2 := by
  have ht := lt_of_lt_of_le (by positivity) depth
  rcases S.eq_empty_or_nonempty with e|hne
  · rw [e,Finset.image_empty,Finset.card_empty,Nat.cast_zero]; positivity
  let l := (S.min' hne:ℝ)/G
  let r := (S.max' hne:ℝ)/G
  obtain ⟨hl,left,y,hy,ho,close⟩ := sites _ (S.min'_mem hne)
  obtain ⟨hr,right,_⟩ := sites _ (S.max'_mem hne)
  have mono : Monotone (fun i : ℕ => (i:ℝ)/G) := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have lr : l ≤ r := mono (S.min'_le _ (S.max'_mem hne))
  have span : r-l ≤ w + 4*ρ/|a| :=
    calm_pair_span hf hc ha hl.1 lr hr.2 hy ho close left right
  have dist : prim f r - prim f l ≤ M*(w+4*ρ/|a|) := by
    rw [prim_sub hf.cont]
    have t := intervalIntegral.integral_mono_on (μ := volume) lr
      (hf.cont.intervalIntegrable _ _) (intervalIntegrable_const (c := M))
      (fun z hz => bound z ⟨hl.1.trans hz.1,hz.2.trans hr.2⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at t
    exact t.trans (mul_le_mul_of_nonneg_left span hm)
  have sub : (S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))) ⊆
      Finset.Icc (cellOf N (prim f l)) (cellOf N (prim f r)) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨cellOf_mono N (hf.mono (mono (S.min'_le i hi))),
      cellOf_mono N (hf.mono (mono (S.le_max' i hi)))⟩
  have hnat := Finset.card_le_card sub
  rw [Nat.card_Icc] at hnat
  have c1 := cellOf_mono N (hf.mono lr)

  have t := Nat.cast_le (α := ℝ) |>.mpr hnat
  rw [Nat.cast_sub (by omega)] at t
  push_cast at t
  have l0 : 0 ≤ prim f l := prim_zero.symm.trans_le (hf.mono (by unfold l; positivity))
  have t1 := (cell_sandwich (N := N) l0).2
  have t2 := (cell_sandwich (N := N) (l0.trans (hf.mono lr))).1
  linarith only [t,t1,t2,mul_le_mul dist depth (by positivity) (by positivity)]
