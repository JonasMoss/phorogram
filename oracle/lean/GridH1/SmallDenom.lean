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
  have mono : Monotone (fun i : ℕ => (i:ℝ)/G) := fun _ _ h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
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

/-- The error and numerator bounds from a good fitted height.
Here u is the bin rate, so its fitted height is u/ν. -/
private theorem small_denom_close {r p : ℕ} {u z : ℝ}
    (hv : 0 < ν) (hh : 64 ≤ H) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (height : u/ν ≤ M+1) (good : |u/ν-z| ≤ B₀/T)
    (near : |u*r-p| ≤ 32/(r*H)) :
    (p:ℝ) ≤ 2*(M+1)*ν*r ∧ |z-p/(ν*r)| ≤ B₀/T + 32/(ν*(r:ℝ)^2*H) := by
  have hH : 0 < H := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have small : 32/(r*H) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [le_mul_of_one_le_left hH.le hr'])
  constructor
  · have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp height) (Nat.cast_nonneg r)
    linarith only [h,(abs_le.mp (near.trans small)).1,hp']
  refine (abs_sub_le z (u/ν) (p/(ν*r))).trans (add_le_add (by rwa [abs_sub_comm]) ?_)
  calc
    _ = |u*r-p|/(ν*r) := by
      rw [show u/ν-p/(ν*r) = (u*r-p)/(ν*r) by field_simp,
        abs_div,abs_of_pos (by positivity : 0 < ν*r)]
    _ ≤ 32/(r*H)/(ν*r) := div_le_div_of_nonneg_right near (by positivity)
    _ = _ := by field_simp

private theorem small_denom_sum {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hv : 0 < ν) (ht : 0 < T) (hk : 0 ≤ K) (hh : 0 < H) :
    let R := ⌊√(K*T/H/ν)⌋₊
    (∑ r ∈ Finset.Icc 1 R, ∑ _ ∈ Finset.Icc 1 ⌊C*ν*r⌋₊,
      (D + E*T/(ν*(r:ℝ)^2*H))) ≤
      C*(D*K + E*(1+log R))*(T/H) := by
  intro R
  have hR : ν*(R:ℝ)^2 ≤ K*T/H := by
    have hr : (R:ℝ) ≤ √(K*T/H/ν) := Nat.floor_le (by positivity)
    rw [mul_comm, ← le_div_iff₀ hv]
    simpa [Real.sq_sqrt (show 0 ≤ K*T/H/ν by positivity)] using
      (pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2)
  have harm : ∑ r ∈ Finset.Icc 1 R, (1:ℝ)/r ≤ 1+log R := by
    have h := harmonic_le_one_add_log R
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa using h
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 R, (C*ν*R*D + C*E*(T/H)*(1/(r:ℝ))) := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
      have hr0 : 0 < r := lo
      rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      calc
        _ ≤ C*ν*r*(D + E*T/(ν*(r:ℝ)^2*H)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = C*ν*r*D + C*E*(T/H)*(1/(r:ℝ)) := by field_simp
        _ ≤ _ := by gcongr
    _ ≤ R*(C*ν*R*D) + C*E*(T/H)*(1+log R) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,Nat.card_Icc,
        Nat.add_sub_cancel,nsmul_eq_mul]
      gcongr
    _ = C*D*(ν*(R:ℝ)^2) + C*E*(T/H)*(1+log R) := by ring
    _ ≤ C*D*(K*T/H) + C*E*(T/H)*(1+log R) := by gcongr
    _ = _ := by ring

/-- The exceptional part of the capped first row, restricted to sites
where the fitted height u/ν is close to f. The local witness is allowed
to depend on the site, as are u and the unreduced rational p/r.
No bound on the grid size is used. -/
theorem small_denom_cells (hf : Dens f g) (hc : OracleCount.Calm g a A B O)
    (ha : a ≠ 0) (hm : 0 ≤ M) (bound : ∀ x ∈ Icc A B, f x ≤ M)
    (hv : 0 < ν) (hh : 64 ≤ H) (hk : 0 ≤ K) (hb : 0 ≤ B₀)
    (hc₀ : 0 ≤ c) (depth : (2:ℝ)^N ≤ T)
    (sites : ∀ i ∈ S, (i:ℝ)/G ∈ Icc A B ∧
      (∃ y ∈ Icc A B, y ∉ O ∧ |y-(i:ℝ)/G| ≤ c/T) ∧
      ∃ (u : ℝ) (r p : ℕ), u/ν ≤ M+1 ∧ |u/ν-f ((i:ℝ)/G)| ≤ B₀/T ∧
        1 ≤ r ∧ 1 ≤ p ∧ ν*(r:ℝ)^2 ≤ K*T/H ∧ |u*r-p| ≤ 32/(r*H)) :
    ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤
      2*(M+1)*((M*(c+4*B₀/|a|)+2)*K +
        128*M/|a| * (1+log (⌊√(K*T/H/ν)⌋₊:ℝ)))*(T/H) := by
  have ht := lt_of_lt_of_le (by positivity) depth
  have hH : 0 < H := by linarith
  have hp := abs_pos.mpr ha
  let R := ⌊√(K*T/H/ν)⌋₊
  let I (r : ℕ) := Finset.Icc 1 ⌊2*(M+1)*ν*r⌋₊
  let rad (r : ℕ) := B₀/T + 32/(ν*(r:ℝ)^2*H)
  let J (r p : ℕ) := S.filter fun i : ℕ =>
    |f ((i:ℝ)/G)-p/(ν*r)| ≤ rad r
  let F (r p : ℕ) := (J r p).image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))
  have sub : (S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))) ⊆
      (Finset.Icc 1 R).biUnion fun r => (I r).biUnion (F r) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,_,u,r,p,height,good,hr,pp,cut,near⟩ := sites i hi
    obtain ⟨num,close⟩ := small_denom_close hv hh hr pp height good near
    have rle : (r:ℝ) ≤ √(K*T/H/ν) := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [le_div_iff₀ hv,mul_comm]
      exact cut
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_Icc.mpr ⟨hr,Nat.le_floor rle⟩,
      Finset.mem_biUnion.mpr ⟨p,Finset.mem_Icc.mpr ⟨pp,Nat.le_floor num⟩,
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,close⟩,rfl⟩⟩⟩
  have hsum : (((Finset.Icc 1 R).biUnion fun r => (I r).biUnion (F r)).card:ℝ) ≤
      ∑ r ∈ Finset.Icc 1 R, ∑ p ∈ I r, ((F r p).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
      Finset.card_biUnion_le)
  refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (hsum.trans ?_)
  refine le_trans ?_ (small_denom_sum (C := 2*(M+1)) (D := M*(c+4*B₀/|a|)+2)
    (E := 128*M/|a|) (by positivity) (by positivity) (by positivity) hv ht hk hH)
  refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun p _ => ?_
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
  refine le_trans (calm_height_cells (S := J r p) (G := G) (w := c/T) (ρ := rad r)
    (c := p/(ν*r)) hf hc ha hm bound (by positivity) (by unfold rad; positivity) depth ?_) ?_
  · intro i hi
    obtain ⟨hs,hclose⟩ := Finset.mem_filter.mp hi
    exact ⟨(sites i hs).1,hclose,(sites i hs).2.1⟩
  · apply le_of_eq
    unfold rad
    field_simp
    ring

end OracleCount.GridH1
