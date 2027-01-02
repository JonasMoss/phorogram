module
public import WidthPower.Steps
import Mathlib.Tactic

/-! Distance between a near-maximiser and its fine refinement, on a union of parents.
The loss is multiplied by r, of order n^(2/3), and the width is of order n^(-1/3). -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {a p w Δ r A H M L κ : ℝ} {q : ℝ × ℝ → Prop}

/-- Scales at the critical width. The tolerance is o(1/w) for a at most one, and
of order w^(a-2) for larger powers. -/
structure Scales (a p w Δ r A : ℝ) (n : ℕ) : Prop where
  n0 : 0 < n
  a0 : 0 ≤ a
  p0 : 0 ≤ p
  w0 : 0 < w
  r0 : 0 ≤ r
  A0 : 0 ≤ A
  D0 : 0 ≤ Δ
  sq : r*w^2 ≤ A
  inv : r/(n*w) ≤ A
  small : 8*(p/(n*w))/devC a ≤ w

/-- A near-maximiser with a refinement. -/
structure Pair (a p w Δ : ℝ) (X : Fin n → ℝ) (B C : Bins) : Prop where
  max : NearMax w Δ (Extreme.Fast.criterion a p X) B
  fine : Valid w C
  ref : Refines C B

variable (hs : Scales a p w Δ r A n) (h : Pair a p w Δ X B C)
include hs h

theorem Pair.heights {b e : ℝ × ℝ} (hb : b ∈ B) (he : e ∈ children C b) :
    0 ≤ sampleHeight X e.1 e.2 ∧ 0 ≤ sampleHeight X b.1 b.2 ∧
      (sampleHeight X b.1 b.2 = 0 → sampleHeight X e.1 e.2 = 0) := by
  have hec := (Finset.mem_filter.mp he).1
  have h1 := height_nonneg (X := X) hs.w0 h.fine hec
  have hbw := (h.max.valid.1.proper b hb).2.1
  refine ⟨h1,height_nonneg hs.w0 h.max.valid hb,fun h0 => ?_⟩
  have hm := h.ref.sum_sampleMass h.max.valid.1 h.fine.1 hb X
  rw [← height_mass X hbw,h0,mul_zero] at hm
  have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => (mass_bounds X e.1 e.2).1).mp hm e he
  simp [sampleHeight,this]

private theorem scaled {I J W : ℝ} (hI : I ≤ p/(n*w)*J + W*Δ/n) :
    r*I ≤ r/(n*w)*(p*J) + (r/(n*w))*(W*(w*Δ)) := by
  have hw := hs.w0
  have hn : (0:ℝ) < n := by exact_mod_cast hs.n0
  refine (mul_le_mul_of_nonneg_left hI hs.r0).trans_eq ?_
  field_simp

/-- Parents on which the divergence dominates a square. -/
theorem fit_mid (hM : 0 ≤ M)
    (hq : ∀ b ∈ B, q b → ∀ e ∈ children C b, sampleHeight X e.1 e.2 ≤ M ∧
      κ*(sampleHeight X e.1 e.2-sampleHeight X b.1 b.2)^2 ≤
        dev a (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2)) :
    κ*(r*∫ x in zone B q, (histogram X C x-histogram X B x)^2) ≤
      A*(p*M^a*volume.real (zone B q) + w*Δ) := by
  have hm := gain_master (q := q) hs.n0 hs.p0 hs.w0 h.max h.fine h.ref zero_le_one
    (fun u g => κ*(u-g)^2) (fun _ _ => M^a) (fun _ => 1) (fun _ _ _ => by norm_num)
    (fun b hb hqb e he => by
      obtain ⟨h1,h2⟩ := hq b hb hqb e he
      have h3 : sampleHeight X e.1 e.2^a ≤ M^a := rpow_le_rpow (h.heights hs hb he).1 h1 hs.a0
      have h4 : 0 ≤ p/(n*w) := div_nonneg hs.p0 (mul_nonneg (Nat.cast_nonneg _) hs.w0.le)
      have := mul_le_mul_of_nonneg_left h3 h4
      dsimp only
      linarith)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hm
  have h1 := scaled hs h hm
  have h2 := mul_le_mul_of_nonneg_right hs.inv (add_nonneg (mul_nonneg hs.p0 (mul_nonneg
    (measureReal_nonneg (μ := volume) (s := zone B q)) (rpow_nonneg hM a)))
      (mul_nonneg hs.w0.le hs.D0))
  linarith

/-- Powers at most one. -/
theorem fit_low (ha : a ≤ 1) (hH : 0 < H)
    (hq : ∀ b ∈ B, q b → sampleHeight X b.1 b.2 ≤ H ∧
      ∀ e ∈ children C b, sampleHeight X e.1 e.2 ≤ H) :
    devC a*(r*∫ x in zone B q, (histogram X C x-histogram X B x)^2) ≤
      A*(p*(2*H) + (2*H)^(1-a)*(w*Δ)) := by
  have hW : 0 ≤ (2*H)^(1-a) := by positivity
  have h4 : 0 ≤ p/(n*w) := div_nonneg hs.p0 (mul_nonneg (Nat.cast_nonneg _) hs.w0.le)
  have hm := gain_master (q := q) hs.n0 hs.p0 hs.w0 h.max h.fine h.ref hW
    (fun u g => devC a*(u-g)^2) (fun _ _ => 2*H) (fun _ => (2*H)^(1-a))
    (fun _ _ _ => ⟨hW,le_rfl⟩)
    (fun b hb hqb e he => by
      obtain ⟨h1,h2,h3⟩ := h.heights hs hb he
      exact gain_low hs.a0 ha h1 h2 h3 hH ((hq b hb hqb).2 e he) (hq b hb hqb).1 h4)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hm
  have h5 := zone_measure (q := q) h.max.valid.1
  have hm' : devC a*∫ x in zone B q, (histogram X C x-histogram X B x)^2 ≤
      p/(n*w)*(2*H) + (2*H)^(1-a)*Δ/n := by
    refine hm.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ h4) _)
    exact mul_le_of_le_one_left (by positivity) h5
  have h1 := scaled hs h hm'
  have h2 := mul_le_mul_of_nonneg_right hs.inv (add_nonneg (mul_nonneg hs.p0
    (by positivity : 0 ≤ 2*H)) (mul_nonneg hW (mul_nonneg hs.w0.le hs.D0)))
  linarith

omit hs in
/-- Every function of the two heights is integrable on a zone. -/
theorem pair_zone (F : ℝ → ℝ → ℝ) :
    IntegrableOn (fun x => F (histogram X C x) (histogram X B x)) (zone B q) :=
  (pair_int h.max.valid.1 h.fine.1 h.ref X F).mono_set (zone_sub h.max.valid.1)

/-- Powers above one, where the two heights add up to at least Mw. -/
theorem fit_high (ha : 1 ≤ a) (hH : 0 ≤ H) (hM : 1 ≤ M) (hD : Δ ≤ A*w^(a-2))
    (hq : ∀ b ∈ B, q b → sampleHeight X b.1 b.2 ≤ H) :
    devC a/2*(r*∫ x in zone B q, if M*w ≤ histogram X C x+histogram X B x then
      (histogram X C x-histogram X B x)^2 else 0) ≤
        A*(p*((2:ℝ)^a*H+w)) + A^2*M^(1-a) := by
  have hw := hs.w0
  have hM0 : 0 < M := by linarith
  have ht : 0 < M*w := by positivity
  have hW : 0 ≤ (M*w)^(1-a) := by positivity
  have h4 : 0 ≤ p/(n*w) := div_nonneg hs.p0 (mul_nonneg (Nat.cast_nonneg _) hs.w0.le)
  have hm := gain_master (q := q) hs.n0 hs.p0 hs.w0 h.max h.fine h.ref hW
    (fun u g => devC a/2*(if M*w ≤ u+g then (u-g)^2 else 0)) (fun _ _ => (2:ℝ)^a*H+w)
    (fun g => (max g (M*w))^(1-a))
    (fun b hb hqb => ⟨by positivity,rpow_le_rpow_of_nonpos ht (le_max_right _ _) (by linarith)⟩)
    (fun b hb hqb e he => by
      obtain ⟨h1,h2,h3⟩ := h.heights hs hb he
      refine le_trans ?_ (gain_high ha h1 h2 h3 ht h4 (hs.small.trans (le_mul_of_one_le_left hw.le hM)))
      have h5 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hq b hb hqb)
        (by positivity : 0 ≤ (2:ℝ)^a)) hs.small) h4
      linarith)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hm
  have h5 := zone_measure (q := q) h.max.valid.1
  have hm' := hm.trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (by positivity : 0 ≤ (2:ℝ)^a*H+w) h5) h4) _)
  have h1 := scaled hs h hm'
  have h6 : (M*w)^(1-a)*(w*Δ) ≤ A*M^(1-a) := by
    calc
      _ ≤ (M*w)^(1-a)*(w*(A*w^(a-2))) := by gcongr
      _ = A*M^(1-a)*(w^(1-a)*w^(a-2)*w) := by rw [mul_rpow hM0.le hw.le]; ring
      _ = _ := by
        rw [← rpow_add hw,← rpow_add_one hw.ne']
        ring_nf; simp
  have h7 : 0 ≤ p*((2:ℝ)^a*H+w) := mul_nonneg hs.p0 (by positivity)
  have hA := hs.A0
  have h8 := mul_le_mul hs.inv (add_le_add_right h6 (p*((2:ℝ)^a*H+w)))
    (by have := hs.D0; positivity) hs.A0
  linarith

/-- Powers above one on a zone that is almost contained in the zero set of f. -/
theorem fit_null {f : ℝ → ℝ} (hf : Continuous f) (ha : 1 ≤ a) (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hL : 0 < L) (hD : Δ ≤ A*w^(a-2)) (hq : ∀ b ∈ B, q b → sampleHeight X b.1 b.2 ≤ H) :
    r*(∫ x in zone B q, (histogram X C x-histogram X B x)^2) ≤
      4/devC a*(A*(p*((2:ℝ)^a*H+w)) + A^2*M^(1-a)) +
      3*M^2*A*volume.real (zone B q ∩ {x | f x ≠ 0}) +
      2*(1+L)*(r*∫ x in zone B q, (histogram X C x-f x)^2) + M^2*A/(2*L) := by
  classical
  have hw := hs.w0
  have hk := devC_pos a
  let t := M*w
  have ht : 0 < t := by unfold t; positivity
  let S := zone B q
  let u := histogram X C
  let g := histogram X B
  have hS : MeasurableSet S := zone_meas B q
  have hSfin : volume S ≠ ⊤ := ((measure_mono (zone_sub h.max.valid.1)).trans_lt
    (by simp : volume (Ico (0:ℝ) 1) < ⊤)).ne
  have hi (F : ℝ → ℝ → ℝ) : IntegrableOn (fun x => F (u x) (g x)) S := pair_zone h F
  have hN : MeasurableSet {x | f x ≠ 0} := (measurableSet_eq_fun hf.measurable measurable_const).compl
  have hzero : ∫ x in S, (if g x < t then t*(g x-u x) else 0) = 0 := by
    have hval := (step_zone (q := q) h.max.valid.1 h.fine.1 h.ref
      (G := fun x => if g x < t then t*(g x-u x) else 0)
      (c := fun e => if g e.1 < t then t*(g e.1-u e.1) else 0) (fun e he x hx => by
        obtain ⟨b,-,-,hv⟩ := child_values h.max.valid.1 h.fine.1 h.ref X he
        have hl := (h.fine.1.proper e he).2.1
        simp only [g,u,(hv x hx).1,(hv x hx).2,(hv e.1 ⟨le_rfl,hl⟩).1,(hv e.1 ⟨le_rfl,hl⟩).2])).2
    refine hval.trans (Finset.sum_eq_zero fun b hb => ?_)
    have hbB := (Finset.mem_filter.mp hb).1
    have hv (e) (he : e ∈ children C b) : u e.1 = sampleHeight X e.1 e.2 ∧
        g e.1 = sampleHeight X b.1 b.2 := by
      obtain ⟨hec,h1,h2⟩ := Finset.mem_filter.mp he
      have hl := (h.fine.1.proper e hec).2.1
      exact ⟨h.fine.1.histogram_eq X hec ⟨le_rfl,hl⟩,
        h.max.valid.1.histogram_eq X hbB ⟨h1,hl.trans_le h2⟩⟩
    have h1 := h.ref.sum_width h.max.valid.1 h.fine.1 hbB
    have h2 := h.ref.sum_sampleMass h.max.valid.1 h.fine.1 hbB X
    have h3 : (∑ e ∈ children C b, (e.2-e.1)*sampleHeight X e.1 e.2) =
        (b.2-b.1)*sampleHeight X b.1 b.2 := by
      rw [height_mass X (h.max.valid.1.proper b hbB).2.1,← h2]
      exact Finset.sum_congr rfl fun e he =>
        height_mass X (h.fine.1.proper e (Finset.mem_filter.mp he).1).2.1
    by_cases hg : sampleHeight X b.1 b.2 < t
    · calc
        _ = ∑ e ∈ children C b, (t*sampleHeight X b.1 b.2*(e.2-e.1) -
            t*((e.2-e.1)*sampleHeight X e.1 e.2)) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [(hv e he).1,(hv e he).2,ite_eq_left hg]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,h1,h3]; ring
    · refine Finset.sum_eq_zero fun e he => ?_
      rw [(hv e he).2,ite_eq_right hg,mul_zero]
  have hpos (x) (hx : x ∈ S) : 0 ≤ u x ∧ 0 ≤ g x := by
    obtain ⟨e,he,hxe⟩ := h.fine.1.covers x (zone_sub h.max.valid.1 hx)
    obtain ⟨b,hb,-,hxb⟩ := hx
    exact ⟨(height_nonneg hw h.fine he).trans_eq (h.fine.1.histogram_eq X he hxe).symm,
      (height_nonneg hw h.max.valid hb).trans_eq (h.max.valid.1.histogram_eq X hb hxb).symm⟩
  have hpt (x) (hx : x ∈ S) : (u x-g x)^2 ≤
      (if t ≤ u x+g x then (u x-g x)^2 else 0) + (if g x < t then t*(g x-u x) else 0) +
      1/2*(u x-g x)^2 + {x | f x ≠ 0}.indicator (fun _ => 3/2*t^2) x +
      (1+L)*(u x-f x)^2 + t^2/(4*L) := by
    obtain ⟨hu,hg⟩ := hpos x hx
    have h5 : t*u x ≤ L*u x^2 + t^2/(4*L) := by
      have : L*u x^2 + t^2/(4*L) - t*u x = L*(u x-t/(2*L))^2 := by field_simp; ring
      nlinarith [mul_nonneg hL.le (sq_nonneg (u x-t/(2*L)))]
    have h6 : 0 ≤ t^2/(4*L) := by positivity
    have h7 : 0 ≤ (1+L)*(u x-f x)^2 := by positivity
    by_cases hx0 : f x = 0
    · rw [indicator_of_notMem (by simpa using hx0),hx0,sub_zero]
      split_ifs <;> nlinarith [mul_nonneg hu hg,sq_nonneg (u x-g x),sq_nonneg (u x),mul_nonneg ht.le hu,
        mul_nonneg ht.le hg,mul_nonneg hL.le (sq_nonneg (u x))]
    · rw [indicator_of_mem (by simpa using hx0)]
      split_ifs <;> nlinarith [mul_nonneg hu hg,sq_nonneg (u x-g x),sq_nonneg (g x-u x+t)]
  have i1 := hi fun u g => (u-g)^2
  have i2 := hi fun u g => if t ≤ u+g then (u-g)^2 else 0
  have i3 := hi fun u g => if g < t then t*(g-u) else 0
  have i4 : IntegrableOn ({x | f x ≠ 0}.indicator (fun _ => 3/2*t^2)) S :=
    (integrableOn_const hSfin).indicator hN
  have hum : Measurable u := by
    unfold u histogram
    exact Finset.measurable_sum _ fun e _ => measurable_const.indicator measurableSet_Ico
  have i5 : IntegrableOn (fun x => (u x-f x)^2) S := by
    have hh := (h.fine.1.integrate X (fun c x => (c-f x)^2) (fun c => by fun_prop)).1
    have := (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp hh
    exact this.mono_set (zone_sub h.max.valid.1)
  have i6 : IntegrableOn (fun _ : ℝ => t^2/(4*L)) S := integrableOn_const hSfin
  have hmono := setIntegral_mono_on i1
    ((((((i2.add i3).add (i1.const_mul (1/2))).add i4).add (i5.const_mul (1+L))).add i6)) hS hpt
  rw [integral_add' (((((i2.add i3).add (i1.const_mul (1/2))).add i4).add (i5.const_mul (1+L)))) i6,
    integral_add' ((((i2.add i3).add (i1.const_mul (1/2))).add i4)) (i5.const_mul (1+L)),
    integral_add' (((i2.add i3).add (i1.const_mul (1/2)))) i4,
    integral_add' ((i2.add i3)) (i1.const_mul (1/2)),integral_add' i2 i3,hzero,
    integral_const_mul,integral_const_mul,setIntegral_indicator hN,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul] at hmono
  have hhigh := fit_high hs h ha hH hM hD hq
  have hvol := zone_measure (q := q) h.max.valid.1
  have h8 : volume.real S*(t^2/(4*L)) ≤ t^2/(4*L) := mul_le_of_le_one_left (by positivity) hvol
  have h9 : r*t^2 ≤ M^2*A := by
    have := mul_le_mul_of_nonneg_left hs.sq (sq_nonneg M)
    unfold t; linarith
  have h10 : 0 ≤ volume.real (S ∩ {x | f x ≠ 0}) := measureReal_nonneg
  have h11 : r*(∫ x in S, if t ≤ u x+g x then (u x-g x)^2 else 0) ≤
      2/devC a*(A*(p*((2:ℝ)^a*H+w)) + A^2*M^(1-a)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hk]
    change devC a/2*(r*∫ x in S, if t ≤ u x+g x then (u x-g x)^2 else 0) ≤ _ at hhigh
    linarith
  have h12 := mul_le_mul_of_nonneg_left (hmono.trans (add_le_add_right h8 _)) hs.r0
  have h13 := mul_le_mul_of_nonneg_right h9 h10
  have h14 : r*(t^2/(4*L)) ≤ M^2*A/(4*L) := by
    rw [← mul_div_assoc]; gcongr
  have e1 : M^2*A/(2*L) = 2*(M^2*A/(4*L)) := by field_simp; norm_num
  have e2 : 4/devC a*(A*(p*((2:ℝ)^a*H+w)) + A^2*M^(1-a)) =
    2*(2/devC a*(A*(p*((2:ℝ)^a*H+w)) + A^2*M^(1-a))) := by ring
  change r*(∫ x in S, (u x-g x)^2) ≤ _*(_) + 3*M^2*A*volume.real (S ∩ {x | f x ≠ 0}) +
    2*(1+L)*(r*∫ x in S, (u x-f x)^2) + _
  rw [e1,e2]
  linarith

end OracleCount.WidthPower
