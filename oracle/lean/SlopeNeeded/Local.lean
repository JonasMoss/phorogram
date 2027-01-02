module

public import SlopeNeeded.Const
public import SlopeNeeded.Law
public import PilotFine.Step
import Mathlib.Tactic

/-! # The bound near one slope

`local_needed`: let s₀ differ from f' at a common Lebesgue point with f > 0 and f' ≠ 0. For all slopes
s near s₀ at the same time, no partition is within c n^{-2/3} of the best one both for f and for the
primitive of s, with high probability. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine

variable {f g s₀ : ℝ → ℝ} {x : ℝ}

/-- The constants for an interval around the point x. -/
theorem local_needed (hD : Dens f g) (hs₀ : SqInt s₀) (hx : x ∈ Ioo (0:ℝ) 1) (hfx : 0 < f x)
    (ha : g x ≠ 0) (hne : s₀ x ≠ g x) (hg : LebPoint g x) (hs : LebPoint s₀ x) :
    ∃ c > 0, ∃ β > 0, ∃ r > 0, ∀ ν > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ),
      MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ ν ∧ ∀ X ∈ E, Reg f X ∧ ∀ s, SqInt s →
        ∫ y in (0:ℝ)..1, |s y - s₀ y| ≤ r → ∀ w ε B, β/(n:ℝ)^(1/3:ℝ) ≤ w → Short w B →
          NearBest f X w ε B → NearBest (primit s) X w ε B → c/((n:ℝ)^(1/3:ℝ))^2 < ε := by
  classical
  -- the constants of a window
  set a := g x with had
  set t := s₀ x with htd
  let lo := f x/2
  let hi := max 1 (2*f x)
  have hlo : 0 < lo := half_pos hfx
  have hhi : 1 ≤ hi := le_max_left _ _
  have hhi0 : 0 < hi := by linarith
  obtain ⟨H₀, hH₀, hlaw⟩ := track_law
  obtain ⟨σ, θ, L, h, κ, ϑ, d, μ, M, hθ, hθ1, hσ, Z⟩ :=
    exists_size ha hne hlo hhi (show 1 ≤ H₀+4 by linarith)
  have hd := Z.d_pos
  have hh := Z.h0
  have hϑ := Z.ϑ0
  have hL := Z.wide.one
  have hM0 : (0:ℝ) < M := by have := Z.M1; exact_mod_cast this
  obtain ⟨q, N, hq, hq1, hlaw⟩ := hlaw d (κ/2) (M/(lo*h)) hd (half_pos Z.κ0) (by positivity)
  have hW : 0 < packW d := by unfold packW; positivity
  -- the interval
  let ω := min (|a|/16) (q*lo*ϑ/(6144*packW d*hi))
  have ha' := abs_pos.mpr ha
  have hω : 0 < ω := lt_min (by positivity) (by positivity)
  have hω1 : ω ≤ |a|/16 := min_le_left _ _
  have hω2 : 12*hi*ω/ϑ ≤ q*lo/(512*packW d) := by
    have h1 : ω ≤ q*lo*ϑ/(6144*packW d*hi) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12*hi/ϑ by positivity)
    refine (le_of_eq_of_le (by ring) h2).trans_eq ?_
    field_simp; norm_num
  obtain ⟨δ₁, hδ₁, h1⟩ := hg ω hω
  obtain ⟨δ₂, hδ₂, h2⟩ := hs ω hω
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuous_iff.mp hD.cont x (f x/2) hlo
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂)
    (lt_min hδ₃ (lt_min hx.1 (sub_pos.mpr hx.2))))
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ : (ρ < δ₁ ∧ ρ < δ₂) ∧ ρ < δ₃ ∧ ρ < x ∧ ρ < 1-x := by
    simpa only [lt_min_iff] using hρ'
  let A := x-ρ
  let A' := x+ρ
  have eA : A'-A = 2*ρ := by simp only [A, A']; ring
  have sp : Spot f lo hi A A' := by
    have key (y) (hy : y ∈ Icc A A') : |f y - f x| < f x/2 := by
      have := h3 y (by
        rw [Real.dist_eq]
        refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) r3 <;> linarith [hy.1, hy.2])
      rwa [Real.dist_eq] at this
    refine ⟨by simp only [A]; linarith, by simp only [A, A']; linarith, by simp only [A']; linarith,
      hlo, fun y hy => ?_, fun y hy => ?_⟩
    · have := (abs_lt.mp (key y hy)).1; simp only [lo]; linarith
    · have := (abs_lt.mp (key y hy)).2
      exact le_trans (by linarith) (le_max_right _ _)
  have hAB := sp.lt
  have hAB0 : 0 < A'-A := sub_pos.mpr hAB
  have m1 := h1 A A' (by simp only [A]; linarith) (by simp only [A']; linarith) hAB
    (by simp only [A]; linarith) (by simp only [A']; linarith)
  have m2 := h2 A A' (by simp only [A]; linarith) (by simp only [A']; linarith) hAB
    (by simp only [A]; linarith) (by simp only [A']; linarith)
  obtain ⟨c₀, hc₀, hin⟩ := inside_of_cheap hD sp (a := a) (by
    have := mul_le_mul_of_nonneg_right hω1 hAB0.le
    have := mul_pos ha' hAB0
    linarith)
  obtain ⟨β₀, hβ₀, hshort⟩ := exists_short hD (half_pos hc₀)
  let G := min 1 (winGain σ h M)
  have hG : 0 < G := lt_min one_pos Z.gain_pos
  let c₁ := q*lo*(A'-A)/(512*packW d)
  have hc₁ : 0 < c₁ := by positivity
  let c := min (c₁*G/6) (c₀/4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  -- the start of the inner part of a window
  have hy : ∀ T p : ℝ, ∃ y, 0 < T → T*prim f (A+(A'-A)/4) ≤ p → p+d ≤ T*prim f (A'-(A'-A)/4) →
      Place f A A' hi L h d T p y := by
    intro T p
    by_cases hc : 0 < T ∧ T*prim f (A+(A'-A)/4) ≤ p ∧ p+d ≤ T*prim f (A'-(A'-A)/4)
    · obtain ⟨hT, hp1, hp2⟩ := hc
      have e1 := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(A'-A)/4 by linarith)) hT.le
      have e2 := mul_le_mul_of_nonneg_left (hD.mono (show A'-(A'-A)/4 ≤ A' by linarith)) hT.le
      have e3 := Z.hd
      have e4 : 0 < hi*h := by positivity
      have e5 : 0 < hi*(2*M*h) := by positivity
      obtain ⟨y, hy, hyt⟩ := time_onto (T := T) (t := p+2*L+hi*h) hD.cont hAB.le
        ⟨by linarith, by linarith⟩
      exact ⟨y, fun _ _ _ => ⟨hy, hyt, by linarith, by linarith⟩⟩
    · exact ⟨0, fun h1 h2 h3 => (hc ⟨h1, h2, h3⟩).elim⟩
  choose y hy using hy
  refine ⟨c, hc, max β₀ (2*h), lt_max_of_lt_left hβ₀, ω*(A'-A), by positivity, fun ν hν => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hev := window_law hD sp hd hq hq1 hH₀ hlaw (fun T p => peaks f T σ lo h (y T p) M)
    (fun T hT p hp hp' => by
      obtain ⟨z1, -, z3, -, -⟩ := (hy T p hT hp hp').peaks hD sp Z hT
      refine ⟨z1, z3 p (.inl ?_)⟩
      rw [(hy T p hT hp hp').time]; linarith [mul_pos hhi0 hh]) hν
  filter_upwards [hev, ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (4/κ),
    ht.eventually (hshort (max β₀ (2*h)) (le_max_left _ _))] with n hE hT1 hTκ hsh
  obtain ⟨E, hEm, hEp, hE⟩ := hE
  refine ⟨E, hEm, hEp, fun X hX => ?_⟩
  obtain ⟨I, hI⟩ := hE X hX
  refine ⟨hI.reg, fun s hs hsr w ε B hw hB hBf hBs => ?_⟩
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT : 0 < T := by linarith
  by_contra! hε
  have hε1 : ε ≤ c₀/4 := by
    refine hε.trans ((div_le_self hc.le ?_).trans (min_le_right _ _))
    nlinarith
  -- bins that meet a window are short
  obtain ⟨C, hC, hCl⟩ := hsh n X hn hI.reg hI.osc
  have hcheap : lossOf f X B < c₀ := by
    have := hBf C ⟨hC.1, fun e he => (hC.2 e he).trans hw⟩
    linarith
  have hins (p) (hp : p ∈ I) : Inside f A A' T d p B := by
    intro e he z hz hzt hze
    obtain ⟨g1, g2, -⟩ := hI.good p hp
    refine hin n X B hB.1 hcheap e he z ⟨?_, ?_⟩ hze
    · by_contra! hlt
      have := mul_lt_mul_of_pos_left (hD.prim_lt hlt (.inl (sp.fpos hz))) hT
      linarith [hzt.1]
    · by_contra! hlt
      have := mul_lt_mul_of_pos_left (hD.prim_lt hlt (.inr (sp.fpos hz))) hT
      linarith [hzt.2]
  -- the set where the slopes are not flat
  have hdev : SqInt (slopeDev g s a t) := by
    have i1 (φ : ℝ → ℝ) (hφ : SqInt φ) (b : ℝ) : SqInt fun z => |φ z - b| := by
      refine ⟨fun u v => ((hφ.int u v).sub intervalIntegrable_const).abs, fun u v => ?_⟩
      have : (fun z => |φ z - b|^2) = fun z => φ z ^ 2 - 2*b*φ z + b^2 := by
        ext z; rw [sq_abs]; ring
      rw [this]
      exact ((hφ.sq _ _).sub ((hφ.int _ _).const_mul _)).add intervalIntegrable_const
    exact SqInt.add (i1 g ⟨hD.int, hD.sq⟩ a) (i1 s hs t)
  have hψ : ∫ z in A..A', slopeDev g s a t z ≤ 3*ω*(A'-A) := by
    have i1 : IntervalIntegrable (fun z => |g z - a|) volume A A' := hD.dev_int _ _ _
    have i2 : IntervalIntegrable (fun z => |s₀ z - t|) volume A A' :=
      ((hs₀.int _ _).sub intervalIntegrable_const).abs
    have i3 (u v : ℝ) : IntervalIntegrable (fun z => |s z - s₀ z|) volume u v :=
      ((hs.int _ _).sub (hs₀.int _ _)).abs
    have k1 : (∫ z in A..A', slopeDev g s a t z) ≤
        ∫ z in A..A', (|g z - a| + |s₀ z - t| + |s z - s₀ z|) := by
      refine intervalIntegral.integral_mono_on hAB.le (hdev.int _ _) ((i1.add i2).add (i3 _ _))
        fun z _ => ?_
      have := abs_sub_le (s z) (s₀ z) t
      simp only [slopeDev]; linarith
    rw [intervalIntegral.integral_add (i1.add i2) (i3 _ _), intervalIntegral.integral_add i1 i2] at k1
    have k2 : (∫ z in A..A', |s z - s₀ z|) ≤ ∫ z in (0:ℝ)..1, |s z - s₀ z| :=
      intervalIntegral.integral_mono_interval sp.left hAB.le sp.right
        (Eventually.of_forall fun _ => abs_nonneg _) (i3 _ _)
    linarith
  obtain ⟨O, hOm, hO, hOv⟩ := PilotLower.exists_flat hdev (fun z => by unfold slopeDev; positivity) hϑ hAB.le
  have hψ0 : 0 ≤ ∫ z in A..A', slopeDev g s a t z :=
    intervalIntegral.integral_nonneg_of_forall hAB.le fun z => by unfold slopeDev; positivity
  have hOr : volume.real (O ∩ Icc A A') ≤ 4/ϑ*(3*ω*(A'-A)) := by
    have k1 : volume.real (O ∩ Icc A A') ≤ 4/ϑ * ∫ z in A..A', slopeDev g s a t z :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans hOv)
    exact k1.trans (mul_le_mul_of_nonneg_left hψ (by positivity))
  -- most windows are good for s
  let J := I.filter fun p => Meets f A A' T L d p O
  have hIp (p) (hp : p ∈ I) : Place f A A' hi L h d T p (y T p) :=
    hy T p hT (hI.good p hp).1 (hI.good p hp).2.1
  have hbad := few_unmet (L := L) (I := I.filter fun p => ¬ Meets f A A' T L d p O) hD sp hT hL hOm
    (hI.dis.subset (by exact_mod_cast Finset.filter_subset _ _)) fun p hp => by
      obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hp
      exact ⟨(hIp p h4).left, (hIp p h4).right, h5⟩
  have hsplit : (J.card:ℝ) + (I.filter fun p => ¬ Meets f A A' T L d p O).card = I.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) _
  have hJ : c₁*T ≤ J.card := by
    have k1 := hI.many
    have k2 := mul_le_mul_of_nonneg_left hOr (show 0 ≤ T*hi by positivity)
    have k3 := mul_le_mul_of_nonneg_left hω2 (show 0 ≤ (A'-A)*T by positivity)
    have e1 : T*hi*(4/ϑ*(3*ω*(A'-A))) = (A'-A)*T*(12*hi*ω/ϑ) := by ring
    have e2 : (A'-A)*T*(q*lo/(512*packW d)) = c₁*T := by simp only [c₁]; ring
    have e3 : q*lo*(A'-A)/(256*packW d)*T = 2*(c₁*T) := by
      simp only [c₁]; field_simp; norm_num
    linarith
  have hcount := many_windows (y := y T) (I := J) hD sp Z hT hn hs.int hO hθ hθ1 hσ hB (by
      refine le_trans ?_ hw
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hT.le) hBf hBs
    (hI.dis.subset (by exact_mod_cast Finset.filter_subset _ _)) fun p hp => by
      obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hp
      exact ⟨hIp p h4, quiet (hIp p h4) hD sp Z hT1 hTκ hn hI.reg le_rfl hH₀ (hI.good p h4).2.2,
        h5, hins p h4⟩
  have k1 := mul_le_mul_of_nonneg_right hJ hG.le
  have k2 : (n:ℝ)*ε ≤ c₁*G/6*T := by
    have e1 : (n:ℝ)*(c/T^2) = c*T := by rw [hn]; field_simp
    refine (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg n)).trans (e1.le.trans ?_)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le
  have k3 : 0 < c₁*G*T := by positivity
  change (J.card:ℝ)*G ≤ _ at hcount
  linarith

end OracleCount.SlopeNeeded
