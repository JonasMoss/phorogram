module

public import TameBins.CriticalCut
public import TameBins.CriticalCrossMass
public import TameBins.CriticalCrossCut
import Mathlib.Tactic

/-!
# Block F: no bin reaches over a pole

`no_cross` is Lemma D of `oracle/notes/contents-proof.md`. Let `y` be half the distance of the place on
the arm. A bin that contains the pole is cut at the distance `y` on the arm, and also at the distance
`y` on the other side if it reaches further than `2 y` there. `no_bin` shows that this is a gain if the
count errors are small, and `chances` adds the probabilities of the three events.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends OracleCount

namespace Cross
open Cut

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {e : End} {D : Set ℝ} {A B C b c v w y δ L Q m τ : ℝ}

/-- The other side of the same point. -/
def opp (e : End) : End := ⟨e.z, -e.σ, -1, by rcases e.dir with h | h <;> simp [h], .inr rfl⟩

theorem far_opp (e : End) (x : ℝ) : far (opp e) x = -far e x := by simp [far, opp]

theorem Mid.symm {a b : ℝ} (h : Mid a v b) : Mid b v a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩
  · exact .inl ⟨h1, h2⟩

/-- The end of a bin on the side of the pole, and the other end. -/
theorem ends {l r x : ℝ} (e : End) (hl : l < x) (hr : x < r) (hz : e.z ∈ Icc l r) :
    ∃ a b, (a = l ∧ b = r ∨ a = r ∧ b = l) ∧ far e a ≤ 0 ∧ far e x < far e b := by
  unfold far
  rcases e.dir with h | h <;> rw [h]
  · exact ⟨l, r, .inl ⟨rfl, rfl⟩, by linarith [hz.1], by linarith⟩
  · exact ⟨r, l, .inr ⟨rfl, rfl⟩, by linarith [hz.2], by linarith⟩

/-- **The deterministic part.** `Q` and `m` are the expected counts on the two sides of the pole up
to the distance `y`. -/
theorem no_bin (hf : Density f) (hρ : e.ρ = -1) (hD : D.OrdConnected) {P : Bins} (hn : 0 < n)
    (hy : y = Real.exp (-w)) (hQ : Q = n * gapOf f (e.pt w) e.z)
    (hm : m = n * gapOf f e.z ((opp e).pt w)) (hQ0 : 0 < Q)
    (low : ∀ s, y < far e s → pop f n (e.pt w) s ≤ Q / (6 * y) * |s - e.pt w|)
    (g1 : ∀ s, Q ≤ pop f n (e.pt w) s → dev f X (e.pt w) s ^ 2 ≤ 1 / 100 * pop f n (e.pt w) s ^ 2)
    (g2 : ∀ s, y < far e s → y ≤ |s - e.pt w| →
      dev f X (e.pt w) s ^ 2 ≤ Q ^ 2 / (400 * y) * |s - e.pt w|)
    (g3 : ∀ s, 2 * y < far (opp e) s →
      dev f X ((opp e).pt w) s ^ 2 ≤ (Q + m) ^ 2 / (200 * y) * |s - (opp e).pt w|)
    (hP : NearD D f X (Q ^ 2 / (200 * y) / n ^ 2) P) {l r x : ℝ} (hlr : (l, r) ∈ P) (hl : l < x)
    (hr : x < r) (hx : far e x = 2 * y) : e.z ∉ Icc l r := by
  intro hz
  have hy0 : 0 < y := hy ▸ Real.exp_pos _
  obtain ⟨a, b, hab, ha, hb⟩ := ends e hl hr hz
  rw [hx] at hb
  have e1 : Real.exp (e.ρ * w) = y := by rw [hρ, neg_one_mul, hy]
  have e2 : Real.exp ((opp e).ρ * w) = y := by rw [opp, neg_one_mul, hy]
  have hp : far e (e.pt w) = y := by rw [far_pt, e1]
  have hp' : far e ((opp e).pt w) = -y := by
    rw [← neg_neg (far e _), ← far_opp, far_pt, e2]
  have h1 : Mid a (e.pt w) b := ((mid_iff e w a b).2 ⟨by rw [e1]; linarith, by rw [e1]; linarith⟩).1
  obtain ⟨h2, h3⟩ := near_val hf hP hD hlr hab h1
  have h4 : (n:ℝ) ^ 2 * (Q ^ 2 / (200 * y) / n ^ 2) < Q ^ 2 / (100 * y) := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ (by positivity)]
    gcongr; norm_num
  have hda : |a - e.pt w| = y - far e a := by rw [dist_at' (by rw [e1]; linarith), e1]
  have hdb : |b - e.pt w| = far e b - y := by rw [dist_at (by rw [e1]; linarith), e1]
  have hQs : ∀ s, far e s ≤ 0 → Q ≤ pop f n (e.pt w) s := fun s hs => by
    rw [hQ, pop_eq]
    gcongr
    refine gapOf_mono f (mem_far e ?_)
    rw [far_z, hp, uIcc_of_ge (by linarith)]; exact ⟨hs, hy0.le⟩
  rcases le_or_gt (-(2 * y)) (far e a) with h5 | h5
  · have := gain_one h1 hy0 hQ0 (by rw [hda]; constructor <;> linarith) (by rw [hdb]; linarith)
      (hQs a ha) (low b (by linarith)) (g1 a (hQs a ha)) (g2 b (by linarith) (by rw [hdb]; linarith))
    linarith
  · have h6 : Mid a ((opp e).pt w) (e.pt w) := by
      refine Mid.symm ((mid_iff (opp e) w _ a).2 ⟨?_, ?_⟩).1
      · rw [e2, far_opp, hp]; linarith
      · rw [e2, far_opp]; linarith
    have hpz : pop f n ((opp e).pt w) (e.pt w) = Q + m := by
      rw [pop_comm, pop_eq, gapOf_add f (y := e.z), hQ, hm, mul_add]
      refine mem_far e ?_
      rw [far_z, hp, hp', uIcc_of_ge (by linarith)]; constructor <;> linarith
    have hm0 : 0 ≤ m := by rw [hm]; exact mul_nonneg n.cast_nonneg gapOf_nonneg
    have := gain_two (y := y) h1 h6 hy0 hQ0 hm0 (by
        rw [← abs_far e, hp, hp', abs_of_pos (by linarith)]; ring) (by rw [hdb]; linarith) hpz
      (low b (by linarith)) (g1 _ (hQs _ (by rw [hp']; linarith)))
      (g2 b (by linarith) (by rw [hdb]; linarith)) (g3 a (by rw [far_opp]; linarith))
    linarith [h3 _ h6]

/-- The third event: the errors on the other side of the pole. `G` bounds the mean there. -/
theorem other_side (hA : MaxIneq A) (hf : Density f) {x K : ℝ} (hw : 1 ≤ w)
    (hy : y = Real.exp (-w)) (hK : 0 < K) (hB : 0 < B) (hm : 0 ≤ m) (hn : 0 < n)
    {S : Set ℝ} (hS : ∀ s ∈ S, y ≤ |s - x| ∧ pop f n x s ≤ (m / y + n * B) * |s - x|) :
    Rare f n ((1600 * A * w * (m + n * B * y) + 800 * A * (n * y)) / K) fun X => ∀ s ∈ S,
      dev f X x s ^ 2 ≤ K / (200 * y) * |s - x| := by
  have hA0 := hA.1
  have hy0 : 0 < y := hy ▸ Real.exp_pos _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set J := ⌈2 * w⌉₊ + 1
  have hJ : (J:ℝ) ≤ 4 * w := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * w)
    simp only [J]; push_cast; linarith
  have hJ2 : 1 ≤ y / 2 * 2 ^ J := by
    have h1 : Real.exp w ≤ 2 ^ ⌈2 * w⌉₊ := by
      calc Real.exp w ≤ Real.exp (Real.log 2 * (2 * w)) := by
            refine Real.exp_le_exp.2 ?_
            nlinarith [log_two_bounds.1]
        _ = (2:ℝ) ^ (2 * w) := (Real.rpow_def_of_pos two_pos _).symm
        _ ≤ (2:ℝ) ^ ((⌈2 * w⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    calc (1:ℝ) = y * Real.exp w := by rw [hy, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ y * 2 ^ ⌈2 * w⌉₊ := by gcongr
      _ = _ := by simp only [J]; rw [pow_succ]; ring
  have e1 := dev_scales (n := n) hA hf (G := m / y + n * B) (c := K / (200 * y)) (h₀ := y / 2)
    (by positivity) (by positivity) (by positivity) one_le_two x J
  have e2 := dev_long (n := n) (v := x) (S := {s | 1 ≤ |s - x|}) hA hf (G := n)
    (c := K / (200 * y)) hn' (by positivity) one_pos fun s hs => ⟨hs, by
      rw [div_one, pop_eq]
      refine mul_le_mul_of_nonneg_left ((gapOf_le_one f _ _).trans ?_) n.cast_nonneg
      exact Real.one_le_sqrt.2 hs⟩
  refine (e1.and e2 (by positivity) (by positivity)).mono ?_ fun X hX s hs => ?_
  · calc _ = (400 * A * J * (m + n * B * y) + 800 * A * (n * y)) / K := by field_simp; ring
      _ ≤ (400 * A * (4 * w) * (m + n * B * y) + 800 * A * (n * y)) / K := by gcongr
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := hS s hs
    rcases le_total |s - x| 1 with h3 | h3
    · exact hX.1 s (by linarith) (h3.trans hJ2) h2
    · exact hX.2 s h3

/-- The three probabilities together. -/
theorem chances {N : ℝ} (hA0 : 0 < A) (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ)
    (hw1 : 1 ≤ w) (hy0 : 0 < y) (hL0 : 0 < L) (hQ0 : 0 < Q) (hm0 : 0 ≤ m) (hQL : c * (w * L) ≤ Q)
    (hyQ : N * y ≤ Q) (hLK : (400 * A / c + 1600 * A * C / c ^ 2 + 1600 * A * (1 + B) / c +
      800 * A / c) / δ ≤ L) :
    4 * A / (1 / 100 * Q) + 4 * A * (C * L) / (Q ^ 2 / (400 * y) * y) +
      (1600 * A * w * (m + N * B * y) + 800 * A * (N * y)) / (Q + m) ^ 2 ≤ δ := by
  have hcL : c * L ≤ Q := le_trans (by nlinarith [mul_pos hc hL0]) hQL
  set K := 400 * A / c + 1600 * A * C / c ^ 2 + 1600 * A * (1 + B) / c + 800 * A / c
  have k1 : 4 * A / (1 / 100 * Q) ≤ 400 * A / c / L := by
    calc _ = 400 * A / Q := by field_simp; ring
      _ ≤ 400 * A / (c * L) := by gcongr
      _ = _ := by field_simp
  have k2 : 4 * A * (C * L) / (Q ^ 2 / (400 * y) * y) ≤ 1600 * A * C / c ^ 2 / L := by
    calc _ = 1600 * A * C * L / Q ^ 2 := by field_simp; ring
      _ ≤ 1600 * A * C * L / (c * L) ^ 2 := by gcongr
      _ = _ := by field_simp
  have k3 : (1600 * A * w * (m + N * B * y) + 800 * A * (N * y)) / (Q + m) ^ 2 ≤
      1600 * A * (1 + B) / c / L + 800 * A / c / L := by
    have q1 : m + N * B * y ≤ (1 + B) * (Q + m) := by
      nlinarith [mul_le_mul_of_nonneg_left hyQ hB.le, mul_nonneg hB.le hm0]
    have q2 : Q ≤ Q + m := by linarith
    have q3 : 1 / (Q + m) ≤ 1 / (c * L) := by gcongr; linarith
    have q4 : w / (Q + m) ≤ 1 / (c * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc _ ≤ (1600 * A * w * ((1 + B) * (Q + m)) + 800 * A * (Q + m)) / (Q + m) ^ 2 := by
          gcongr; linarith
      _ = 1600 * A * (1 + B) * (w / (Q + m)) + 800 * A * (1 / (Q + m)) := by field_simp
      _ ≤ 1600 * A * (1 + B) * (1 / (c * L)) + 800 * A * (1 / (c * L)) := by gcongr
      _ = _ := by field_simp
  have k4 : K / L ≤ δ := by rwa [div_le_iff₀ hL0, mul_comm, ← div_le_iff₀ hδ]
  have k5 : K / L = 400 * A / c / L + 1600 * A * C / c ^ 2 / L +
      (1600 * A * (1 + B) / c / L + 800 * A / c / L) := by simp only [K]; ring
  linarith

end Cross

open Cut
open TameBins.Profile.Tails.Cross

/-- **Block F.** With a probability close to one, no bin of a near fit reaches from a place far out on
an arm to the pole. -/
theorem no_cross : NoCross := by
  intro f D hf hl hD e p hρ h hL δ hδ
  have hd := hf.density
  obtain ⟨A, hA⟩ := dev_sup
  have hA0 := hA.1
  obtain ⟨b, hb1, hb⟩ := exists_flat hd.integrable h hL
  obtain ⟨v₁, h1⟩ := low_gap hd hb
  obtain ⟨C, hC, h2⟩ := far_gap hd hb
  obtain ⟨c, hc, v₂, h3⟩ := mass_ge hd h hL hρ
  obtain ⟨v₃, B', hB', h4⟩ := other_gap (e := opp e) hf rfl
  set B := B' + 1
  have hB : 0 < B := by positivity
  have hψb := hb.pos b self_mem_Ici
  set K := 400 * A / c + 1600 * A * C / c ^ 2 + 1600 * A * (1 + B) / c + 800 * A / c
  have hK : 0 < K := by positivity
  set V := v₁ ⊔ v₂ ⊔ v₃ ⊔ (b + 1) ⊔ 6 / c ⊔ 1 / (c * e.psi f b)
  refine ⟨2 * K / δ, V, fun n v hv hn => ?_⟩
  set w := v + Real.log 2
  have hvw : v ≤ w := by linarith [log_two_bounds.1]
  have hVw : V ≤ w := le_trans hv hvw
  obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := by simpa only [V, sup_le_iff] using hVw
  have hvb : b + 1 ≤ v := by
    obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := by simpa only [V, sup_le_iff] using (show V ≤ v from hv)
    exact h
  have hw1 : 1 ≤ w := by linarith
  have hbw : w ∈ Ici b := by simp only [mem_Ici]; linarith
  set y := Real.exp (-w) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have e1 : Real.exp (e.ρ * w) = y := by rw [hρ, neg_one_mul]
  have e2 : Real.exp ((opp e).ρ * w) = y := by rw [opp, neg_one_mul]
  have hψ := hb.pos w hbw
  set L := n * e.psi f w
  -- the strength at the two places
  have hL2 : n * e.psi f v ≤ 2 * L := by
    have h5 := hb.le v (by simp only [mem_Ici]; linarith) w hbw
    have h6 : Real.exp (|v - w| / 250) ≤ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hvw)]
      calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by
            simp only [w]; linarith [log_two_bounds.1])
        _ = 2 := Real.exp_log two_pos
    calc n * e.psi f v ≤ n * (2 * e.psi f w) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) n.cast_nonneg
          gcongr
      _ = _ := by ring
  have hLK : K / δ ≤ L := by
    have : 2 * K / δ = 2 * (K / δ) := by ring
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLK
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [L, h0] at hL0
    · exact h0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  -- the masses on the two sides of the pole
  set M := gapOf f (e.pt w) e.z
  have hM : c * (w * e.psi f w) ≤ M := h3 w w2
  have hyM : y ≤ M := by
    refine le_trans ?_ hM
    have h5 := hb.le b self_mem_Ici w hbw
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hbw)] at h5
    have h6 : e.psi f b * Real.exp (-w) ≤ e.psi f w := by
      calc _ ≤ Real.exp ((w - b) / 250) * e.psi f w * Real.exp (-w) := by gcongr
        _ = Real.exp ((w - b) / 250 + -w) * e.psi f w := by rw [Real.exp_add]; ring
        _ ≤ 1 * e.psi f w := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
        _ = _ := one_mul _
    rw [div_le_iff₀ (by positivity)] at w6
    calc y ≤ w * (c * e.psi f b) * y := le_mul_of_one_le_left hy0.le w6
      _ = c * (w * (e.psi f b * Real.exp (-w))) := by rw [hy]; ring
      _ ≤ _ := by gcongr
  set Q := n * M with hQ
  set m := n * gapOf f e.z ((opp e).pt w) with hm
  have hm0 : 0 ≤ m := mul_nonneg n.cast_nonneg gapOf_nonneg
  have hQL : c * (w * L) ≤ Q := by
    calc c * (w * L) = n * (c * (w * e.psi f w)) := by simp only [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM n.cast_nonneg
  have hcL : c * L ≤ Q := le_trans (by nlinarith [mul_pos hc hL0]) hQL
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hcL
  have h6L : 6 * L ≤ Q := by
    rw [div_le_iff₀ hc] at w5
    refine le_trans ?_ hQL
    nlinarith
  have hyQ : n * y ≤ Q := mul_le_mul_of_nonneg_left hyM n.cast_nonneg
  -- the events
  have g1 := dev_rel (n := n) (v := e.pt w) hA hd (q := Q) (η := 1 / 100) hQ0 (by norm_num)
  have g2 := dev_long (n := n) (v := e.pt w) (S := {s | y < far e s ∧ y ≤ |s - e.pt w|}) hA hd
    (G := C * L) (c := Q ^ 2 / (400 * y)) (by positivity) (by positivity) hy0 fun s hs => ⟨hs.2, by
      have := h2 w w4 s (by rw [e1]; exact hs.1) (by rw [e1]; exact hs.2)
      rw [e1] at this
      rw [pop_eq]
      exact (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq (by ring)⟩
  have g3 := other_side (n := n) (K := (Q + m) ^ 2) (x := (opp e).pt w) (B := B)
    (S := {s | 2 * y < far (opp e) s}) hA hd hw1 hy (by positivity) hB hm0 hn0 fun s hs => by
      have hs' : 2 * y < far (opp e) s := hs
      constructor
      · rw [dist_at (by rw [e2]; linarith), e2]; linarith
      · have h5 := h4 w w3 s (by linarith)
        rw [pop_eq]
        refine (mul_le_mul_of_nonneg_left h5 n.cast_nonneg).trans ?_
        rw [← mul_assoc, mul_add, ← mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have : (n:ℝ) * B' ≤ n * B := mul_le_mul_of_nonneg_left (by simp only [B]; linarith) n.cast_nonneg
        exact add_le_add_right this _
  refine ((((g1.and g2 (by positivity) (by positivity)).and g3 (by positivity)
    (by positivity)).mono (δ' := δ) ?_ (Q := fun X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      ∀ b ∈ B, b.1 < e.pt v → e.pt v < b.2 → e.z ∉ Icc b.1 b.2)) ?_)
  · exact chances hA0 hB hC hc hδ hw1 hy0 hL0 hQ0 hm0 hQL hyQ hLK
  · rintro X ⟨⟨t1, t2⟩, t3⟩
    refine ⟨Q ^ 2 / (200 * y) / n ^ 2, by positivity, fun P hP b' hb' hl hr => ?_⟩
    refine no_bin hd hρ hD.interval hn0 hy hQ hm hQ0 (fun s hs => ?_) t1
      (fun s hs hs' => t2 s ⟨hs, hs'⟩) t3 hP hb' hl hr ?_
    · have := h1 w w1 s (by rw [e1]; exact hs)
      rw [e1] at this
      rw [pop_eq]
      calc _ ≤ n * (e.psi f w / y * |s - e.pt w|) := by gcongr
        _ = 6 * L / (6 * y) * |s - e.pt w| := by simp only [L]; field_simp
        _ ≤ _ := by gcongr
    · rw [far_pt, hρ, neg_one_mul, hy]
      simp only [w]
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
      field_simp

end TameBins.Profile.Tails
