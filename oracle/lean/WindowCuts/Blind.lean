import WindowCuts.CartPath

/-! # What does not see the inside of a bin -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l s r b a c x : ℝ} {w v : ℝ → ℝ}

/-- f depends on the path outside the inner part of [s,s+r] only. -/
def Blind (s r b : ℝ) {T : Type} (f : Path → T) : Prop :=
  ∀ W V : Path, (∀ x, x ≤ s+b ∨ s+r-b ≤ x → W x = V x) → f W = f V

theorem Blind.redraw {T : Type} {f : Path → T} (hf : Blind s r b f) (h : 4*b < r) (hb : 0 ≤ b) (W : Path) (z : ℝ) :
    f (redraw s r b (W, z)) = f W := hf _ _ fun x hx => by rw [redraw_apply, tent_out h hx hb, mul_zero, add_zero]

theorem Blind.left {T : Type} {f : Path → T} (hf : Blind s r b f) (hr : 0 ≤ r) : Blind s (r/2) b f :=
  fun W V h => hf W V fun x hx => h x (hx.imp id fun h => by linarith)

theorem Blind.right {T : Type} {f : Path → T} (hf : Blind s r b f) (hr : 0 ≤ r) : Blind (s+r/2) (r/2) b f :=
  fun W V h => hf W V fun x hx => h x (hx.imp (fun h => by linarith) fun h => by linarith)

theorem first_congr {f g : ℝ → ℝ} (h : ∀ p ∈ win ε, f p = g p) : first ε f = first ε g := by
  unfold first; congr 1; ext p
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨hp, hq⟩ <;> refine ⟨hp, fun q hq' => ?_⟩
  · rw [← h p hp, ← h q hq']; exact hq q hq'
  · rw [h p hp, h q hq']; exact hq q hq'

/-- The choice depends on the path at the ends and at the allowed places. -/
theorem known_congr (ha : w a = v a) (hc : w c = v c) (h : ∀ p ∈ win ε, w (place a c p) = v (place a c p)) :
    knownFrac ε w a c = knownFrac ε v a c :=
  first_congr fun p hp => by simp only [after, cost, ha, hc, h p hp]

theorem data_congr (ha : w a = v a) (hc : w c = v c) (h : ∀ p ∈ win ε, w (place a c p) = v (place a c p)) :
    dataFrac ε w a c = dataFrac ε v a c :=
  first_congr fun p hp => by simp only [seen, bump, ha, hc, h p hp]

theorem noi_congr {p : ℝ} (ha : w a = v a) (hc : w c = v c) (h : w (place a c p) = v (place a c p)) :
    noi w a c p = noi v a c p := by simp only [noi, zed, ha, hc, h]

theorem win_in (h : a < c) (h1 : ε < 1/2) {p : ℝ} (hp : p ∈ win ε) : place a c p ∈ Ioo a c := place_mem h (win_sub h1 hp)

theorem slim_congr (h0 : 0 ≤ ε) (h1 : ε < 1/2) (d : ℕ) : ∀ {a c}, a < c → Continuous w → (∀ x ∈ Icc a c, w x = v x) →
    slim ε w d a c = slim ε v d a c := by
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro a c h hw e
    have ea := e a ⟨le_rfl, h.le⟩
    have ec := e c ⟨h.le, le_rfl⟩
    have ep : ∀ p ∈ win ε, w (place a c p) = v (place a c p) := fun p hp => e _ (Ioo_subset_Icc_self (win_in h h1 hp))
    have hk := (known_spec hw h h0 h1).1
    have hu := win_in h h1 hk
    rw [slim, slim, ← known_congr ea ec ep, ← noi_congr ea ec (ep _ hk),
      ih hu.1 hw fun x hx => e x ⟨hx.1, hx.2.trans hu.2.le⟩, ih hu.2 hw fun x hx => e x ⟨hu.1.le.trans hx.1, hx.2⟩]

theorem trim_congr (h0 : 0 ≤ ε) (h1 : ε < 1/2) (d : ℕ) : ∀ {a c}, a < c → Continuous w → (∀ x ∈ Icc a c, w x = v x) →
    trim ε w d a c = trim ε v d a c := by
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro a c h hw e
    have ea := e a ⟨le_rfl, h.le⟩
    have ec := e c ⟨h.le, le_rfl⟩
    have ep : ∀ p ∈ win ε, w (place a c p) = v (place a c p) := fun p hp => e _ (Ioo_subset_Icc_self (win_in h h1 hp))
    have hk := (data_spec hw h h0 h1).1
    have hu := win_in h h1 hk
    rw [trim, trim, ← data_congr ea ec ep, ← noi_congr ea ec (ep _ hk),
      ih hu.1 hw fun x hx => e x ⟨hx.1, hx.2.trans hu.2.le⟩, ih hu.2 hw fun x hx => e x ⟨hu.1.le.trans hx.1, hx.2⟩]

/-- The bin (a,c) belongs to the ideal bin [s,s+r] of a tree on [0,l]. -/
structure Close (ε l s r a c : ℝ) : Prop where
  s0 : 0 ≤ s
  a0 : 0 ≤ a
  rl : r ≤ l
  ha : |a-s| ≤ 4*ε*(l-r)
  hc : |c-(s+r)| ≤ 4*ε*(l-r)

theorem Close.start (hl : 0 ≤ l) : Close ε l 0 l 0 l := ⟨le_rfl, le_rfl, le_rfl, by simp, by simp⟩

variable (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hr : 256*ε*l ≤ r) (l0 : 0 < l) (H : Close ε l s r a c)
include h0 h1 hr l0 H

theorem Close.cut {p : ℝ} (hp : p ∈ win ε) : |place a c p-(s+r/2)| ≤ 4*ε*(l-r/2) := by
  have a1 := abs_le.mp H.ha
  have a2 := abs_le.mp H.hc
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  set δ := 4*ε*(l-r)
  have δ0 : 0 ≤ δ := by have := sub_nonneg.mpr H.rl; positivity
  have δ1 : 2*δ ≤ r := by
    have : ε*(l-r) ≤ ε*l := by gcongr; linarith
    have : 0 < ε*l := by positivity
    simp only [δ]; linarith
  have e : place a c p-(s+r/2) = ((a-s)+(c-(s+r)))/2 + (p-1/2)*(c-a) := by unfold place; ring
  have k1 : |(p-1/2)*(c-a)| ≤ ε*(r+2*δ) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) h0.le
  have k2 := abs_le.mp k1
  have k3 : δ+ε*(r+2*δ) ≤ 4*ε*(l-r/2) := by
    have : ε*(2*δ) ≤ ε*r := by gcongr
    simp only [δ] at this ⊢; nlinarith
  rw [e, abs_le]; constructor <;> linarith

theorem Close.near : Near ε s r (4*ε*l) a c := by
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have : 4*ε*(l-r) ≤ 4*ε*l := by gcongr; linarith
  have : 4*ε*(l-r/2) ≤ 4*ε*l := by gcongr; linarith
  exact ⟨h0.le, h1, H.s0, by positivity, by linarith, H.a0, H.ha.trans (by linarith), H.hc.trans (by linarith),
    fun p hp => (H.cut h0 h1 hr l0 hp).trans (by linarith)⟩

theorem Close.kids {p : ℝ} (hp : p ∈ win ε) : Close ε l s (r/2) a (place a c p) ∧ Close ε l (s+r/2) (r/2) (place a c p) c := by
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have k : 4*ε*(l-r) ≤ 4*ε*(l-r/2) := by gcongr; linarith
  have hu := win_in (H.near h0 h1 hr l0).lt (by linarith) hp
  have hc := H.cut h0 h1 hr l0 hp
  exact ⟨⟨H.s0, H.a0, by linarith [H.rl], H.ha.trans k, hc⟩,
    ⟨by linarith [H.s0], H.a0.trans hu.1.le, by linarith [H.rl], hc, by rw [show s+r/2+r/2 = s+r by ring]; exact H.hc.trans k⟩⟩

end OracleCount.RandomCuts.WindowCuts
