import WindowCuts.Blind
import WindowCuts.Move

/-! # A random bin close to a fixed one -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l s r : ℝ} {a c : Path → ℝ}

/-- f depends on the path near the ends and the middle and outside [s,s+r] only. -/
def Keen (s r b : ℝ) {T : Type} (f : Path → T) : Prop :=
  ∀ W V : Path, (∀ x, x ≤ s+b ∨ (s+r/2-b ≤ x ∧ x ≤ s+r/2+b) ∨ s+r-b ≤ x → W x = V x) → f W = f V

variable {b : ℝ} {T : Type} {f : Path → T}

theorem Blind.keen (hf : Blind s r b f) : Keen s r b f := fun W V h => hf W V fun x hx => h x (hx.imp_right Or.inr)

theorem Keen.left (hf : Keen s r b f) (h : 4*b ≤ r) (hb : 0 ≤ b) : Blind s (r/2) b f := fun W V h' => hf W V fun x hx => h' x (by
  rcases hx with hx | hx | hx
  · exact Or.inl hx
  · exact Or.inr hx.1
  · exact Or.inr (by linarith))

theorem Keen.right (hf : Keen s r b f) (h : 4*b ≤ r) (hb : 0 ≤ b) : Blind (s+r/2) (r/2) b f := fun W V h' => hf W V fun x hx => h' x (by
  rcases hx with hx | hx | hx
  · exact Or.inl (by linarith)
  · exact Or.inl hx.2
  · exact Or.inr (by linarith))

/-- A random bin close to [s,s+r] that does not see the inside. -/
structure Frame (ε l s r : ℝ) (a c : Path → ℝ) : Prop where
  am : Measurable a
  cm : Measurable c
  ab : Blind s r (4*ε*l) a
  cb : Blind s r (4*ε*l) c
  cl : ∀ W, Close ε l s r (a W) (c W)

variable (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hr : 256*ε*l ≤ r) (l0 : 0 < l) (H : Frame ε l s r a c)
include h0 h1 hr l0 H

theorem Frame.near (W : Path) : Near ε s r (4*ε*l) (a W) (c W) := (H.cl W).near h0 h1 hr l0

theorem Frame.lt (W : Path) : a W < c W := (H.near h0 h1 hr l0 W).lt

/-- Two paths that agree near the ends and the middle agree at the ends and at the allowed cuts. -/
theorem Frame.agree {W V : Path} (h : ∀ x, x ≤ s+4*ε*l ∨ (s+r/2-4*ε*l ≤ x ∧ x ≤ s+r/2+4*ε*l) ∨ s+r-4*ε*l ≤ x → W x = V x) :
    a W = a V ∧ c W = c V ∧ W (a W) = V (a W) ∧ W (c W) = V (c W) ∧ ∀ p ∈ win ε, W (place (a W) (c W) p) = V (place (a W) (c W) p) := by
  have N := H.near h0 h1 hr l0 W
  have k1 := abs_le.mp N.ha
  have k2 := abs_le.mp N.hc
  refine ⟨H.ab.keen W V h, H.cb.keen W V h, h _ (Or.inl (by linarith)), h _ (Or.inr (Or.inr (by linarith))), fun p hp => ?_⟩
  have k3 := abs_le.mp (N.hx p hp)
  exact h _ (Or.inr (Or.inl ⟨by linarith, by linarith⟩))

theorem Frame.known_keen : Keen s r (4*ε*l) fun W => knownFrac ε W (a W) (c W) := fun W V h => by
  have A := H.agree h0 h1 hr l0 h
  beta_reduce
  rw [← A.1, ← A.2.1]; exact known_congr A.2.2.1 A.2.2.2.1 A.2.2.2.2

theorem Frame.data_keen : Keen s r (4*ε*l) fun W => dataFrac ε W (a W) (c W) := fun W V h => by
  have A := H.agree h0 h1 hr l0 h
  beta_reduce
  rw [← A.1, ← A.2.1]; exact data_congr A.2.2.1 A.2.2.2.1 A.2.2.2.2

variable {p : Path → ℝ} (pm : Measurable p) (pk : Keen s r (4*ε*l) p) (pw : ∀ W, p W ∈ win ε)
include pk pw

theorem Frame.noi_keen : Keen s r (4*ε*l) fun W => noi W (a W) (c W) (p W) := fun W V h => by
  have A := H.agree h0 h1 hr l0 h
  beta_reduce
  rw [← A.1, ← A.2.1, ← pk W V h]; exact noi_congr A.2.2.1 A.2.2.2.1 (A.2.2.2.2 _ (pw W))

omit pw in
theorem Frame.half_keen : Keen s r (4*ε*l) fun W => half (c W-a W) (p W) := fun W V h => by
  have A := H.agree h0 h1 hr l0 h
  beta_reduce
  rw [← A.1, ← A.2.1, ← pk W V h]

include pm in
theorem Frame.kids : Frame ε l s (r/2) a (fun W => place (a W) (c W) (p W)) ∧
    Frame ε l (s+r/2) (r/2) (fun W => place (a W) (c W) (p W)) c := by
  have b0 : 0 < 4*ε*l := by positivity
  have b4 : 4*(4*ε*l) ≤ r := by linarith
  have um : Measurable fun W => place (a W) (c W) (p W) := by have := H.am; have := H.cm; unfold place; fun_prop
  have uk : Keen s r (4*ε*l) fun W => place (a W) (c W) (p W) := fun W V h => by
    have A := H.agree h0 h1 hr l0 h
    beta_reduce
    rw [← A.1, ← A.2.1, ← pk W V h]
  have K W := (H.cl W).kids h0 h1 hr l0 (pw W)
  exact ⟨⟨H.am, um, H.ab.keen.left b4 b0.le, uk.left b4 b0.le, fun W => (K W).1⟩,
    ⟨um, H.cm, uk.right b4 b0.le, H.cb.keen.right b4 b0.le, fun W => (K W).2⟩⟩

/-- The tree in the right part does not see the left part. -/
theorem Frame.trim_right (d : ℕ) : Blind s (r/2) (4*ε*l) fun W => trim ε W d (place (a W) (c W) (p W)) (c W) := fun W V h => by
  have b0 : 0 < 4*ε*l := by positivity
  have h' : ∀ x, x ≤ s+4*ε*l ∨ (s+r/2-4*ε*l ≤ x ∧ x ≤ s+r/2+4*ε*l) ∨ s+r-4*ε*l ≤ x → W x = V x := fun x hx => h x (by
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr hx.1
    · exact Or.inr (by linarith))
  have A := H.agree h0 h1 hr l0 h'
  have k3 := abs_le.mp ((H.near h0 h1 hr l0 W).hx _ (pw W))
  beta_reduce
  rw [← A.1, ← A.2.1, ← pk W V h']
  exact trim_congr h0.le (by linarith) d (win_in (H.lt h0 h1 hr l0 W) (by linarith) (pw W)).2 W.continuous
    fun x hx => h x (Or.inr (by linarith [hx.1]))

omit pk pw H h0 h1 hr l0

theorem slim_mem (h0 : 0 ≤ ε) (h1 : ε < 1/2) {w : ℝ → ℝ} (hw : Continuous w) (d : ℕ) : ∀ {a c : ℝ}, a < c →
    0 ≤ slim ε w d a c ∧ slim ε w d a c ≤ (c-a)^3/12 := by
  induction d with
  | zero => intro a c h; have := sub_pos.mpr h; exact ⟨by rw [slim]; positivity, le_rfl⟩
  | succ d ih =>
    intro a c h
    have L := sub_pos.mpr h
    have hk := (known_spec hw h h0 h1).1
    have hu := win_in h h1 hk
    have i1 := ih hu.1
    have i2 := ih hu.2
    rw [slim]
    set u := place a c (knownFrac ε w a c)
    split_ifs with hz
    · refine ⟨by linarith [sq_nonneg (noi w a c (knownFrac ε w a c)), i1.1, i2.1], ?_⟩
      have := half_sq h (win_sub h1 hk)
      have e : (u-a)^3/12+(c-u)^3/12 = (c-a)^3/12 - half (c-a) (knownFrac ε w a c)^2 := by rw [this]; simp only [u, place]; ring
      linarith [i1.2, i2.2]
    · exact ⟨by positivity, le_rfl⟩

theorem trim_mem (h0 : 0 ≤ ε) (h1 : ε < 1/2) {w : ℝ → ℝ} (hw : Continuous w) (d : ℕ) : ∀ {a c : ℝ}, a < c →
    0 ≤ trim ε w d a c ∧ trim ε w d a c ≤ (c-a)^3/12 := by
  induction d with
  | zero => intro a c h; have := sub_pos.mpr h; exact ⟨by rw [trim]; positivity, le_rfl⟩
  | succ d ih =>
    intro a c h
    have L := sub_pos.mpr h
    have hu := win_in h h1 (data_spec hw h h0 h1).1
    rw [trim]
    exact ⟨le_min (by positivity) (by linarith [sq_nonneg (noi w a c (dataFrac ε w a c)), (ih hu.1).1, (ih hu.2).1]), min_le_left _ _⟩

end OracleCount.RandomCuts.WindowCuts
