module

public import LinearZero.RampCodeRound

/-! # Arithmetic traces through the first successful round -/

open MeasureTheory
@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
open Adaptive FreeCuts GapIntegral
variable {n j : ℕ} {α β : Type}

def Tape.count : Tape → ℕ
  | .empty => 0
  | .one _ => 1
  | .cat a b => a.count+b.count

@[simp] theorem Tape.length (t : Tape) : t.list.length = t.count := by
  induction t <;> simp -implicitDefEqProofs [list,count, *]

/-- Bit-list arithmetic cost at the native width of each individual call. -/
def Call.work (c : Call) :=
  (c.op.exec c.width c.request.a c.request.b).units

def Tape.work : Tape → ℕ
  | .empty => 0
  | .one c => c.work
  | .cat a b => a.work + b.work

theorem Tape.work_le (t : Tape) {w : ℕ} (h : t.width ≤ w) :
    t.work ≤ t.count*(110*w^3) := by
  induction t with
  | empty => simp -implicitDefEqProofs [work,count]
  | one c =>
    obtain ⟨a,b,hd⟩ := c.fits (le_refl _)
    rw [work,count,one_mul]
    exact (c.op.spec (Nat.succ_pos _) a b hd).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))
  | cat l r hl hr =>
    rw [work,count,add_mul]
    exact Nat.add_le_add (hl (le_trans (le_max_left ..) h)) (hr (le_trans (le_max_right ..) h))

def instructions (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :=
  stream (program hn j w)

theorem instructions_spec (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) :
    let t := tape (program hn j w)
    let l := instructions hn j w
    l.length = t.count ∧
    (replay t.width l).out.map val = t.list.map Call.answer ∧
    (replay t.width l).units ≤ t.count*(110*t.width^3) ∧
    t.work ≤ t.count*(110*t.width^3) := by
  intro t l
  have hl : l.length = t.count := by simp -implicitDefEqProofs [l,instructions,stream,t]
  obtain ⟨he,hu⟩ := export_spec (program hn j w) (le_refl _)
  rw [← show l = stream (program hn j w) from rfl,hl] at hu
  exact ⟨hl,he,hu,t.work_le le_rfl⟩

/-- A finite observation of the adaptive computation. No later calls
are made after success, regardless of the supplied fuel. -/
def retry (hn : 0 < n) (w : ℕ → Fin n → ℕ) : ℕ → P (Option (List ℕ))
  | 0 => pure none
  | k+1 => do
    match ← retry hn w k with
    | none => program hn k (w k)
    | some c => return some c

theorem tape_bind (p : P α) (f : α → P β) :
    tape (p >>= f) = .cat (tape p) (tape (f (out p))) := rfl

theorem retry_prior (hn : 0 < n) (w : ℕ → Fin n → ℕ)
    (h : ∀ k < j, GridPath.round hn k (w k) = none) :
    out (retry hn w j) = none ∧
    stream (retry hn w j) = (List.range j).flatMap fun k => instructions hn k (w k) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨ho,ht⟩ := ih fun k hk => h k (by omega)
    constructor
    · simp -implicitDefEqProofs only [retry,out_bind,ho,program_out,h j (Nat.lt_succ_self _)]
    · unfold stream at ht ⊢
      rw [retry,tape_bind,ho,List.range_succ,List.flatMap_append,← ht]
      simp -implicitDefEqProofs [instructions,stream,Tape.list]

theorem retry_stop (hn : 0 < n) (w : ℕ → Fin n → ℕ) {c : List ℕ}
    (h : ∀ k < j, GridPath.round hn k (w k) = none)
    (hs : GridPath.round hn j (w j) = some c) (extra : ℕ) :
    let r := (retry hn w (j+1+extra)).run serial
    r.1 = some c ∧ r.2.list.map Call.request =
      (List.range (j+1)).flatMap fun k => instructions hn k (w k) := by
  simp -implicitDefEqProofs only [execute]
  induction extra with
  | zero =>
    obtain ⟨ho,ht⟩ := retry_prior hn w h
    constructor
    · simp -implicitDefEqProofs only [retry,out_bind,ho,program_out,hs]
    · unfold stream at ht
      rw [Nat.add_zero,retry,tape_bind,ho,List.range_succ,List.flatMap_append,← ht]
      simp -implicitDefEqProofs [instructions,stream,Tape.list]
  | succ e ih =>
    rw [← Nat.add_assoc,retry,out_bind,tape_bind,ih.1]
    refine ⟨rfl,?_⟩
    change (Tape.cat _ .empty).list.map Call.request = _
    simpa [Tape.list] using ih.2

noncomputable section

def prefixes (X : Fin n → ℝ) (j : ℕ) := digits X (bits n j)

theorem exact_sequence (hn : 0 < n) {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    ∀ᵐ X ∂sampleLaw p n, ∃ j c,
      (∀ extra, let r := (retry hn (prefixes X) (j+1+extra)).run serial
        r.1 = some c ∧ r.2.list.map Call.request =
          (List.range (j+1)).flatMap fun k => instructions hn k (prefixes X k)) ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length := by
  filter_upwards [(GridPath.expected hn hp hM hden hJ).2.2.2] with X hx
  obtain ⟨j,c,hr,hs,hc⟩ := hx
  refine ⟨j,c,retry_stop hn (prefixes X) ?_ hs,hc⟩
  intro k hk
  rw [GridPath.round,LossBits.checkInt_eq hn]
  exact hr k hk

end
end LinearZero.GridPath.Meter.Serial.Code
