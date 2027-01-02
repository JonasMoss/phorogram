module

public import LinearZero.RampScan

/-!
# Skipping whole blocks of the integer scan

The trial order, scaled integer square root and three outcomes are those
of the finite precision scan. A trace records *which side* rejected a
trial. Equality of the traces at two grid cells implies equality on the
whole interval, even though the successive widths depend on earlier hits.
-/

@[expose] public section
namespace LinearZero.Batch

inductive Verdict where
  | low | hit | high
  deriving DecidableEq

structure Input where
  n : ℕ
  scale : ℕ
  top : ℤ
  lower : ℕ → ℤ
  upper : ℕ → ℤ

variable (P : Input)

/-- Lower and upper already include the outward rounding and padding. -/
def verdict (r v : ℕ) (y : ℤ) : Verdict :=
  if y < P.lower r then .low
  else if (y - P.upper r) * v > (P.scale : ℤ) then .high else .hit

def width (s r v : ℕ) : ℕ := Nat.sqrt ((4*(r-s)*P.scale)^2 / v)

def trace (s cell offset : ℕ) : List ℕ → List Verdict
  | [] => []
  | r :: rs =>
    let v := cell - 32*P.n*(s+r)
    if v < 16 then [] else
    let d := offset + width P s r v
    let w := verdict P r v (P.top - d)
    w :: trace (if w = .hit then r else s) cell (if w = .hit then d else offset) rs

variable {x y z : ℤ} {a b c : ℕ}

private theorem upper_mono {h : ℤ} (xy : x ≤ y) (ab : a ≤ b)
    (gt : (x-h)*a > (P.scale:ℤ)) : (y-h)*b > (P.scale:ℤ) := by
  have hx : 0 ≤ x-h := (pos_of_mul_pos_left
    (lt_of_le_of_lt (by positivity : (0:ℤ) ≤ P.scale) gt) (by positivity)).le
  exact lt_of_lt_of_le gt (by gcongr; omega)

theorem between (r : ℕ) (xy : x ≤ y) (yz : y ≤ z) (ab : a ≤ b) (bc : b ≤ c)
    (h : verdict P r a x = verdict P r c z) : verdict P r a x = verdict P r b y := by
  unfold verdict at *
  have f := upper_mono P (h := P.upper r) xy ab
  have g := upper_mono P (h := P.upper r) yz bc
  split_ifs at * <;> first | rfl | omega

theorem width_anti (s r : ℕ) (ha : 0 < a) (ab : a ≤ b) :
    width P s r b ≤ width P s r a :=
  Nat.sqrt_le_sqrt (Nat.div_le_div_left ab ha)

theorem stable (rs : List ℕ) (s : ℕ) {i j k : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (ij : j ≤ i) (jk : k ≤ j)
    (eq : trace P s a i rs = trace P s c k rs) :
    trace P s a i rs = trace P s b j rs := by
  induction rs generalizing s i j k with
  | nil => rfl
  | cons r rs ih =>
    simp only [trace] at eq ⊢
    by_cases hc : c - 32*P.n*(s+r) < 16
    · rw [ite_eq_left (show a - 32*P.n*(s+r) < 16 by omega),
          ite_eq_left (show b - 32*P.n*(s+r) < 16 by omega)]
    rw [ite_eq_right hc] at eq
    by_cases ha : a - 32*P.n*(s+r) < 16
    · rw [ite_eq_left ha] at eq
      contradiction
    have hb : ¬ b - 32*P.n*(s+r) < 16 := by omega
    rw [ite_eq_right ha] at eq ⊢
    rw [ite_eq_right hb]
    have da := Nat.add_le_add ij (width_anti P s r (by omega :
      0 < a - 32*P.n*(s+r)) (Nat.sub_le_sub_right ab _))
    have db := Nat.add_le_add jk (width_anti P s r (by omega :
      0 < b - 32*P.n*(s+r)) (Nat.sub_le_sub_right bc _))
    obtain ⟨e,h⟩ := List.cons.inj eq
    have em := between P r (sub_le_sub_left (Int.ofNat_le.mpr da) P.top)
      (sub_le_sub_left (Int.ofNat_le.mpr db) P.top) (Nat.sub_le_sub_right ab _)
      (Nat.sub_le_sub_right bc _) e
    rw [← e] at h
    rw [← em]
    congr 1
    apply ih _ _ _ h <;> split <;> assumption

/-- The same hit positions give the same ordered run candidates. -/
theorem block (rs : List ℕ) (ab : a ≤ b) (bc : b ≤ c)
    (eq : trace P 0 a 0 rs = trace P 0 c 0 rs) :
    trace P 0 a 0 rs = trace P 0 b 0 rs :=
  stable P rs 0 ab bc le_rfl le_rfl eq

end LinearZero.Batch
