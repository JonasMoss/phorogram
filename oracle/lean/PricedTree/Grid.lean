import Mathlib.Tactic

/-! Exact arithmetic for laws on a grid. A law is a list of natural numbers with sum N = 10^15.
Convolution is one multiplication of large integers. -/
namespace OracleCount.PricedTree.Grid

def N : ℕ := 10^15
def B : ℕ := 10^47

/-- Put the entries of a list into one integer, in base B. -/
def pack : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * pack l

/-- Evaluate x once, then go on. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (n+1)) x

/-- The sum of the first k digits of n. -/
def digitSum : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k+1, n, s => force (s + n % B) fun s' => force (n / B) fun n' => digitSum k n' s'

/-- Divide the first k digits by N². Return N minus their sum, and then the new digits. The rest of
the mass goes to the last digit. -/
def round (r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, s, p, w => force (digitSum r n 0 / N^2) fun a => (N - (s + a)) + B * (p + a * w)
  | k+1, n, s, p, w => force (n % B / N^2) fun a => force (n / B) fun n' => force (s + a) fun s' =>
      force (p + a * w) fun p' => force (w * B) fun w' => round r k n' s' p' w'

/-- One step of G' = (Z² - t + G + G)₊ on the grid, where t is T grid units and the cap is C. -/
def step (q T C r g : ℕ) : ℕ := round r (C-1) (g^2 * q / B^(T+1)) 0 0 1

def iter (q T C r : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | j+1, g => force (step q T C r g) fun g' => iter q T C r j g'

/-- The mean of a packed law with k digits. -/
def mean : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | k+1, n, i, s => force (s + i * (n % B)) fun s' => force (n / B) fun n' => mean k n' (i+1) s'

/-- A test for each entry of a list, starting at index i. -/
def every (T : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, q :: l => T i q && every T (i+1) l

/-- exp(-1/8), exp(-1/80) and exp(-1/60), rounded down to twelve digits. -/
def e8 : ℕ := 882496902584
def e80 : ℕ := 987577800493
def e60 : ℕ := 983471453821

/-- The test at the grid point i/4. -/
def lowTest (i q : ℕ) : Bool :=
  Nat.ble (q^2 * ((10^12)^(2*i) * ((512*i)^2 * (31416*i)))) (N^2 * (e8^(2*i) * ((127*i-4)^2 * 20000)))

/-- The test at the grid point i/20. -/
def upTest (i q : ℕ) : Bool :=
  Nat.ble (q^2 * ((10^12)^(2*(2*i+1)) * (400 * (31416*(2*i+1))))) (N^2 * (e80^(2*(2*i+1)) * 200000))

/-- An upper bound for √3 exp(-89/60), in units of 1/N. -/
def rootMass : ℕ := 392967963215000

/-- The sum of (1 - exp(-k/60)) times the mass at 89 - k grid units, rounded up, over k = 1,…,89. -/
def excess : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k+1, n, s => force (s + n % B * (N - N * e60^(k+1) / (10^12)^(k+1))) fun s' =>
      force (n / B) fun n' => excess k n' s'

/-- Follow a lower law g and an upper bound u for the exponential moment, and test at the end that
the moment can no longer grow. The price is 89 grid units. -/
def upperRun (q C r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, g, u => force (excess 89 (g^2 * q) 0 / N^3 + 1) fun c =>
      Nat.ble (4 * rootMass * c) (N^2) && Nat.ble (2 * rootMass * u) (N^2)
  | j+1, g, u => force (step q 89 C r g) fun g' =>
      force (rootMass * u^2 / N^2 + 1 + (excess 89 (g^2 * q) 0 / N^3 + 1)) fun u' => upperRun q C r j g' u'
end OracleCount.PricedTree.Grid
