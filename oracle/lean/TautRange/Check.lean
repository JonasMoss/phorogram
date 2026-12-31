/-! # An exact test for sums of exponentials

For whole numbers c_1, ..., c_J let F(t) = Σ c_j exp(j t²/2 - j² t/8). `run` tests F ≥ s on an interval
and `endOk` tests a second inequality at the end time. Everything is done with integers, so that the kernel can
run it. The interval is cut into cells of length 1/w. On each cell the exponentials are replaced by
polynomials with a bound for the error, and `pos` tests a polynomial on [0,1]. The proof that the
test is right is in `TautRange.Sound`. -/

namespace OracleCount.TautRange

/-- The polynomial (x+y) l(x,y) + p y^m + a x^m for a form l with m coefficients. -/
def mulStep : Int → List Int → Int → List Int
  | p, [], a => [a + p]
  | p, b :: l, a => (b + p) :: mulStep b l a

/-- The coefficients of a polynomial on [0,1] in the products x^i (1-x)^(m-i). -/
def bern : List Int → List Int → List Int
  | acc, [] => acc
  | acc, a :: l => bern (mulStep 0 acc a) l

/-- The polynomial at x/2, times a power of 2. -/
def half : List Int → List Int
  | [] => []
  | a :: l => a * (2^l.length : Nat) :: half l

/-- The polynomial at 1 + x. -/
def shift : List Int → List Int
  | [] => []
  | a :: l => mulStep a (shift l) 0

def isNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def allNonneg : List Int → Bool
  | [] => true
  | a :: l => isNonneg a && allNonneg l

/-- A test for a polynomial to be nonnegative on [0,1], with bisection. -/
def pos : Nat → List Int → Bool
  | 0, _ => false
  | n+1, l => allNonneg (bern [] l) || (pos n (half l) && pos n (shift (half l)))

/-- The coefficients from k on of exp((Bx + Gx²/2)/M), rounded down. -/
def gen (B G M : Int) : Nat → Int → Int → Int → List Int
  | 0, _, _, _ => []
  | n+1, k, a, b => (B*a + G*b) / (M*k) :: gen B G M n (k+1) ((B*a + G*b) / (M*k)) a

/-- The absolute value. -/
def ab (a : Int) : Int := a.natAbs

/-- A bound for the error in the differential equation of the exponential. -/
def resid (B G M : Int) : Int → Int → Int → List Int → Int
  | _, a, b, [] => ab (B*a + G*b) + ab (G*a)
  | k, a, b, c :: l => ab (M*k*c - B*a - G*b) + resid B G M (k+1) c a l

def total : List Int → Int
  | [] => 0
  | a :: l => a + total l

/-- The data of one exponential on one cell: its value E at the start, the polynomial, the error on
the cell, and the error at the end of the cell. -/
structure Rec where
  E : Int
  Q : List Int
  er : Int
  en : Int

/-- The data for the number j on the cell from i/w to (i+1)/w. -/
def mkRec (w D : Int) (K : Nat) (i j E e : Int) : Rec :=
  let M := 8*w*w
  let B := 8*j*i - w*j*j
  let G := 8*j
  let l := gen B G M K 1 D 0
  let rho := resid B G M 1 D 0 l * (3^((ab B + G)/M + 1).toNat : Nat) / M + 1
  let q := D + total l + rho
  ⟨E, D :: l, ab e * (D + ab q) + ab E * rho, ab e * ab q + ab E * rho⟩

def recs (w D : Int) (K : Nat) (i : Int) : Int → List (Int × Int) → List Rec
  | _, [] => []
  | j, (E, e) :: l => mkRec w D K i j E e :: recs w D K i (j+1) l

def next (D : Int) : List Rec → List (Int × Int)
  | [] => []
  | r :: l => (r.E * total r.Q / D, r.en / D + 2) :: next D l

def addMul (s : Int) : List Int → List Int → List Int
  | [], m => m
  | a :: l, [] => s*a :: addMul s l []
  | a :: l, b :: m => (s*a + b) :: addMul s l m

/-- The polynomial for Σ c_j exp(...) on a cell. -/
def comb : List Int → List Rec → List Int
  | c :: cs, r :: rs => addMul (c*r.E) r.Q (comb cs rs)
  | _, _ => []

def err : List Int → List Rec → Int
  | c :: cs, r :: rs => ab c * r.er + err cs rs
  | _, _ => 0

def cellOk (D s : Int) (c : List Int) (rs : List Rec) : Bool :=
  pos 12 (addMul 1 [-(s*D*D + err c rs)] (comb c rs))

/-- The value of Σ c_j E_j q^(j-1) as a polynomial in q. -/
def lead : List Int → List (Int × Int) → List Int
  | c :: cs, (E, _) :: st => c*E :: lead cs st
  | _, _ => []

def leadErr : List Int → List (Int × Int) → Int
  | c :: cs, (_, e) :: st => ab c * ab e + leadErr cs st
  | _, _ => 0

/-- The test at the end time. -/
def endOk (D r : Int) (m : Nat) (c : List Int) (st : List (Int × Int)) : Bool :=
  pos 12 (addMul (-r*D) (List.replicate m 0 ++ [1]) (addMul 1 [-leadErr c st] (lead c st)))

/-- The test for F ≥ s on [i/w, (i+n)/w]. It returns the numbers at the end. -/
def run (w D : Int) (K : Nat) (s : Int) (fs : List (List Int)) :
    Nat → Int → List (Int × Int) → Option (List (Int × Int))
  | 0, _, st => some st
  | n+1, i, st => bif fs.all fun c => cellOk D s c (recs w D K i 1 st) then
      run w D K s fs n (i+1) (next D (recs w D K i 1 st)) else none

/-! ### The integral -/

/-- s times the product of two polynomials. -/
def mulL (s : Int) : List Int → List Int → List Int
  | [], _ => []
  | a :: l, m => addMul (s*a) m (0 :: mulL s l m)

/-- The polynomial (2 s d p - p²)/q for p = q c(q). -/
def den (s d : Int) (c : List Int) : List Int := addMul (2*s*d) c (0 :: mulL (-1) c c)

/-- q^(-k-1) times the antiderivative of q^k l(q). -/
def prim : Nat → List Int → Rat → Rat
  | _, [], _ => 0
  | k, a :: l, q => (a : Rat) / ((k + 1 : Nat) : Rat) + q * prim (k+1) l q

/-- Twice the integral of `den` from 0 to q. -/
def area (s d : Int) (c : List Int) (q : Rat) : Rat := 2 * (q * prim 0 (den s d c) q)

/-- The polynomial at u x/v, times a power of v. -/
def scl (u v : Int) : List Int → List Int
  | [] => []
  | a :: l => a * (v : Int)^(l.length+1) :: (scl u v l).map (u * ·)

/-- The test for q c(q) ≤ d on [0,u/v]. -/
def capOk (u v d : Int) (c : List Int) : Bool := pos 12 (scl u v (addMul (-1) (0 :: c) [d]))

end OracleCount.TautRange
