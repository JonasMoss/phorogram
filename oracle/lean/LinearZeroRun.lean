import LinearZero

/-! Small executable regression checks. The rational sample has optimal
counts one and two. Both routes must survive the finite generator. -/

open LinearZero

private def tie : Fin 2 → ℚ := ![1/5, 7/12]

private def witnesses : Bool :=
  let E := Scan.Q.edges tie
  decide (((0,0),(1,2),[]) ∈ E ∧ ((0,0),(7/12,1),[]) ∈ E ∧ ((7/12,1),(1,2),[]) ∈ E)

#guard witnesses

/-! Equal masses with squared heights 81/16 and 49/16 give widths
2/9 and 2/7. Only their total is passed to the bisection. -/

private def run : Approx.Data 2 where
  p := fun _ => 1/2
  c := ![2,0]
  mass := by intro i; norm_num
  offset := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

private def accurate (b : ℕ) : Bool :=
  let w := run.widths b (32/63)
  let δ := 4 / Approx.Data.scale 2 b
  decide (|w 0 - 2/9| ≤ δ ∧ |w 1 - 2/7| ≤ δ ∧ |w 0 + w 1 - 32/63| ≤ δ)

#guard accurate 0 && accurate 24 && accurate 80

/-! The integer search must reproduce the rational widths exactly. -/

private def sameTicks (b : ℕ) : Bool :=
  let I := Approx.Bits.encode run (32/63)
  let f := (I.search b).out
  let w := run.widths b (32/63)
  decide (∀ i, (I.ticks b f i : ℚ) = w i * Approx.Bits.scale 2 b)

#guard sameTicks 0 && sameTicks 24 && sameTicks 80

open Scan.Q.Bits in
private def sameTrace (g : ℕ) : Bool :=
  let c : Cell := ((1,2),g)
  decide (sortedCell (ordered ![7/12,1/5]) c = logged tie 2 (cellState 2 c))

#guard sameTrace 0 && sameTrace 560 && sameTrace 3456

/-! The two tied losses on a common grid, and a path requiring two
successive arcs. The invalid shortcut has a misplaced first endpoint. -/

#guard (LossBits.eval 2 60 [(0,0),(12,0),(60,2)]).rat == (-23/20 : ℚ)
#guard (LossBits.eval 2 60 [(0,0),(5,0),(35,1),(60,2)]).rat == (-23/20 : ℚ)

private def routes (both : Bool) : GridPath.Builder 2 := fun b Y =>
  let d := GridPath.scale b Y / 60
  let single : GridPath.Arc := ⟨(0,0),[(12*d,0)],(60*d,2)⟩
  let split : GridPath.Arc := ⟨(0,0),[(5*d,0)],(35*d,1)⟩
  let last : GridPath.Arc := ⟨(35*d,1),[],(60*d,2)⟩
  let invalid : GridPath.Arc := ⟨(0,0),[(15*d,0)],(60*d,2)⟩
  let whole : GridPath.Arc := ⟨(0,0),[],(60*d,2)⟩
  [invalid,whole,split,last] ++ if both then [single] else []

#guard (GridPath.arcs (routes true) 8 tie).length == 4
#guard GridPath.solver (routes false) 8 tie == ((-23/20 : ℚ),[1,1])
#guard GridPath.solver (routes true) 8 tie == ((-23/20 : ℚ),[1,1])
#guard GridPath.solver (fun _ _ => []) 8 tie == (0,[])

/-! Round zero on one observation near 1/8. Use only the loss of the
placement with left cut at the observation for these local probes. -/

private def pinned : Adaptive.Solver 1 :=
  fun _ Y => (1/(1-Y 0)-2*(1+Y 0),[1])

#guard Adaptive.bits 1 0 == 58 && Adaptive.bits 2 0 == 84 && Adaptive.bits 100 1 == 232
#guard LossBits.checkInt pinned 0 (fun _ => 2^55) == some [1]
#guard LossBits.checkInt pinned 0 (fun _ => 0) == none
#guard !LossBits.compareProbe 4 1 ⟨0,1⟩ ⟨0,1⟩ ⟨0,1⟩

/-! Run the generator, checked path solver and an adaptive round. -/

private def generated := GridPath.solver (GridPath.generate (n := 2) (by decide))

#guard (generated 12 tie).1 == (-23/20 : ℚ)
#guard (generated 36 ![7/12,1/5]).1 == (-23/20 : ℚ)
#guard (generated 12 ![1/4,3/4]).2 == [1,1]
#guard GridPath.round (n := 1) (by decide) 0 (fun _ => 2^55) == some [1]
#guard GridPath.round (n := 1) (by decide) 0 (fun _ => 0) == none

/-! A free estimate flooring to zero keeps a one-tick leading interval.
The zero anchor still omits that interval. -/

private def leading (left : Option ℚ) :=
  (GridPath.place 0 ![1/8] ((0,0),(1,1),[]) left (fun _ => 1)).mid

#guard leading none == [(1,0)]
#guard leading (some 0) == []
#guard GridPath.round (n := 2) (by decide) 0 ![2^84 / 5, 7 * 2^84 / 12] == none

/-! Metering preserves the result and charges both types of failure. -/
#guard (GridPath.Meter.lossCall (n := 2) (by decide) 12 tie).out == generated 12 tie
private def meteredOne := GridPath.Meter.attempt (n := 1) (by decide) 0 (fun _ => 2^55)
#guard meteredOne.out == some [1]
#guard 1 < meteredOne.units ∧ meteredOne.units ≤ GridPath.Meter.roundLimit 1
#guard (GridPath.Meter.metered (n := 1) (by decide) 0 (fun _ => 2^55)).units ==
  meteredOne.units * GridPath.Meter.unitCost 1 0
#guard (GridPath.Meter.attempt (n := 1) (by decide) 0 (fun _ => 0)).units == 1
private def meteredTie :=
  GridPath.Meter.attempt (n := 2) (by decide) 0 ![2^84 / 5, 7 * 2^84 / 12]
#guard meteredTie.out == none
#guard 1 < meteredTie.units ∧ meteredTie.units ≤ GridPath.Meter.roundLimit 2

/-! Serial arithmetic on actual bit lists. -/
section
open GridPath.Meter.Serial

private def serialTest (o : Op) (a b : ℕ) :=
  val (o.exec 8 (pack 8 a) (pack 8 b)).out

#guard serialTest .copy 255 0 == 255
#guard serialTest .add 255 255 == 510
#guard serialTest .sub 128 1 == 127
#guard serialTest .sub 7 9 == 0
#guard serialTest .lt 127 128 == 1
#guard serialTest .lt 128 128 == 0
#guard serialTest .mul 255 255 == 65025
#guard serialTest .div 255 17 == 15
#guard serialTest .mod 254 17 == 16
#guard serialTest .gcd 144 89 == 1
#guard serialTest .gcd 0 108 == 108
#guard serialTest .gcd 108 0 == 108
#guard serialTest .sqrtDiv 200 2 == 10
#guard serialTest .sqrtDiv 199 2 == 9
#guard serialTest .sqrtDiv 0 1 == 0
#guard val (scanRoot 8 (-8/9)).out == 0
#guard val (scanRoot 8 (243/4)).out == 7
#guard val (GridPath.Meter.Serial.tick 8 (pack 8 6) (pack 8 1) (pack 8 1)
  (pack 8 2) (pack 8 1) (pack 8 3) (pack 8 1)).out == 3
end

/-! Arithmetic programs. Run the bit backend on small computations and
use its proved native equivalent to traverse a complete successful search. -/
section
open GridPath.Meter.Serial.Code

#guard ((norm (-42) 30).run serial).1 == (-7/5 : ℚ)
#guard ((div (2/3) (-4/5)).run serial).1 == (-5/6 : ℚ)
#guard ((div (2/3) 0).run serial).1 == 0
#guard ((widthP 1 2 1).run serial).1 == 0
#guard ((program (n := 1) (by decide) 0 (fun _ => 0)).run serial).1 == none

private def nearZero (j : ℕ) : Fin 1 → ℕ := fun _ => 2^29 * 2^j
#guard out (program (by decide) 0 (nearZero 0)) == none
#guard let (r,t) := (retry (by decide) nearZero 3).run fast
       r == some [1] && t.count == 2080426 && t.width == 435

end
