module

public import LinearZero.RampSerialExpected

/-! # Refining reconstruction ticks, including the numerator and denominator -/

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial
open Adaptive
open Approx.Bits (Input Frame encode)
open Scan.Q.Bits (common)

variable {n b w t : ℕ} {Y : Fin n → ℚ}

/-- All seven inputs arrive on bit lists. The intermediate products feed
the next operation directly, without decoding or repacking. -/
def tick (w : ℕ) (scale mass offset count lo hi d : Word) : Run Word :=
  let twice := false :: d
  let p := times w w scale mass
  let q := times w w p.out p.out
  let num := times w w q.out twice
  let c := times w w offset count
  let f := times w w c.out twice
  let g := ripple false w lo hi false
  let den := ripple false w g.out.1 f.out false
  let r := ratioRoot w num.out den.out.1
  ⟨r.out,1+p.units+q.units+num.units+c.units+f.units+g.units+den.units+r.units⟩

def atFrame (I : Input n) (b w : ℕ) (s : Frame) (i : Fin n) :=
  tick w (pack w (Approx.Bits.scale n b)) (pack w (I.P i)) (pack w (I.C i))
    (pack w n) (pack w s.lo) (pack w s.hi) (pack w s.d)

theorem tick_spec {I : Input n} {s : Frame} (hw : t ≤ w)
    (h : I.Bounded b t s) (hd : 0 < s.d) (hs : 0 < s.lo) (i : Fin n) :
    val (atFrame I b w s i).out = I.ticks b s i ∧
    (atFrame I b w s i).units ≤ 255*w^3 := by
  have fit {a : ℕ} (ha : a.size ≤ t) : a < 2^w := Nat.size_le.mp (ha.trans hw)
  have ht : 0 < s.twice := Nat.mul_pos (by decide) hd
  have wn : n < 2^w := by
    apply lt_of_le_of_lt _ (fit h.common)
    exact (Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_right _ ht)
  have ws : s.lo < 2^w := by have := fit h.lo; omega
  have wh : s.hi < 2^w := by have := fit h.hi; omega
  have wd : s.d < 2^w := by have := fit h.twice; unfold Frame.twice at this; omega
  have et : val (false :: pack w s.d) = s.twice := by simp [val,val_pack wd,Frame.twice]
  have aux {a : ℕ} (ha : a < 2^w) := (val_pack ha).trans_lt ha
  obtain ⟨ep,up⟩ := times_spec (aux (fit h.scaleBits)) (aux (fit (h.mass i)))
  rw [val_pack (fit h.scaleBits),val_pack (fit (h.mass i))] at ep
  have wp := ep.trans_lt (fit (h.shifted i))
  obtain ⟨eq,uq⟩ := times_spec wp wp
  rw [ep,← pow_two] at eq
  have wq := eq.trans_lt ((Nat.le_mul_of_pos_right _ ht).trans_lt (fit (h.num i)))
  obtain ⟨en,un⟩ := times_spec wq (et.trans_lt (fit h.twice))
  rw [eq,et] at en
  obtain ⟨ec,uc⟩ := times_spec (aux (fit (h.offset i))) (aux wn)
  rw [val_pack (fit (h.offset i)),val_pack wn] at ec
  have wf : I.C i*n*s.twice < 2^w := (Nat.le_add_left _ s.center).trans_lt (fit (h.den i))
  obtain ⟨ef,uf⟩ := times_spec (ec.trans_lt ((Nat.le_mul_of_pos_right _ ht).trans_lt wf))
    (et.trans_lt (fit h.twice))
  rw [ec,et] at ef
  have eg := plus (k := w) (x := pack w s.lo) (y := pack w s.hi)
    (by rw [val_pack ws,val_pack wh]; exact fit h.center)
  rw [val_pack ws,val_pack wh] at eg
  have ed := plus ((congrArg₂ Nat.add eg ef).trans_lt (fit (h.den i)))
  rw [eg,ef] at ed
  have hp : 0 < I.den s i := Nat.add_pos_left (Nat.add_pos_left hs _) _
  obtain ⟨er,ur⟩ := ratio_spec (en.trans_lt (fit (h.num i))) (ed.trans_lt (fit (h.den i)))
    (hp.trans_eq ed.symm)
  rw [en,ed] at er
  refine ⟨er,?_⟩
  simp only [atFrame,tick,(ripple_bound ..).1]
  have h1 : 1 ≤ w := by
    by_contra! e
    simp [show w = 0 by omega] at ws
    omega
  have m : w*(12*(w+w)+4) ≤ 28*w^3 := by
    nlinarith [Nat.mul_le_mul_left w h1,Nat.mul_le_mul_left (w^2) h1]
  have q : w ≤ w^3 := le_self_pow₀ h1 (by decide)
  omega

theorem anchored_tick (hn : 0 < n) (r : Job n t) {s : Frame} (hs : s ∈ r.trace b)
    (i : Fin n) :
    let I := encode r.data r.len
    let a := atFrame I b (word n b t) s i
    val a.out = I.ticks b s i ∧ a.units ≤ 255*(word n b t)^3 := by
  obtain ⟨_,hw,h⟩ := r.bounded hn b hs
  have hg := (((encode r.data r.len).search_bound hn b).2 s hs).1
  exact tick_spec hw h hg.positive (hg.positive.trans_le hg.lower) i

theorem anchored_width (hn : 0 < n) (r : Job n t) (b : ℕ) (i : Fin n) :
    let I := encode r.data r.len
    let a := atFrame I b (word n b t) (I.search b).out i
    r.data.widths b r.len i = (val a.out : ℚ) / Approx.Bits.scale n b := by
  intro I a
  have he := anchored_tick hn r (b := b) (s := (I.search b).out) List.mem_cons_self i
  unfold a
  rw [he.1]
  exact Input.widths_eq hn (Approx.Bits.encode_eq hn r.masses r.offsets r.pos) b i

def freeTick (hn : 0 < n) (e : ↥(Scan.Q.edges Y)) (b : ℕ) (i : Fin n) :=
  let r := runJobs hn Y e
  let I := encode r.data r.len
  atFrame I b (word n b (common Y).size) (freeFrame hn I) i

theorem free_tick (hn : 0 < n) (e : ↥(Scan.Q.edges Y)) (b : ℕ) (i : Fin n) :
    let r := runJobs hn Y e
    let a := freeTick hn e b i
    r.data.width b (2*r.data.p ⟨0,hn⟩) i = (val a.out : ℚ) / Approx.Bits.scale n b ∧
    a.units ≤ 255*(word n b (common Y).size)^3 := by
  intro r a
  let I := encode r.data r.len
  have he := Approx.Bits.encode_eq hn r.masses r.offsets r.pos
  have hp : 0 < I.P ⟨0,hn⟩ := by
    have h : 0 < r.data.p ⟨0,hn⟩ := first_mass hn e
    rw [he.mass] at h
    by_contra! h0
    unfold I at h0
    simp [Nat.eq_zero_of_le_zero h0] at h
  obtain ⟨heq,_,hw,h⟩ := free_bits hn e b
  have hl : 0 < (freeFrame hn I).lo := by
    change 0 < 2 * I.P ⟨0,hn⟩ * n
    positivity
  obtain ⟨hv,hu⟩ := tick_spec hw h Nat.zero_lt_one hl i
  exact ⟨(heq i).trans (by rw [← hv]; rfl),hu⟩

end LinearZero.GridPath.Meter.Serial
