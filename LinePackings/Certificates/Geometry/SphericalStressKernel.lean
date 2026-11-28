module

public import LinePackings.Certificates.Geometry.SphericalStressMask
public import LinePackings.Certificates.Map.OrientKernel
public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDiskBridge.RowsBase

/-! # Finite signed Schur programs for spherical contact stresses

A table row stores one checked orientation derivation for all its supports.
For each support, eliminate all but three occupied coordinates. The two bit
matrices give the possible signs of the negated off-diagonal entries. A pivot
is positive on an untouched row or is certified by an oriented height. Once
a row is eliminated its signed outer product updates the remaining entries.

The real matrix, stress weights and geometric implications are supplied by
the soundness modules. The numerical case files import this evaluator.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur
open Census.PackedDisk LinePackings.Certificates.Map

/-- Replicate the second row at the set bits of the first. -/
noncomputable def outer (u v : ℕ) : ℕ := spread u * v

/-- Entries of eliminated rows may retain bits, but every subsequent lookup
uses only live vertices. Untouched rows have retained their original positive diagonal. -/
structure SignState where
  positive : ℕ
  negative : ℕ
  live : ℕ
  fresh : ℕ

def clear (word mask : ℕ) : ℕ := word ^^^ (word &&& mask)

noncomputable def SignState.next (S : SignState) (p : ℕ) : SignState :=
  let u := row S.positive p
  let v := row S.negative p
  ⟨S.positive ||| (outer u u ||| outer v v),
    S.negative ||| (outer u v ||| outer v u),
    clear S.live (2^p), clear S.fresh (u ||| v)⟩

structure Instruction (m N : ℕ) where
  vertex : Fin m
  plane : Option (Fin N × Fin N)

abbrev Marks (N : ℕ) := Fin N → Fin N → Fin N → Bool → Bool

def SignState.pos {m : ℕ} (S : SignState) (i j : Fin m) := S.positive.testBit (16*i.val+j.val)
def SignState.neg {m : ℕ} (S : SignState) (i j : Fin m) := S.negative.testBit (16*i.val+j.val)

def consistent {m N : ℕ} (S : SignState) (f : Fin m → Fin N) (known : Marks N)
    (a b : Fin N) (i j : Fin m) : Bool :=
  (i == j || !S.live.testBit j.val || f j == a || f j == b) ||
    ((!S.pos i j || known a b (f j) false) && (!S.neg i j || known a b (f j) true))

def strict {m N : ℕ} (S : SignState) (f : Fin m → Fin N) (known : Marks N)
    (a b : Fin N) (i j : Fin m) : Bool :=
  i != j && S.live.testBit j.val &&
    ((S.pos i j && !S.neg i j && known a b (f j) false) ||
     (S.neg i j && !S.pos i j && known a b (f j) true))

def Instruction.accepts {m N : ℕ} (instr : Instruction m N) (S : SignState) (f : Fin m → Fin N)
    (known : Marks N) : Bool :=
  S.live.testBit instr.vertex.val && match instr.plane with
    | none => S.fresh.testBit instr.vertex.val
    | some (a,b) => known a b (f instr.vertex) false &&
      (List.finRange m).all (consistent S f known a b instr.vertex) &&
      (List.finRange m).any (strict S f known a b instr.vertex)

noncomputable def checkPivots {m N : ℕ} (f : Fin m → Fin N) (known : Marks N) :
    SignState → List (Instruction m N) → Bool
  | _, [] => true
  | S, instr :: rest => instr.accepts S f known && checkPivots f known (S.next instr.vertex.val) rest

structure Orientations where
  faceCount : ℕ
  faces : ℕ
  length : ℕ
  entries : ℕ

def address (a b c s : ℕ) := 2*(256*a+16*b+c)+s

def cyclicBits (a b c s : ℕ) : ℕ :=
  2^(address a b c s) ||| (2^(address b c a s) ||| 2^(address c a b s))

noncomputable def entryBits (E : ℕ) : ℕ :=
  cyclicBits (eA E) (eB E) (eC E) (eS E) |||
    cyclicBits (eB E) (eA E) (eC E) (1 - eS E)

noncomputable def signBits (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => entryBits (ent L k) ||| signBits L k

def Orientations.marks {N : ℕ} (bits : ℕ) (a b c : Fin N) (s : Bool) :=
  bits.testBit (address a.val b.val c.val s.toNat)

noncomputable def Orientations.check (O : Orientations) (t : ℕ) : Bool :=
  let fs := facesOf8 O.faceCount O.faces
  allL fs (fun f => walkB t f (lastN f)) && allLt O.length (fun j => entryOk true t fs O.entries j)

def bitMask {m : ℕ} (f : Fin m → Bool) := Lanes.packWith 1 m (fun i => (f i).toNat)

def signMatrix {m : ℕ} (p : Fin m → Fin m → Option Bool) (b : Bool) :=
  Lanes.pack m fun i => bitMask (fun j => p i j == some b)

def initialState {m : ℕ} (p : Fin m → Fin m → Option Bool) : SignState :=
  ⟨signMatrix p false, signMatrix p true, 2^m-1, 2^m-1⟩

def maskPattern {N : ℕ} (mask : ℕ) (i j : Fin N) : Option Bool :=
  let d := 24*i.val + 2*j.val
  if mask.testBit d then some false else if mask.testBit (d+1) then some true else none

structure Elimination where
  pivots : ℕ
  basis : ℕ

def Elimination.steps (E : Elimination) (m N count : ℕ) [NeZero m] [NeZero N] : List (Instruction m N) :=
  (List.finRange count).map fun k =>
    let slot := E.pivots >>> (13*k.val)
    ⟨Fin.ofNat m (slot % 16), if slot.testBit 12 then
      some (Fin.ofNat N ((slot >>> 4) % 16), Fin.ofNat N ((slot >>> 8) % 16)) else none⟩

abbrev Elimination.program (E : Elimination) (m N : ℕ) [NeZero m] [NeZero N] :=
  E.steps m N (m-3)

def Elimination.seed (E : Elimination) (m : ℕ) [NeZero m] (i : Fin 3) : Fin m :=
  Fin.ofNat m ((E.basis >>> (4*i.val)) % 16)

noncomputable def Elimination.checkCore {m N : ℕ} [NeZero m] [NeZero N] (E : Elimination)
    (f : Fin m → Fin N) (p : Fin m → Fin m → Option Bool) (K : Marks N) : Bool :=
  let x i := f (E.seed m i)
  let steps := E.program m N
  (K (x 0) (x 1) (x 2) false || K (x 0) (x 1) (x 2) true) &&
    decide ((steps.map Instruction.vertex).Nodup) &&
    checkPivots f K (initialState p) steps

noncomputable def Elimination.check (E : Elimination) (N mask bits : ℕ) [NeZero N] : Bool :=
  let m := (supportLabels N mask).length
  if hm : m = 0 then false else
    letI : NeZero m := ⟨hm⟩
    let f := supportLabel N mask
    E.checkCore f (fun i j => maskPattern mask (f i) (f j)) (Orientations.marks bits)

structure Programs where
  orientations : Orientations
  cuts : List (ℕ × Elimination)

noncomputable def Programs.check (P : Programs) (N t : ℕ) [NeZero N] : Bool :=
  let signs := signBits P.orientations.entries P.orientations.length
  P.orientations.check t && P.cuts.all (fun r => r.2.check N r.1 signs)

def Programs.covers (P : Programs) (mask : ℕ) : Bool := P.cuts.any (fun r => r.1 == mask)

end LinePackings.Certificates.Schur
