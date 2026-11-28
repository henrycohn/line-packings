module

public import LinePackings.Census.CatalogueRotation
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Faces of the eleven-line terminal map

Indices are zero-based.
-/

@[expose] public section
namespace LinePackings.Certificates.Terminal.Eleven

def index : ℕ := 37044
def row : ℕ := 0xb00000000a040002840000850200a102800140a80040080441501010150010015010000540000000000000000000000000000000000000000301e00000003400000000000000000000c06800002c0000000000000000000000300000100b0000000120000000000020160000150000000080a800000000000000000204c00000001026088000000000000003c000000000000100000000003c000180000008050120000000000000000001000000000000400e00000000000000c0000000000000000300a0000000008000000000000000000000080601000

/-- Full signed spherical cover in the packed row labels. -/
def rotation : Census.CatalogueRotation 11 where
  key := "11 bcd,aefg,aghi,aijke,bdH,bHIJ,bJKc,cKEF,cFd,dFG,dGH"
  order := 11
  edges := [⟨0, 1, false⟩, ⟨0, 2, false⟩, ⟨0, 3, false⟩, ⟨1, 4, false⟩, ⟨1, 5, false⟩, ⟨1, 6, false⟩, ⟨2, 6, false⟩, ⟨2, 7, false⟩, ⟨2, 8, false⟩, ⟨3, 4, false⟩, ⟨3, 8, false⟩, ⟨3, 9, false⟩, ⟨3, 10, false⟩, ⟨4, 7, true⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨7, 10, true⟩]
  faces := [[0,2,12,4],
   [0,4,16,6],
   [0,6,8,2],
   [1,3,9,7],
   [1,5,13,3],
   [1,7,17,5],
   [2,8,15,10],
   [2,10,19,12],
   [3,11,14,9],
   [3,13,18,11],
   [4,12,21,14],
   [4,14,11,16],
   [5,15,20,13],
   [5,17,10,15],
   [6,16,11,18],
   [6,18,13,20],
   [6,20,15,8],
   [7,9,14,21],
   [7,19,10,17],
   [7,21,12,19]]

/-- Neighbors of each positive lift, in its cyclic order. -/
def star : Fin 11 → List (Fin 22) :=
  ![[2, 4, 6], [0, 8, 10, 12], [0, 12, 14, 16], [0, 16, 18, 20, 8], [2, 6, 15], [2, 15, 17, 19], [2, 19, 21, 4], [4, 21, 9, 11], [4, 11, 6], [6, 11, 13], [6, 13, 15]]

/-- From pole/inner/outer order to the row labels. -/
def vertex : Equiv.Perm (Fin 11) where
  toFun := ![3, 0, 4, 10, 9, 8, 1, 7, 6, 5, 2]
  invFun := ![1, 6, 10, 0, 2, 9, 8, 7, 5, 4, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def pole : Fin 11 := 3
def innerVertex : Fin 5 → Fin 11 := ![0, 4, 10, 9, 8]
def outerVertex : Fin 5 → Fin 11 := ![1, 7, 6, 5, 2]
def flip : Fin 11 → Bool := ![false, false, false, false, false, true, true, true, false, false, false]

/-- Lift a canonical row label after the switch making the radial edges positive. -/
def lift (v : Fin 11) (negative : Bool) : Fin 22 :=
  ⟨2 * v.val + ((flip v).xor negative).toNat, by
    have h := v.isLt
    cases (flip v).xor negative <;> simp <;> omega⟩

/-- Pole, inner `i`, outer `i`, inner `i+1`, in boundary order. -/
def poleFace : Fin 5 → Fin 4 → ℕ :=
  ![![360, 290, 320, 390],
    ![368, 399, 189, 534],
    ![380, 541, 163, 510],
    ![378, 515, 137, 486],
    ![376, 484, 336, 294]]

/-- Inner `i`, outer `i`, outer `i+2`, outer `i-1`, in boundary order. -/
def ringFace : Fin 5 → Fin 4 → ℕ :=
  ![![2, 36, 148, 48],
    ![111, 467, 122, 32],
    ![253, 436, 350, 477],
    ![227, 410, 324, 451],
    ![196, 62, 179, 425]]

end LinePackings.Certificates.Terminal.Eleven
