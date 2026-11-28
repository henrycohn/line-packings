module

public import LinePackings.Census.CatalogueRotation
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Faces of the twelve-line terminal map

Indices are zero-based.
-/

@[expose] public section
namespace LinePackings.Certificates.Terminal.Twelve

def index : ℕ := 30852
def row : ℕ := 0xc028500048140102840800850a010100840144a00045000051500010150010015010001540000000140880000200f00000000000000003c00400000000604800000000000600000002806800002c0000000580000000000000300000101700000202e00000000015000000000c00000000007000001000000000000204c0004400102600000000000000000580000816000000000000000000000001400000050120000000000000000001000000000000400e00000000000000c0000000000000000300a0000000008000000000000000000020200601000

/-- From construction vertex labels to the packed canonical row. -/
def vertex : Equiv.Perm (Fin 12) where
  toFun := ![0, 3, 1, 9, 5, 6, 8, 2, 4, 10, 11, 7]
  invFun := ![0, 2, 7, 1, 8, 4, 5, 11, 6, 3, 9, 10]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def flip : Fin 12 → Bool := ![true, true, true, true, true, false, false, false, true, true, true, false]

/-- Encode a lifted construction vertex in the canonical row's signed labels. -/
def rowLabel (v : Fin 24) : ℕ :=
  let i : Fin 12 := ⟨v.val / 2, by omega⟩
  2 * (vertex i).val + ((v.val % 2 + (flip i).toNat) % 2)

/-- The full spherical cover in construction labels; `2*v+b` is a lifted vertex. -/
def rotation : Census.CatalogueRotation 12 where
  key := "12 bcde,aefg,aghi,aijk,aklb,blIJ,bJhc,cgKL,cLFd,dFGk,djHe,eHIf"
  order := 12
  edges := [⟨0, 1, false⟩, ⟨0, 2, false⟩, ⟨0, 7, true⟩, ⟨0, 8, false⟩, ⟨1, 3, false⟩, ⟨1, 6, true⟩, ⟨1, 9, false⟩, ⟨2, 4, false⟩, ⟨2, 5, true⟩, ⟨2, 8, false⟩, ⟨3, 4, true⟩, ⟨3, 5, false⟩, ⟨3, 9, false⟩, ⟨4, 6, false⟩, ⟨4, 10, false⟩, ⟨5, 7, false⟩, ⟨5, 11, false⟩, ⟨6, 7, false⟩, ⟨6, 10, false⟩, ⟨7, 11, false⟩, ⟨8, 9, false⟩, ⟨8, 10, false⟩, ⟨9, 11, false⟩, ⟨10, 11, false⟩]
  faces := [[0,2,13,15],
   [0,4,16],
   [0,15,11,4],
   [0,16,18,2],
   [1,3,19,17],
   [1,5,10,14],
   [1,14,12,3],
   [1,17,5],
   [2,6,9,13],
   [2,18,6],
   [3,7,19],
   [3,12,8,7],
   [4,8,20,16],
   [4,11,7,8],
   [5,9,6,10],
   [5,17,21,9],
   [6,18,22,10],
   [7,11,23,19],
   [8,12,20],
   [9,21,13],
   [10,22,14],
   [11,15,23],
   [12,14,22,20],
   [13,21,23,15],
   [16,20,22,18],
   [17,19,23,21]]

/-- The neighbors of the positive lift of a construction vertex in cyclic order. -/
def star : Fin 12 → Fin 4 → Fin 24 :=
  ![![15, 4, 16, 2],
    ![13, 0, 18, 6],
    ![11, 8, 16, 0],
    ![9, 2, 18, 10],
    ![7, 12, 20, 4],
    ![5, 6, 22, 14],
    ![3, 14, 20, 8],
    ![1, 10, 22, 12],
    ![0, 4, 20, 18],
    ![6, 2, 16, 22],
    ![8, 12, 22, 16],
    ![14, 10, 18, 20]]

def triWord : Fin 4 → Fin 3 → Fin 24 :=
  ![![0, 4, 16],
    ![3, 7, 19],
    ![8, 12, 20],
    ![11, 15, 23]]

/-- Even corners are the first specified pair of opposite vertices. -/
def quadWord : Fin 9 → Fin 4 → Fin 24 :=
  ![![0, 2, 13, 15],
    ![1, 3, 19, 17],
    ![1, 5, 10, 14],
    ![2, 6, 9, 13],
    ![5, 9, 6, 10],
    ![4, 8, 20, 16],
    ![7, 11, 23, 19],
    ![12, 14, 22, 20],
    ![17, 19, 23, 21]]

/-- One lifted face in canonical row labels for each construction face. -/
def triFace : Fin 4 → Fin 3 → ℕ :=
  ![![290, 320, 384],
    ![90, 236, 246],
    ![425, 215, 562],
    ![436, 350, 468]]

def quadFace : Fin 9 → Fin 4 → ℕ :=
  ![![294, 376, 484, 336],
    ![6, 92, 248, 96],
    ![2, 36, 148, 48],
    ![378, 515, 137, 486],
    ![34, 139, 517, 146],
    ![322, 430, 560, 386],
    ![229, 446, 477, 258],
    ![196, 62, 191, 569],
    ![116, 255, 479, 272]]

/-- Integer left inverse up to the factor four. -/
def R : Fin 9 → Fin 12 → ℤ :=
  ![![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
    ![1, -1, 0, 0, 0, 0, -1, 1, -1, 1, -1, 1],
    ![1, 1, -1, 1, -1, 1, -1, -1, 0, 0, 0, 0],
    ![1, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0],
    ![1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1],
    ![0, 0, 1, -1, -1, 1, 0, 0, -1, -1, 1, 1],
    ![0, 0, -1, 1, 1, -1, 0, 0, -1, -1, 1, 1],
    ![-1, 1, 0, 0, 0, 0, 1, -1, -1, 1, -1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1]]

end LinePackings.Certificates.Terminal.Twelve
