module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Certificates.Direct.Order10StressFaces.Part00
public import LinePackings.Certificates.Direct.Order10StressFaces.Part01

/-! # Lookup of 23 10-line stress cases

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10StressFaces
open Census Census.PackedDisk RankThreeGram

def groups : Array (List (FaceCase 10 Order10.bounds tab10)) := #[
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [case3196],
  [], [], [], [], [],
  [], [], [case4199], [], [case4405],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [case7277], [], [case7448], [],
  [], [], [], [], [],
  [case8446], [], [], [], [],
  [], [], [case9305], [case9458], [],
  [], [], [], [], [],
  [], [case10372], [], [case10659], [],
  [case10908], [case11056], [case11263], [case11268, case11269, case11270, case11281, case11317], [],
  [], [], [], [], [case12080, case12087, case12092, case12095],
  [case12204], [], [], [], [],
  [], [], [], [], [],
  []]

def find? := findFaceCase? groups ntab10
def indices := faceIndices groups ntab10

theorem index_of_find? {i : ℕ} {c : FaceCase 10 Order10.bounds tab10}
    (h : find? i = some c) : c.index = i := index_of_findFaceCase? h

theorem mem_indices_iff {i : ℕ} : i ∈ indices ↔ ∃ c, find? i = some c :=
  mem_faceIndices_iff

theorem coverage_count : indices.length = 23 := by decide +kernel

end LinePackings.DirectSubgraphs.Order10StressFaces
