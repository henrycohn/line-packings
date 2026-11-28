module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Certificates.Direct.Order10Faces.Part00
public import LinePackings.Certificates.Direct.Order10Faces.Part01
public import LinePackings.Certificates.Direct.Order10Faces.Part02
public import LinePackings.Certificates.Direct.Order10Faces.Part03
public import LinePackings.Certificates.Direct.Order10Faces.Part04

/-! # Lookup of the 53 remaining 10-line angle cases

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10Faces
open Census Census.PackedDisk RankThreeGram

def groups : Array (List (FaceCase 10 Order10.bounds tab10)) := #[
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [case1723], [],
  [case2010], [case2117], [case2213, case2218], [], [],
  [case2679], [], [case2898, case2899, case2906], [case3025, case3026], [case3122, case3123, case3126, case3129],
  [], [], [], [case3678, case3680, case3685, case3687, case3689], [],
  [], [], [], [case4281, case4304, case4322, case4325], [],
  [], [], [case4757, case4761, case4775, case4802], [case4976], [],
  [case5205, case5210], [], [], [], [],
  [case5792], [case5988], [], [case6244], [case6288, case6317],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [case8295, case8302, case8303, case8304],
  [], [case8479], [], [], [],
  [], [], [], [case9433], [],
  [], [], [], [], [case10189],
  [], [], [case10505], [], [],
  [], [case11112], [], [], [],
  [case11580], [], [], [], [case12155, case12156],
  [case12186, case12259, case12260], [case12307, case12410], [], [], [],
  [], [], [], [], [],
  []]

def find? := findFaceCase? groups ntab10
def indices := faceIndices groups ntab10

theorem index_of_find? {i : ℕ} {c : FaceCase 10 Order10.bounds tab10}
    (h : find? i = some c) : c.index = i := index_of_findFaceCase? h

theorem mem_indices_iff {i : ℕ} : i ∈ indices ↔ ∃ c, find? i = some c :=
  mem_faceIndices_iff

theorem coverage_count : indices.length = 53 := by decide +kernel

end LinePackings.DirectSubgraphs.Order10Faces
