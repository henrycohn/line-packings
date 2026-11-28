module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds

/-! # Gram checks for row 30498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_5_gram46_run : box30498_5_gram2_right.bind (run row30498Orientation.signs 0 0x0) = box30498_5_gram2_right :=
  run_from_zero row30498Orientation.signs 0 box30498_5_gram2_right

private def box30498_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram2_right 0 0 2 10 (-65738790323292) false).map Grid.toRows)
private def box30498_5_gram46_left : Option (Grid 12) := box30498_5_gram46_leftRows.map Grid.ofRows
private theorem box30498_5_gram46_left_eq : splitChild? row30498Orientation.signs box30498_5_gram2_right 0 0 2 10 (-65738790323292) false = box30498_5_gram46_left := by decide +kernel

private def box30498_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram2_right 0 0 2 10 (-65738790323292) true).map Grid.toRows)
private def box30498_5_gram46_right : Option (Grid 12) := box30498_5_gram46_rightRows.map Grid.ofRows
private theorem box30498_5_gram46_right_eq : splitChild? row30498Orientation.signs box30498_5_gram2_right 0 0 2 10 (-65738790323292) true = box30498_5_gram46_right := by decide +kernel

private def box30498_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram46_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_5_gram47_run0 : Option (Grid 12) := box30498_5_gram47_run0Rows.map Grid.ofRows
private theorem box30498_5_gram47_run0_eq : (box30498_5_gram46_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_5_gram47_run0 := by decide +kernel

private theorem box30498_5_gram47_run : box30498_5_gram46_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_5_gram47_run0 :=
  box30498_5_gram47_run0_eq

private def box30498_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram47_run0 0 0 5 10 (137615943333845) false).map Grid.toRows)
private def box30498_5_gram47_left : Option (Grid 12) := box30498_5_gram47_leftRows.map Grid.ofRows
private theorem box30498_5_gram47_left_eq : splitChild? row30498Orientation.signs box30498_5_gram47_run0 0 0 5 10 (137615943333845) false = box30498_5_gram47_left := by decide +kernel

private def box30498_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram47_run0 0 0 5 10 (137615943333845) true).map Grid.toRows)
private def box30498_5_gram47_right : Option (Grid 12) := box30498_5_gram47_rightRows.map Grid.ofRows
private theorem box30498_5_gram47_right_eq : splitChild? row30498Orientation.signs box30498_5_gram47_run0 0 0 5 10 (137615943333845) true = box30498_5_gram47_right := by decide +kernel

private def box30498_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram47_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_5_gram48_run0 : Option (Grid 12) := box30498_5_gram48_run0Rows.map Grid.ofRows
private theorem box30498_5_gram48_run0_eq : (box30498_5_gram47_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_5_gram48_run0 := by decide +kernel

private theorem box30498_5_gram48_run : box30498_5_gram47_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_5_gram48_run0 :=
  box30498_5_gram48_run0_eq

private def box30498_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram48_run0 0 0 2 10 (-89116408366095) false).map Grid.toRows)
private def box30498_5_gram48_left : Option (Grid 12) := box30498_5_gram48_leftRows.map Grid.ofRows
private theorem box30498_5_gram48_left_eq : splitChild? row30498Orientation.signs box30498_5_gram48_run0 0 0 2 10 (-89116408366095) false = box30498_5_gram48_left := by decide +kernel

private def box30498_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram48_run0 0 0 2 10 (-89116408366095) true).map Grid.toRows)
private def box30498_5_gram48_right : Option (Grid 12) := box30498_5_gram48_rightRows.map Grid.ofRows
private theorem box30498_5_gram48_right_eq : splitChild? row30498Orientation.signs box30498_5_gram48_run0 0 0 2 10 (-89116408366095) true = box30498_5_gram48_right := by decide +kernel

private def box30498_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram48_left.bind (run row30498Orientation.signs 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072))).map Grid.toRows)
private def box30498_5_gram49_run0 : Option (Grid 12) := box30498_5_gram49_run0Rows.map Grid.ofRows
private theorem box30498_5_gram49_run0_eq : (box30498_5_gram48_left.bind (run row30498Orientation.signs 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072)) = box30498_5_gram49_run0 := by decide +kernel

private theorem box30498_5_gram49_run : box30498_5_gram48_left.bind (run row30498Orientation.signs 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072) = box30498_5_gram49_run0 :=
  box30498_5_gram49_run0_eq

def box30498_5_gram49 : Tree 12 := .close 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072
private theorem box30498_5_gram49_checked : box30498_5_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram49_run (by decide +kernel)

private def box30498_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram48_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072))).map Grid.toRows)
private def box30498_5_gram50_run0 : Option (Grid 12) := box30498_5_gram50_run0Rows.map Grid.ofRows
private theorem box30498_5_gram50_run0_eq : (box30498_5_gram48_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072)) = box30498_5_gram50_run0 := by decide +kernel

private theorem box30498_5_gram50_run : box30498_5_gram48_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072) = box30498_5_gram50_run0 :=
  box30498_5_gram50_run0_eq

private def box30498_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram50_run0 0 0 5 10 (119149259234948) false).map Grid.toRows)
private def box30498_5_gram50_left : Option (Grid 12) := box30498_5_gram50_leftRows.map Grid.ofRows
private theorem box30498_5_gram50_left_eq : splitChild? row30498Orientation.signs box30498_5_gram50_run0 0 0 5 10 (119149259234948) false = box30498_5_gram50_left := by decide +kernel

private def box30498_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram50_run0 0 0 5 10 (119149259234948) true).map Grid.toRows)
private def box30498_5_gram50_right : Option (Grid 12) := box30498_5_gram50_rightRows.map Grid.ofRows
private theorem box30498_5_gram50_right_eq : splitChild? row30498Orientation.signs box30498_5_gram50_run0 0 0 5 10 (119149259234948) true = box30498_5_gram50_right := by decide +kernel

private def box30498_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram50_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_5_gram51_run0 : Option (Grid 12) := box30498_5_gram51_run0Rows.map Grid.ofRows
private theorem box30498_5_gram51_run0_eq : (box30498_5_gram50_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_5_gram51_run0 := by decide +kernel

private theorem box30498_5_gram51_run : box30498_5_gram50_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_5_gram51_run0 :=
  box30498_5_gram51_run0_eq

private def box30498_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram51_run0 0 0 2 10 (-77427599344694) false).map Grid.toRows)
private def box30498_5_gram51_left : Option (Grid 12) := box30498_5_gram51_leftRows.map Grid.ofRows
private theorem box30498_5_gram51_left_eq : splitChild? row30498Orientation.signs box30498_5_gram51_run0 0 0 2 10 (-77427599344694) false = box30498_5_gram51_left := by decide +kernel

private def box30498_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram51_run0 0 0 2 10 (-77427599344694) true).map Grid.toRows)
private def box30498_5_gram51_right : Option (Grid 12) := box30498_5_gram51_rightRows.map Grid.ofRows
private theorem box30498_5_gram51_right_eq : splitChild? row30498Orientation.signs box30498_5_gram51_run0 0 0 2 10 (-77427599344694) true = box30498_5_gram51_right := by decide +kernel

private def box30498_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram51_left.bind (run row30498Orientation.signs 32 0x42a640a65041648040a684a0648084a5541040bab0524051504140ba549795b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a250a2a082))).map Grid.toRows)
private def box30498_5_gram52_run0 : Option (Grid 12) := box30498_5_gram52_run0Rows.map Grid.ofRows
private theorem box30498_5_gram52_run0_eq : (box30498_5_gram51_left.bind (run row30498Orientation.signs 32 0x42a640a65041648040a684a0648084a5541040bab0524051504140ba549795b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a250a2a082)) = box30498_5_gram52_run0 := by decide +kernel

private theorem box30498_5_gram52_run : box30498_5_gram51_left.bind (run row30498Orientation.signs 32 0x42a640a65041648040a684a0648084a5541040bab0524051504140ba549795b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a250a2a082) = box30498_5_gram52_run0 :=
  box30498_5_gram52_run0_eq

private def box30498_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram52_run0 0 0 5 10 (109915917185499) false).map Grid.toRows)
private def box30498_5_gram52_left : Option (Grid 12) := box30498_5_gram52_leftRows.map Grid.ofRows
private theorem box30498_5_gram52_left_eq : splitChild? row30498Orientation.signs box30498_5_gram52_run0 0 0 5 10 (109915917185499) false = box30498_5_gram52_left := by decide +kernel

private def box30498_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram52_run0 0 0 5 10 (109915917185499) true).map Grid.toRows)
private def box30498_5_gram52_right : Option (Grid 12) := box30498_5_gram52_rightRows.map Grid.ofRows
private theorem box30498_5_gram52_right_eq : splitChild? row30498Orientation.signs box30498_5_gram52_run0 0 0 5 10 (109915917185499) true = box30498_5_gram52_right := by decide +kernel

private def box30498_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram52_left.bind (run row30498Orientation.signs 17 0xa240421040a660a4a05454714051504121507120549740a675a26052504164a02150))).map Grid.toRows)
private def box30498_5_gram53_run0 : Option (Grid 12) := box30498_5_gram53_run0Rows.map Grid.ofRows
private theorem box30498_5_gram53_run0_eq : (box30498_5_gram52_left.bind (run row30498Orientation.signs 17 0xa240421040a660a4a05454714051504121507120549740a675a26052504164a02150)) = box30498_5_gram53_run0 := by decide +kernel

private theorem box30498_5_gram53_run : box30498_5_gram52_left.bind (run row30498Orientation.signs 17 0xa240421040a660a4a05454714051504121507120549740a675a26052504164a02150) = box30498_5_gram53_run0 :=
  box30498_5_gram53_run0_eq

def box30498_5_gram53 : Tree 12 := .close 17 0xa240421040a660a4a05454714051504121507120549740a675a26052504164a02150
private theorem box30498_5_gram53_checked : box30498_5_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram53_run (by decide +kernel)

private def box30498_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram52_right.bind (run row30498Orientation.signs 7 0xa042425140512150541054a250a2))).map Grid.toRows)
private def box30498_5_gram54_run0 : Option (Grid 12) := box30498_5_gram54_run0Rows.map Grid.ofRows
private theorem box30498_5_gram54_run0_eq : (box30498_5_gram52_right.bind (run row30498Orientation.signs 7 0xa042425140512150541054a250a2)) = box30498_5_gram54_run0 := by decide +kernel

private theorem box30498_5_gram54_run : box30498_5_gram52_right.bind (run row30498Orientation.signs 7 0xa042425140512150541054a250a2) = box30498_5_gram54_run0 :=
  box30498_5_gram54_run0_eq

def box30498_5_gram54 : Tree 12 := .close 7 0xa042425140512150541054a250a2
private theorem box30498_5_gram54_checked : box30498_5_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram54_run (by decide +kernel)

def box30498_5_gram52 : Tree 12 := .split 32 0x42a640a65041648040a684a0648084a5541040bab0524051504140ba549795b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a250a2a082 5 10 (109915917185499) box30498_5_gram53 box30498_5_gram54
private theorem box30498_5_gram52_checked : box30498_5_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram52_run box30498_5_gram52_left_eq box30498_5_gram52_right_eq box30498_5_gram53_checked box30498_5_gram54_checked

private def box30498_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram51_right.bind (run row30498Orientation.signs 3 0xa07270a2a072))).map Grid.toRows)
private def box30498_5_gram55_run0 : Option (Grid 12) := box30498_5_gram55_run0Rows.map Grid.ofRows
private theorem box30498_5_gram55_run0_eq : (box30498_5_gram51_right.bind (run row30498Orientation.signs 3 0xa07270a2a072)) = box30498_5_gram55_run0 := by decide +kernel

private theorem box30498_5_gram55_run : box30498_5_gram51_right.bind (run row30498Orientation.signs 3 0xa07270a2a072) = box30498_5_gram55_run0 :=
  box30498_5_gram55_run0_eq

private def box30498_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram55_run0 0 0 5 10 (109915917185499) false).map Grid.toRows)
private def box30498_5_gram55_left : Option (Grid 12) := box30498_5_gram55_leftRows.map Grid.ofRows
private theorem box30498_5_gram55_left_eq : splitChild? row30498Orientation.signs box30498_5_gram55_run0 0 0 5 10 (109915917185499) false = box30498_5_gram55_left := by decide +kernel

private def box30498_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram55_run0 0 0 5 10 (109915917185499) true).map Grid.toRows)
private def box30498_5_gram55_right : Option (Grid 12) := box30498_5_gram55_rightRows.map Grid.ofRows
private theorem box30498_5_gram55_right_eq : splitChild? row30498Orientation.signs box30498_5_gram55_run0 0 0 5 10 (109915917185499) true = box30498_5_gram55_right := by decide +kernel

private def box30498_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram55_left.bind (run row30498Orientation.signs 7 0xb762b05265a7b2a582a575a250a2))).map Grid.toRows)
private def box30498_5_gram56_run0 : Option (Grid 12) := box30498_5_gram56_run0Rows.map Grid.ofRows
private theorem box30498_5_gram56_run0_eq : (box30498_5_gram55_left.bind (run row30498Orientation.signs 7 0xb762b05265a7b2a582a575a250a2)) = box30498_5_gram56_run0 := by decide +kernel

private theorem box30498_5_gram56_run : box30498_5_gram55_left.bind (run row30498Orientation.signs 7 0xb762b05265a7b2a582a575a250a2) = box30498_5_gram56_run0 :=
  box30498_5_gram56_run0_eq

private def box30498_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram56_run0 0 0 2 10 (-71583194833993) false).map Grid.toRows)
private def box30498_5_gram56_left : Option (Grid 12) := box30498_5_gram56_leftRows.map Grid.ofRows
private theorem box30498_5_gram56_left_eq : splitChild? row30498Orientation.signs box30498_5_gram56_run0 0 0 2 10 (-71583194833993) false = box30498_5_gram56_left := by decide +kernel

private def box30498_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram56_run0 0 0 2 10 (-71583194833993) true).map Grid.toRows)
private def box30498_5_gram56_right : Option (Grid 12) := box30498_5_gram56_rightRows.map Grid.ofRows
private theorem box30498_5_gram56_right_eq : splitChild? row30498Orientation.signs box30498_5_gram56_run0 0 0 2 10 (-71583194833993) true = box30498_5_gram56_right := by decide +kernel

private def box30498_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram56_left.bind (run row30498Orientation.signs 22 0xb0a4a082ba62b0524051504140ba54b7b49782a5b765b265807387a276a275a265a2b0a250a2a082a072ba62))).map Grid.toRows)
private def box30498_5_gram57_run0 : Option (Grid 12) := box30498_5_gram57_run0Rows.map Grid.ofRows
private theorem box30498_5_gram57_run0_eq : (box30498_5_gram56_left.bind (run row30498Orientation.signs 22 0xb0a4a082ba62b0524051504140ba54b7b49782a5b765b265807387a276a275a265a2b0a250a2a082a072ba62)) = box30498_5_gram57_run0 := by decide +kernel

private theorem box30498_5_gram57_run : box30498_5_gram56_left.bind (run row30498Orientation.signs 22 0xb0a4a082ba62b0524051504140ba54b7b49782a5b765b265807387a276a275a265a2b0a250a2a082a072ba62) = box30498_5_gram57_run0 :=
  box30498_5_gram57_run0_eq

def box30498_5_gram57 : Tree 12 := .close 22 0xb0a4a082ba62b0524051504140ba54b7b49782a5b765b265807387a276a275a265a2b0a250a2a082a072ba62
private theorem box30498_5_gram57_checked : box30498_5_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram56_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram57_run (by decide +kernel)

private def box30498_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram56_right.bind (run row30498Orientation.signs 21 0xb0a4a082b0524051504140ba54b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_5_gram58_run0 : Option (Grid 12) := box30498_5_gram58_run0Rows.map Grid.ofRows
private theorem box30498_5_gram58_run0_eq : (box30498_5_gram56_right.bind (run row30498Orientation.signs 21 0xb0a4a082b0524051504140ba54b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072)) = box30498_5_gram58_run0 := by decide +kernel

private theorem box30498_5_gram58_run : box30498_5_gram56_right.bind (run row30498Orientation.signs 21 0xb0a4a082b0524051504140ba54b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072) = box30498_5_gram58_run0 :=
  box30498_5_gram58_run0_eq

def box30498_5_gram58 : Tree 12 := .close 21 0xb0a4a082b0524051504140ba54b7b49782a5ba75b765b265b065807387a276a275a265a250a2a082a072
private theorem box30498_5_gram58_checked : box30498_5_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram58_run (by decide +kernel)

def box30498_5_gram56 : Tree 12 := .split 7 0xb762b05265a7b2a582a575a250a2 2 10 (-71583194833993) box30498_5_gram57 box30498_5_gram58
private theorem box30498_5_gram56_checked : box30498_5_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram55_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram56_run box30498_5_gram56_left_eq box30498_5_gram56_right_eq box30498_5_gram57_checked box30498_5_gram58_checked

private def box30498_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram55_right.bind (run row30498Orientation.signs 32 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a640a684a240516480428040ba50a8549784a58073b0a2405195b7549787a5ba7575a275a895b7b49787a286a2a0826082b762b052b7a5b2a582a542a565a250a2))).map Grid.toRows)
private def box30498_5_gram59_run0 : Option (Grid 12) := box30498_5_gram59_run0Rows.map Grid.ofRows
private theorem box30498_5_gram59_run0_eq : (box30498_5_gram55_right.bind (run row30498Orientation.signs 32 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a640a684a240516480428040ba50a8549784a58073b0a2405195b7549787a5ba7575a275a895b7b49787a286a2a0826082b762b052b7a5b2a582a542a565a250a2)) = box30498_5_gram59_run0 := by decide +kernel

private def box30498_5_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram59_run0.bind (run row30498Orientation.signs 29 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a6))).map Grid.toRows)
private def box30498_5_gram59_run32 : Option (Grid 12) := box30498_5_gram59_run32Rows.map Grid.ofRows
private theorem box30498_5_gram59_run32_eq : (box30498_5_gram59_run0.bind (run row30498Orientation.signs 29 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a6)) = box30498_5_gram59_run32 := by decide +kernel

private theorem box30498_5_gram59_run : box30498_5_gram55_right.bind (run row30498Orientation.signs 61 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a640a684a240516480428040ba50a8549784a58073b0a2405195b7549787a5ba7575a275a895b7b49787a286a2a0826082b762b052b7a5b2a582a542a565a250a2) = box30498_5_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 29 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a640a684a240516480428040ba50a8549784a58073b0a2405195b7549787a5ba7575a275a895b7b49787a286a2a0826082b762b052b7a5b2a582a542a565a250a2 box30498_5_gram59_run0_eq (box30498_5_gram59_run32_eq)

def box30498_5_gram59 : Tree 12 := .close 61 0x40a6a08560a4a0424051504150a840a66052a042405150416480428050a84086a0b484a2b0525041b4a0648042804082b052504184a0428042a640a684a240516480428040ba50a8549784a58073b0a2405195b7549787a5ba7575a275a895b7b49787a286a2a0826082b762b052b7a5b2a582a542a565a250a2
private theorem box30498_5_gram59_checked : box30498_5_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram59_run (by decide +kernel)

def box30498_5_gram55 : Tree 12 := .split 3 0xa07270a2a072 5 10 (109915917185499) box30498_5_gram56 box30498_5_gram59
private theorem box30498_5_gram55_checked : box30498_5_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram55_run box30498_5_gram55_left_eq box30498_5_gram55_right_eq box30498_5_gram56_checked box30498_5_gram59_checked

def box30498_5_gram51 : Tree 12 := .split 1 0xb7a5 2 10 (-77427599344694) box30498_5_gram52 box30498_5_gram55
private theorem box30498_5_gram51_checked : box30498_5_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram51_run box30498_5_gram51_left_eq box30498_5_gram51_right_eq box30498_5_gram52_checked box30498_5_gram55_checked

private def box30498_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram50_right.bind (run row30498Orientation.signs 32 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4b05240515041b4a0648040ba54b784a5b0525041b4a0541040bab0524051504140bab497ba7550a2a072b762b052703250a854a732a7b8a5b7a5b2a5a37550a2))).map Grid.toRows)
private def box30498_5_gram60_run0 : Option (Grid 12) := box30498_5_gram60_run0Rows.map Grid.ofRows
private theorem box30498_5_gram60_run0_eq : (box30498_5_gram50_right.bind (run row30498Orientation.signs 32 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4b05240515041b4a0648040ba54b784a5b0525041b4a0541040bab0524051504140bab497ba7550a2a072b762b052703250a854a732a7b8a5b7a5b2a5a37550a2)) = box30498_5_gram60_run0 := by decide +kernel

private def box30498_5_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram60_run0.bind (run row30498Orientation.signs 14 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4))).map Grid.toRows)
private def box30498_5_gram60_run32 : Option (Grid 12) := box30498_5_gram60_run32Rows.map Grid.ofRows
private theorem box30498_5_gram60_run32_eq : (box30498_5_gram60_run0.bind (run row30498Orientation.signs 14 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4)) = box30498_5_gram60_run32 := by decide +kernel

private theorem box30498_5_gram60_run : box30498_5_gram50_right.bind (run row30498Orientation.signs 46 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4b05240515041b4a0648040ba54b784a5b0525041b4a0541040bab0524051504140bab497ba7550a2a072b762b052703250a854a732a7b8a5b7a5b2a5a37550a2) = box30498_5_gram60_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4b05240515041b4a0648040ba54b784a5b0525041b4a0541040bab0524051504140bab497ba7550a2a072b762b052703250a854a732a7b8a5b7a5b2a5a37550a2 box30498_5_gram60_run0_eq (box30498_5_gram60_run32_eq)

private def box30498_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram60_run32 0 0 2 10 (-77427599344694) false).map Grid.toRows)
private def box30498_5_gram60_left : Option (Grid 12) := box30498_5_gram60_leftRows.map Grid.ofRows
private theorem box30498_5_gram60_left_eq : splitChild? row30498Orientation.signs box30498_5_gram60_run32 0 0 2 10 (-77427599344694) false = box30498_5_gram60_left := by decide +kernel

private def box30498_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram60_run32 0 0 2 10 (-77427599344694) true).map Grid.toRows)
private def box30498_5_gram60_right : Option (Grid 12) := box30498_5_gram60_rightRows.map Grid.ofRows
private theorem box30498_5_gram60_right_eq : splitChild? row30498Orientation.signs box30498_5_gram60_run32 0 0 2 10 (-77427599344694) true = box30498_5_gram60_right := by decide +kernel

private def box30498_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram60_left.bind (run row30498Orientation.signs 4 0x504154a250a2a072))).map Grid.toRows)
private def box30498_5_gram61_run0 : Option (Grid 12) := box30498_5_gram61_run0Rows.map Grid.ofRows
private theorem box30498_5_gram61_run0_eq : (box30498_5_gram60_left.bind (run row30498Orientation.signs 4 0x504154a250a2a072)) = box30498_5_gram61_run0 := by decide +kernel

private theorem box30498_5_gram61_run : box30498_5_gram60_left.bind (run row30498Orientation.signs 4 0x504154a250a2a072) = box30498_5_gram61_run0 :=
  box30498_5_gram61_run0_eq

def box30498_5_gram61 : Tree 12 := .close 4 0x504154a250a2a072
private theorem box30498_5_gram61_checked : box30498_5_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram61_run (by decide +kernel)

private def box30498_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram60_right.bind (run row30498Orientation.signs 32 0x60a44072a042405142a04250541050a840a6a0b4807387a254a2b052605240515041b4a0648040ba42a682b584a5a0b4807387a265a254a2b0a250a2a072ba62b0525041b4a0b8605410))).map Grid.toRows)
private def box30498_5_gram62_run0 : Option (Grid 12) := box30498_5_gram62_run0Rows.map Grid.ofRows
private theorem box30498_5_gram62_run0_eq : (box30498_5_gram60_right.bind (run row30498Orientation.signs 32 0x60a44072a042405142a04250541050a840a6a0b4807387a254a2b052605240515041b4a0648040ba42a682b584a5a0b4807387a265a254a2b0a250a2a072ba62b0525041b4a0b8605410)) = box30498_5_gram62_run0 := by decide +kernel

private def box30498_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram62_run0.bind (run row30498Orientation.signs 5 0x60a44072a042405142a0))).map Grid.toRows)
private def box30498_5_gram62_run32 : Option (Grid 12) := box30498_5_gram62_run32Rows.map Grid.ofRows
private theorem box30498_5_gram62_run32_eq : (box30498_5_gram62_run0.bind (run row30498Orientation.signs 5 0x60a44072a042405142a0)) = box30498_5_gram62_run32 := by decide +kernel

private theorem box30498_5_gram62_run : box30498_5_gram60_right.bind (run row30498Orientation.signs 37 0x60a44072a042405142a04250541050a840a6a0b4807387a254a2b052605240515041b4a0648040ba42a682b584a5a0b4807387a265a254a2b0a250a2a072ba62b0525041b4a0b8605410) = box30498_5_gram62_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0x60a44072a042405142a04250541050a840a6a0b4807387a254a2b052605240515041b4a0648040ba42a682b584a5a0b4807387a265a254a2b0a250a2a072ba62b0525041b4a0b8605410 box30498_5_gram62_run0_eq (box30498_5_gram62_run32_eq)

def box30498_5_gram62 : Tree 12 := .close 37 0x60a44072a042405142a04250541050a840a6a0b4807387a254a2b052605240515041b4a0648040ba42a682b584a5a0b4807387a265a254a2b0a250a2a072ba62b0525041b4a0b8605410
private theorem box30498_5_gram62_checked : box30498_5_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram62_run (by decide +kernel)

def box30498_5_gram60 : Tree 12 := .split 46 0x40ba82b5a0b4b0525041b86040baa0b4b052504140ba54b742a6a0b4b05240515041b4a0648040ba54b784a5b0525041b4a0541040bab0524051504140bab497ba7550a2a072b762b052703250a854a732a7b8a5b7a5b2a5a37550a2 2 10 (-77427599344694) box30498_5_gram61 box30498_5_gram62
private theorem box30498_5_gram60_checked : box30498_5_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram60_run box30498_5_gram60_left_eq box30498_5_gram60_right_eq box30498_5_gram61_checked box30498_5_gram62_checked

def box30498_5_gram50 : Tree 12 := .split 5 0xa072876270a676a2a072 5 10 (119149259234948) box30498_5_gram51 box30498_5_gram60
private theorem box30498_5_gram50_checked : box30498_5_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram50_run box30498_5_gram50_left_eq box30498_5_gram50_right_eq box30498_5_gram51_checked box30498_5_gram60_checked

def box30498_5_gram48 : Tree 12 := .split 1 0xb7a5 2 10 (-89116408366095) box30498_5_gram49 box30498_5_gram50
private theorem box30498_5_gram48_checked : box30498_5_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram48_run box30498_5_gram48_left_eq box30498_5_gram48_right_eq box30498_5_gram49_checked box30498_5_gram50_checked

private def box30498_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram47_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_5_gram63_run0 : Option (Grid 12) := box30498_5_gram63_run0Rows.map Grid.ofRows
private theorem box30498_5_gram63_run0_eq : (box30498_5_gram47_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_5_gram63_run0 := by decide +kernel

private theorem box30498_5_gram63_run : box30498_5_gram47_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_5_gram63_run0 :=
  box30498_5_gram63_run0_eq

def box30498_5_gram63 : Tree 12 := .close 1 0xb2a5
private theorem box30498_5_gram63_checked : box30498_5_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram63_run (by decide +kernel)

def box30498_5_gram47 : Tree 12 := .split 1 0xa082 5 10 (137615943333845) box30498_5_gram48 box30498_5_gram63
private theorem box30498_5_gram47_checked : box30498_5_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram47_run box30498_5_gram47_left_eq box30498_5_gram47_right_eq box30498_5_gram48_checked box30498_5_gram63_checked

private def box30498_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram46_right.bind (run row30498Orientation.signs 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_5_gram64_run0 : Option (Grid 12) := box30498_5_gram64_run0Rows.map Grid.ofRows
private theorem box30498_5_gram64_run0_eq : (box30498_5_gram46_right.bind (run row30498Orientation.signs 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_5_gram64_run0 := by decide +kernel

private theorem box30498_5_gram64_run : box30498_5_gram46_right.bind (run row30498Orientation.signs 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_5_gram64_run0 :=
  box30498_5_gram64_run0_eq

private def box30498_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram64_run0 0 0 5 10 (136467569790262) false).map Grid.toRows)
private def box30498_5_gram64_left : Option (Grid 12) := box30498_5_gram64_leftRows.map Grid.ofRows
private theorem box30498_5_gram64_left_eq : splitChild? row30498Orientation.signs box30498_5_gram64_run0 0 0 5 10 (136467569790262) false = box30498_5_gram64_left := by decide +kernel

private def box30498_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram64_run0 0 0 5 10 (136467569790262) true).map Grid.toRows)
private def box30498_5_gram64_right : Option (Grid 12) := box30498_5_gram64_rightRows.map Grid.ofRows
private theorem box30498_5_gram64_right_eq : splitChild? row30498Orientation.signs box30498_5_gram64_run0 0 0 5 10 (136467569790262) true = box30498_5_gram64_right := by decide +kernel

private def box30498_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram64_left.bind (run row30498Orientation.signs 19 0xb05295b7a27676a2a082b7625062a276b265807387a276a2a27676a265a2a27676a2a27676a2))).map Grid.toRows)
private def box30498_5_gram65_run0 : Option (Grid 12) := box30498_5_gram65_run0Rows.map Grid.ofRows
private theorem box30498_5_gram65_run0_eq : (box30498_5_gram64_left.bind (run row30498Orientation.signs 19 0xb05295b7a27676a2a082b7625062a276b265807387a276a2a27676a265a2a27676a2a27676a2)) = box30498_5_gram65_run0 := by decide +kernel

private theorem box30498_5_gram65_run : box30498_5_gram64_left.bind (run row30498Orientation.signs 19 0xb05295b7a27676a2a082b7625062a276b265807387a276a2a27676a265a2a27676a2a27676a2) = box30498_5_gram65_run0 :=
  box30498_5_gram65_run0_eq

private def box30498_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram65_run0 0 0 5 10 (118575072463156) false).map Grid.toRows)
private def box30498_5_gram65_left : Option (Grid 12) := box30498_5_gram65_leftRows.map Grid.ofRows
private theorem box30498_5_gram65_left_eq : splitChild? row30498Orientation.signs box30498_5_gram65_run0 0 0 5 10 (118575072463156) false = box30498_5_gram65_left := by decide +kernel

private def box30498_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram65_run0 0 0 5 10 (118575072463156) true).map Grid.toRows)
private def box30498_5_gram65_right : Option (Grid 12) := box30498_5_gram65_rightRows.map Grid.ofRows
private theorem box30498_5_gram65_right_eq : splitChild? row30498Orientation.signs box30498_5_gram65_run0 0 0 5 10 (118575072463156) true = box30498_5_gram65_right := by decide +kernel

private def box30498_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram65_left.bind (run row30498Orientation.signs 32 0x50a4a08240824051504184a054a04280541040ba50a85497a0b4807384a2b0a270a2a082ba624051421040ba95b754b7b49784a52185ba75b765b265807387a265a2b0a270a250a2a082405165a7549782a581a5ba7575a2))).map Grid.toRows)
private def box30498_5_gram66_run0 : Option (Grid 12) := box30498_5_gram66_run0Rows.map Grid.ofRows
private theorem box30498_5_gram66_run0_eq : (box30498_5_gram65_left.bind (run row30498Orientation.signs 32 0x50a4a08240824051504184a054a04280541040ba50a85497a0b4807384a2b0a270a2a082ba624051421040ba95b754b7b49784a52185ba75b765b265807387a265a2b0a270a250a2a082405165a7549782a581a5ba7575a2)) = box30498_5_gram66_run0 := by decide +kernel

private def box30498_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram66_run0.bind (run row30498Orientation.signs 12 0x50a4a08240824051504184a054a04280541040ba50a85497))).map Grid.toRows)
private def box30498_5_gram66_run32 : Option (Grid 12) := box30498_5_gram66_run32Rows.map Grid.ofRows
private theorem box30498_5_gram66_run32_eq : (box30498_5_gram66_run0.bind (run row30498Orientation.signs 12 0x50a4a08240824051504184a054a04280541040ba50a85497)) = box30498_5_gram66_run32 := by decide +kernel

private theorem box30498_5_gram66_run : box30498_5_gram65_left.bind (run row30498Orientation.signs 44 0x50a4a08240824051504184a054a04280541040ba50a85497a0b4807384a2b0a270a2a082ba624051421040ba95b754b7b49784a52185ba75b765b265807387a265a2b0a270a250a2a082405165a7549782a581a5ba7575a2) = box30498_5_gram66_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x50a4a08240824051504184a054a04280541040ba50a85497a0b4807384a2b0a270a2a082ba624051421040ba95b754b7b49784a52185ba75b765b265807387a265a2b0a270a250a2a082405165a7549782a581a5ba7575a2 box30498_5_gram66_run0_eq (box30498_5_gram66_run32_eq)

def box30498_5_gram66 : Tree 12 := .close 44 0x50a4a08240824051504184a054a04280541040ba50a85497a0b4807384a2b0a270a2a082ba624051421040ba95b754b7b49784a52185ba75b765b265807387a265a2b0a270a250a2a082405165a7549782a581a5ba7575a2
private theorem box30498_5_gram66_checked : box30498_5_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram65_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram66_run (by decide +kernel)

private def box30498_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram65_right.bind (run row30498Orientation.signs 23 0x7042405142a042505410421021ba40ba50a8b497a0b4b0a4ba62b7624051504140bab497b2a554a2b0a250a2ba52))).map Grid.toRows)
private def box30498_5_gram67_run0 : Option (Grid 12) := box30498_5_gram67_run0Rows.map Grid.ofRows
private theorem box30498_5_gram67_run0_eq : (box30498_5_gram65_right.bind (run row30498Orientation.signs 23 0x7042405142a042505410421021ba40ba50a8b497a0b4b0a4ba62b7624051504140bab497b2a554a2b0a250a2ba52)) = box30498_5_gram67_run0 := by decide +kernel

private theorem box30498_5_gram67_run : box30498_5_gram65_right.bind (run row30498Orientation.signs 23 0x7042405142a042505410421021ba40ba50a8b497a0b4b0a4ba62b7624051504140bab497b2a554a2b0a250a2ba52) = box30498_5_gram67_run0 :=
  box30498_5_gram67_run0_eq

def box30498_5_gram67 : Tree 12 := .close 23 0x7042405142a042505410421021ba40ba50a8b497a0b4b0a4ba62b7624051504140bab497b2a554a2b0a250a2ba52
private theorem box30498_5_gram67_checked : box30498_5_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram67_run (by decide +kernel)

def box30498_5_gram65 : Tree 12 := .split 19 0xb05295b7a27676a2a082b7625062a276b265807387a276a2a27676a265a2a27676a2a27676a2 5 10 (118575072463156) box30498_5_gram66 box30498_5_gram67
private theorem box30498_5_gram65_checked : box30498_5_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram64_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram65_run box30498_5_gram65_left_eq box30498_5_gram65_right_eq box30498_5_gram66_checked box30498_5_gram67_checked

private def box30498_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram64_right.bind (run row30498Orientation.signs 1 0xba52))).map Grid.toRows)
private def box30498_5_gram68_run0 : Option (Grid 12) := box30498_5_gram68_run0Rows.map Grid.ofRows
private theorem box30498_5_gram68_run0_eq : (box30498_5_gram64_right.bind (run row30498Orientation.signs 1 0xba52)) = box30498_5_gram68_run0 := by decide +kernel

private theorem box30498_5_gram68_run : box30498_5_gram64_right.bind (run row30498Orientation.signs 1 0xba52) = box30498_5_gram68_run0 :=
  box30498_5_gram68_run0_eq

def box30498_5_gram68 : Tree 12 := .close 1 0xba52
private theorem box30498_5_gram68_checked : box30498_5_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram68_run (by decide +kernel)

def box30498_5_gram64 : Tree 12 := .split 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (136467569790262) box30498_5_gram65 box30498_5_gram68
private theorem box30498_5_gram64_checked : box30498_5_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram46_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram64_run box30498_5_gram64_left_eq box30498_5_gram64_right_eq box30498_5_gram65_checked box30498_5_gram68_checked

def box30498_5_gram46 : Tree 12 := .split 0 0x0 2 10 (-65738790323292) box30498_5_gram47 box30498_5_gram64
theorem box30498_5_gram46_checked : box30498_5_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram46_run box30498_5_gram46_left_eq box30498_5_gram46_right_eq box30498_5_gram47_checked box30498_5_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
