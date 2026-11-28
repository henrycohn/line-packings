module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

/-! # Gram checks for row 30498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
private def box30498_8_gram60_run0 : Option (Grid 12) := box30498_8_gram60_run0Rows.map Grid.ofRows
private theorem box30498_8_gram60_run0_eq : (box30498_8_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_8_gram60_run0 := by decide +kernel

private theorem box30498_8_gram60_run : box30498_8_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_8_gram60_run0 :=
  box30498_8_gram60_run0_eq

private def box30498_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram60_run0 0 0 2 10 (-68451477373796) false).map Grid.toRows)
private def box30498_8_gram60_left : Option (Grid 12) := box30498_8_gram60_leftRows.map Grid.ofRows
private theorem box30498_8_gram60_left_eq : splitChild? row30498Orientation.signs box30498_8_gram60_run0 0 0 2 10 (-68451477373796) false = box30498_8_gram60_left := by decide +kernel

private def box30498_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram60_run0 0 0 2 10 (-68451477373796) true).map Grid.toRows)
private def box30498_8_gram60_right : Option (Grid 12) := box30498_8_gram60_rightRows.map Grid.ofRows
private theorem box30498_8_gram60_right_eq : splitChild? row30498Orientation.signs box30498_8_gram60_run0 0 0 2 10 (-68451477373796) true = box30498_8_gram60_right := by decide +kernel

private def box30498_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram60_left.bind (run row30498Orientation.signs 2 0x32a7a082))).map Grid.toRows)
private def box30498_8_gram61_run0 : Option (Grid 12) := box30498_8_gram61_run0Rows.map Grid.ofRows
private theorem box30498_8_gram61_run0_eq : (box30498_8_gram60_left.bind (run row30498Orientation.signs 2 0x32a7a082)) = box30498_8_gram61_run0 := by decide +kernel

private theorem box30498_8_gram61_run : box30498_8_gram60_left.bind (run row30498Orientation.signs 2 0x32a7a082) = box30498_8_gram61_run0 :=
  box30498_8_gram61_run0_eq

private def box30498_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram61_run0 0 0 5 10 (133562078061194) false).map Grid.toRows)
private def box30498_8_gram61_left : Option (Grid 12) := box30498_8_gram61_leftRows.map Grid.ofRows
private theorem box30498_8_gram61_left_eq : splitChild? row30498Orientation.signs box30498_8_gram61_run0 0 0 5 10 (133562078061194) false = box30498_8_gram61_left := by decide +kernel

private def box30498_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram61_run0 0 0 5 10 (133562078061194) true).map Grid.toRows)
private def box30498_8_gram61_right : Option (Grid 12) := box30498_8_gram61_rightRows.map Grid.ofRows
private theorem box30498_8_gram61_right_eq : splitChild? row30498Orientation.signs box30498_8_gram61_run0 0 0 5 10 (133562078061194) true = box30498_8_gram61_right := by decide +kernel

private def box30498_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram61_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_8_gram62_run0 : Option (Grid 12) := box30498_8_gram62_run0Rows.map Grid.ofRows
private theorem box30498_8_gram62_run0_eq : (box30498_8_gram61_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_8_gram62_run0 := by decide +kernel

private theorem box30498_8_gram62_run : box30498_8_gram61_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_8_gram62_run0 :=
  box30498_8_gram62_run0_eq

private def box30498_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram62_run0 0 0 2 10 (-91561698861648) false).map Grid.toRows)
private def box30498_8_gram62_left : Option (Grid 12) := box30498_8_gram62_leftRows.map Grid.ofRows
private theorem box30498_8_gram62_left_eq : splitChild? row30498Orientation.signs box30498_8_gram62_run0 0 0 2 10 (-91561698861648) false = box30498_8_gram62_left := by decide +kernel

private def box30498_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram62_run0 0 0 2 10 (-91561698861648) true).map Grid.toRows)
private def box30498_8_gram62_right : Option (Grid 12) := box30498_8_gram62_rightRows.map Grid.ofRows
private theorem box30498_8_gram62_right_eq : splitChild? row30498Orientation.signs box30498_8_gram62_run0 0 0 2 10 (-91561698861648) true = box30498_8_gram62_right := by decide +kernel

private def box30498_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram62_left.bind (run row30498Orientation.signs 31 0x504140a654a264a0648042a684a564755471405171b07120541040ba54b7b497a0726072ba62b762b052405150a8b2a576a265a270a250a2a082a0727032))).map Grid.toRows)
private def box30498_8_gram63_run0 : Option (Grid 12) := box30498_8_gram63_run0Rows.map Grid.ofRows
private theorem box30498_8_gram63_run0_eq : (box30498_8_gram62_left.bind (run row30498Orientation.signs 31 0x504140a654a264a0648042a684a564755471405171b07120541040ba54b7b497a0726072ba62b762b052405150a8b2a576a265a270a250a2a082a0727032)) = box30498_8_gram63_run0 := by decide +kernel

private theorem box30498_8_gram63_run : box30498_8_gram62_left.bind (run row30498Orientation.signs 31 0x504140a654a264a0648042a684a564755471405171b07120541040ba54b7b497a0726072ba62b762b052405150a8b2a576a265a270a250a2a082a0727032) = box30498_8_gram63_run0 :=
  box30498_8_gram63_run0_eq

def box30498_8_gram63 : Tree 12 := .close 31 0x504140a654a264a0648042a684a564755471405171b07120541040ba54b7b497a0726072ba62b762b052405150a8b2a576a265a270a250a2a082a0727032
private theorem box30498_8_gram63_checked : box30498_8_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram63_run (by decide +kernel)

private def box30498_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram62_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072))).map Grid.toRows)
private def box30498_8_gram64_run0 : Option (Grid 12) := box30498_8_gram64_run0Rows.map Grid.ofRows
private theorem box30498_8_gram64_run0_eq : (box30498_8_gram62_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072)) = box30498_8_gram64_run0 := by decide +kernel

private theorem box30498_8_gram64_run : box30498_8_gram62_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072) = box30498_8_gram64_run0 :=
  box30498_8_gram64_run0_eq

private def box30498_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram64_run0 0 0 5 10 (116553025720973) false).map Grid.toRows)
private def box30498_8_gram64_left : Option (Grid 12) := box30498_8_gram64_leftRows.map Grid.ofRows
private theorem box30498_8_gram64_left_eq : splitChild? row30498Orientation.signs box30498_8_gram64_run0 0 0 5 10 (116553025720973) false = box30498_8_gram64_left := by decide +kernel

private def box30498_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram64_run0 0 0 5 10 (116553025720973) true).map Grid.toRows)
private def box30498_8_gram64_right : Option (Grid 12) := box30498_8_gram64_rightRows.map Grid.ofRows
private theorem box30498_8_gram64_right_eq : splitChild? row30498Orientation.signs box30498_8_gram64_run0 0 0 5 10 (116553025720973) true = box30498_8_gram64_right := by decide +kernel

private theorem box30498_8_gram65_run : box30498_8_gram64_left.bind (run row30498Orientation.signs 0 0x0) = box30498_8_gram64_left :=
  run_from_zero row30498Orientation.signs 0 box30498_8_gram64_left

private def box30498_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram64_left 0 0 2 10 (-80006588117722) false).map Grid.toRows)
private def box30498_8_gram65_left : Option (Grid 12) := box30498_8_gram65_leftRows.map Grid.ofRows
private theorem box30498_8_gram65_left_eq : splitChild? row30498Orientation.signs box30498_8_gram64_left 0 0 2 10 (-80006588117722) false = box30498_8_gram65_left := by decide +kernel

private def box30498_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram64_left 0 0 2 10 (-80006588117722) true).map Grid.toRows)
private def box30498_8_gram65_right : Option (Grid 12) := box30498_8_gram65_rightRows.map Grid.ofRows
private theorem box30498_8_gram65_right_eq : splitChild? row30498Orientation.signs box30498_8_gram64_left 0 0 2 10 (-80006588117722) true = box30498_8_gram65_right := by decide +kernel

private def box30498_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram65_left.bind (run row30498Orientation.signs 4 0xb762b2a576a2a072))).map Grid.toRows)
private def box30498_8_gram66_run0 : Option (Grid 12) := box30498_8_gram66_run0Rows.map Grid.ofRows
private theorem box30498_8_gram66_run0_eq : (box30498_8_gram65_left.bind (run row30498Orientation.signs 4 0xb762b2a576a2a072)) = box30498_8_gram66_run0 := by decide +kernel

private theorem box30498_8_gram66_run : box30498_8_gram65_left.bind (run row30498Orientation.signs 4 0xb762b2a576a2a072) = box30498_8_gram66_run0 :=
  box30498_8_gram66_run0_eq

private def box30498_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram66_run0 0 0 5 10 (108048499550862) false).map Grid.toRows)
private def box30498_8_gram66_left : Option (Grid 12) := box30498_8_gram66_leftRows.map Grid.ofRows
private theorem box30498_8_gram66_left_eq : splitChild? row30498Orientation.signs box30498_8_gram66_run0 0 0 5 10 (108048499550862) false = box30498_8_gram66_left := by decide +kernel

private def box30498_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram66_run0 0 0 5 10 (108048499550862) true).map Grid.toRows)
private def box30498_8_gram66_right : Option (Grid 12) := box30498_8_gram66_rightRows.map Grid.ofRows
private theorem box30498_8_gram66_right_eq : splitChild? row30498Orientation.signs box30498_8_gram66_run0 0 0 5 10 (108048499550862) true = box30498_8_gram66_right := by decide +kernel

private def box30498_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram66_left.bind (run row30498Orientation.signs 2 0x95b7b7a5))).map Grid.toRows)
private def box30498_8_gram67_run0 : Option (Grid 12) := box30498_8_gram67_run0Rows.map Grid.ofRows
private theorem box30498_8_gram67_run0_eq : (box30498_8_gram66_left.bind (run row30498Orientation.signs 2 0x95b7b7a5)) = box30498_8_gram67_run0 := by decide +kernel

private theorem box30498_8_gram67_run : box30498_8_gram66_left.bind (run row30498Orientation.signs 2 0x95b7b7a5) = box30498_8_gram67_run0 :=
  box30498_8_gram67_run0_eq

private def box30498_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram67_run0 0 0 2 10 (-85784143489685) false).map Grid.toRows)
private def box30498_8_gram67_left : Option (Grid 12) := box30498_8_gram67_leftRows.map Grid.ofRows
private theorem box30498_8_gram67_left_eq : splitChild? row30498Orientation.signs box30498_8_gram67_run0 0 0 2 10 (-85784143489685) false = box30498_8_gram67_left := by decide +kernel

private def box30498_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram67_run0 0 0 2 10 (-85784143489685) true).map Grid.toRows)
private def box30498_8_gram67_right : Option (Grid 12) := box30498_8_gram67_rightRows.map Grid.ofRows
private theorem box30498_8_gram67_right_eq : splitChild? row30498Orientation.signs box30498_8_gram67_run0 0 0 2 10 (-85784143489685) true = box30498_8_gram67_right := by decide +kernel

private def box30498_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram67_left.bind (run row30498Orientation.signs 32 0xa042405142a0549742a640a642a5647575a25471405171b07120541075a895b740a6647587a254a270a2a08260826072b762b05250a842a682a5647576a265a250a2a072))).map Grid.toRows)
private def box30498_8_gram68_run0 : Option (Grid 12) := box30498_8_gram68_run0Rows.map Grid.ofRows
private theorem box30498_8_gram68_run0_eq : (box30498_8_gram67_left.bind (run row30498Orientation.signs 32 0xa042405142a0549742a640a642a5647575a25471405171b07120541075a895b740a6647587a254a270a2a08260826072b762b05250a842a682a5647576a265a250a2a072)) = box30498_8_gram68_run0 := by decide +kernel

private def box30498_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram68_run0.bind (run row30498Orientation.signs 2 0xa0424051))).map Grid.toRows)
private def box30498_8_gram68_run32 : Option (Grid 12) := box30498_8_gram68_run32Rows.map Grid.ofRows
private theorem box30498_8_gram68_run32_eq : (box30498_8_gram68_run0.bind (run row30498Orientation.signs 2 0xa0424051)) = box30498_8_gram68_run32 := by decide +kernel

private theorem box30498_8_gram68_run : box30498_8_gram67_left.bind (run row30498Orientation.signs 34 0xa042405142a0549742a640a642a5647575a25471405171b07120541075a895b740a6647587a254a270a2a08260826072b762b05250a842a682a5647576a265a250a2a072) = box30498_8_gram68_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0xa042405142a0549742a640a642a5647575a25471405171b07120541075a895b740a6647587a254a270a2a08260826072b762b05250a842a682a5647576a265a250a2a072 box30498_8_gram68_run0_eq (box30498_8_gram68_run32_eq)

def box30498_8_gram68 : Tree 12 := .close 34 0xa042405142a0549742a640a642a5647575a25471405171b07120541075a895b740a6647587a254a270a2a08260826072b762b05250a842a682a5647576a265a250a2a072
private theorem box30498_8_gram68_checked : box30498_8_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram68_run (by decide +kernel)

private def box30498_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram67_right.bind (run row30498Orientation.signs 32 0x1042405142a0215050a840a66052a0424051504142a04280549742a640a684a564754051541095b7549740a66475807387a265a2a08260826072b762405150a895b7549782a576a275a250a2a072))).map Grid.toRows)
private def box30498_8_gram69_run0 : Option (Grid 12) := box30498_8_gram69_run0Rows.map Grid.ofRows
private theorem box30498_8_gram69_run0_eq : (box30498_8_gram67_right.bind (run row30498Orientation.signs 32 0x1042405142a0215050a840a66052a0424051504142a04280549742a640a684a564754051541095b7549740a66475807387a265a2a08260826072b762405150a895b7549782a576a275a250a2a072)) = box30498_8_gram69_run0 := by decide +kernel

private def box30498_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram69_run0.bind (run row30498Orientation.signs 7 0x1042405142a0215050a840a66052))).map Grid.toRows)
private def box30498_8_gram69_run32 : Option (Grid 12) := box30498_8_gram69_run32Rows.map Grid.ofRows
private theorem box30498_8_gram69_run32_eq : (box30498_8_gram69_run0.bind (run row30498Orientation.signs 7 0x1042405142a0215050a840a66052)) = box30498_8_gram69_run32 := by decide +kernel

private theorem box30498_8_gram69_run : box30498_8_gram67_right.bind (run row30498Orientation.signs 39 0x1042405142a0215050a840a66052a0424051504142a04280549742a640a684a564754051541095b7549740a66475807387a265a2a08260826072b762405150a895b7549782a576a275a250a2a072) = box30498_8_gram69_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x1042405142a0215050a840a66052a0424051504142a04280549742a640a684a564754051541095b7549740a66475807387a265a2a08260826072b762405150a895b7549782a576a275a250a2a072 box30498_8_gram69_run0_eq (box30498_8_gram69_run32_eq)

def box30498_8_gram69 : Tree 12 := .close 39 0x1042405142a0215050a840a66052a0424051504142a04280549742a640a684a564754051541095b7549740a66475807387a265a2a08260826072b762405150a895b7549782a576a275a250a2a072
private theorem box30498_8_gram69_checked : box30498_8_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram69_run (by decide +kernel)

def box30498_8_gram67 : Tree 12 := .split 2 0x95b7b7a5 2 10 (-85784143489685) box30498_8_gram68 box30498_8_gram69
private theorem box30498_8_gram67_checked : box30498_8_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram67_run box30498_8_gram67_left_eq box30498_8_gram67_right_eq box30498_8_gram68_checked box30498_8_gram69_checked

private def box30498_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram66_right.bind (run row30498Orientation.signs 22 0xa042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2))).map Grid.toRows)
private def box30498_8_gram70_run0 : Option (Grid 12) := box30498_8_gram70_run0Rows.map Grid.ofRows
private theorem box30498_8_gram70_run0_eq : (box30498_8_gram66_right.bind (run row30498Orientation.signs 22 0xa042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2)) = box30498_8_gram70_run0 := by decide +kernel

private theorem box30498_8_gram70_run : box30498_8_gram66_right.bind (run row30498Orientation.signs 22 0xa042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2) = box30498_8_gram70_run0 :=
  box30498_8_gram70_run0_eq

def box30498_8_gram70 : Tree 12 := .close 22 0xa042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2
private theorem box30498_8_gram70_checked : box30498_8_gram70.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram70_run (by decide +kernel)

def box30498_8_gram66 : Tree 12 := .split 4 0xb762b2a576a2a072 5 10 (108048499550862) box30498_8_gram67 box30498_8_gram70
private theorem box30498_8_gram66_checked : box30498_8_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram66_run box30498_8_gram66_left_eq box30498_8_gram66_right_eq box30498_8_gram67_checked box30498_8_gram70_checked

private theorem box30498_8_gram71_run : box30498_8_gram65_right.bind (run row30498Orientation.signs 0 0x0) = box30498_8_gram65_right :=
  run_from_zero row30498Orientation.signs 0 box30498_8_gram65_right

private def box30498_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram65_right 0 0 5 10 (108048499550862) false).map Grid.toRows)
private def box30498_8_gram71_left : Option (Grid 12) := box30498_8_gram71_leftRows.map Grid.ofRows
private theorem box30498_8_gram71_left_eq : splitChild? row30498Orientation.signs box30498_8_gram65_right 0 0 5 10 (108048499550862) false = box30498_8_gram71_left := by decide +kernel

private def box30498_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram65_right 0 0 5 10 (108048499550862) true).map Grid.toRows)
private def box30498_8_gram71_right : Option (Grid 12) := box30498_8_gram71_rightRows.map Grid.ofRows
private theorem box30498_8_gram71_right_eq : splitChild? row30498Orientation.signs box30498_8_gram65_right 0 0 5 10 (108048499550862) true = box30498_8_gram71_right := by decide +kernel

private def box30498_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram71_left.bind (run row30498Orientation.signs 5 0xb76265a7b2a582a575a2))).map Grid.toRows)
private def box30498_8_gram72_run0 : Option (Grid 12) := box30498_8_gram72_run0Rows.map Grid.ofRows
private theorem box30498_8_gram72_run0_eq : (box30498_8_gram71_left.bind (run row30498Orientation.signs 5 0xb76265a7b2a582a575a2)) = box30498_8_gram72_run0 := by decide +kernel

private theorem box30498_8_gram72_run : box30498_8_gram71_left.bind (run row30498Orientation.signs 5 0xb76265a7b2a582a575a2) = box30498_8_gram72_run0 :=
  box30498_8_gram72_run0_eq

private def box30498_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram72_run0 0 0 2 10 (-74229032745759) false).map Grid.toRows)
private def box30498_8_gram72_left : Option (Grid 12) := box30498_8_gram72_leftRows.map Grid.ofRows
private theorem box30498_8_gram72_left_eq : splitChild? row30498Orientation.signs box30498_8_gram72_run0 0 0 2 10 (-74229032745759) false = box30498_8_gram72_left := by decide +kernel

private def box30498_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram72_run0 0 0 2 10 (-74229032745759) true).map Grid.toRows)
private def box30498_8_gram72_right : Option (Grid 12) := box30498_8_gram72_rightRows.map Grid.ofRows
private theorem box30498_8_gram72_right_eq : splitChild? row30498Orientation.signs box30498_8_gram72_run0 0 0 2 10 (-74229032745759) true = box30498_8_gram72_right := by decide +kernel

private def box30498_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram72_left.bind (run row30498Orientation.signs 32 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0428042a640a684a56475547171b054104051712040ba549792b69675b0a270a2a082ba62215095b7b49782a5b765b265807387a276a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_8_gram73_run0 : Option (Grid 12) := box30498_8_gram73_run0Rows.map Grid.ofRows
private theorem box30498_8_gram73_run0_eq : (box30498_8_gram72_left.bind (run row30498Orientation.signs 32 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0428042a640a684a56475547171b054104051712040ba549792b69675b0a270a2a082ba62215095b7b49782a5b765b265807387a276a275a265a250a2a082a072)) = box30498_8_gram73_run0 := by decide +kernel

private def box30498_8_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram73_run0.bind (run row30498Orientation.signs 24 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0))).map Grid.toRows)
private def box30498_8_gram73_run32 : Option (Grid 12) := box30498_8_gram73_run32Rows.map Grid.ofRows
private theorem box30498_8_gram73_run32_eq : (box30498_8_gram73_run0.bind (run row30498Orientation.signs 24 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0)) = box30498_8_gram73_run32 := by decide +kernel

private theorem box30498_8_gram73_run : box30498_8_gram72_left.bind (run row30498Orientation.signs 56 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0428042a640a684a56475547171b054104051712040ba549792b69675b0a270a2a082ba62215095b7b49782a5b765b265807387a276a275a265a250a2a082a072) = box30498_8_gram73_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0428042a640a684a56475547171b054104051712040ba549792b69675b0a270a2a082ba62215095b7b49782a5b765b265807387a276a275a265a250a2a082a072 box30498_8_gram73_run0_eq (box30498_8_gram73_run32_eq)

def box30498_8_gram73 : Tree 12 := .close 56 0x50a4547140515041712050a854977194978340829842a0424280215092ba9175927484a2a94242a042804082504184a0428042a640a684a56475547171b054104051712040ba549792b69675b0a270a2a082ba62215095b7b49782a5b765b265807387a276a275a265a250a2a082a072
private theorem box30498_8_gram73_checked : box30498_8_gram73.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram73_run (by decide +kernel)

private def box30498_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram72_right.bind (run row30498Orientation.signs 32 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120541092ba40ba549792b6807387a2b0a270a250a2a082b0524051215095b754b742a7b49782a5ba75a9759675b765b265807387a276a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_8_gram74_run0 : Option (Grid 12) := box30498_8_gram74_run0Rows.map Grid.ofRows
private theorem box30498_8_gram74_run0_eq : (box30498_8_gram72_right.bind (run row30498Orientation.signs 32 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120541092ba40ba549792b6807387a2b0a270a250a2a082b0524051215095b754b742a7b49782a5ba75a9759675b765b265807387a276a275a265a250a2a082a072)) = box30498_8_gram74_run0 := by decide +kernel

private def box30498_8_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram74_run0.bind (run row30498Orientation.signs 23 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120))).map Grid.toRows)
private def box30498_8_gram74_run32 : Option (Grid 12) := box30498_8_gram74_run32Rows.map Grid.ofRows
private theorem box30498_8_gram74_run32_eq : (box30498_8_gram74_run0.bind (run row30498Orientation.signs 23 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120)) = box30498_8_gram74_run32 := by decide +kernel

private theorem box30498_8_gram74_run : box30498_8_gram72_right.bind (run row30498Orientation.signs 55 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120541092ba40ba549792b6807387a2b0a270a250a2a082b0524051215095b754b742a7b49782a5ba75a9759675b765b265807387a276a275a265a250a2a082a072) = box30498_8_gram74_run32 :=
  run_from_eq row30498Orientation.signs 32 23 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120541092ba40ba549792b6807387a2b0a270a250a2a082b0524051215095b754b742a7b49782a5ba75a9759675b765b265807387a276a275a265a250a2a082a072 box30498_8_gram74_run0_eq (box30498_8_gram74_run32_eq)

def box30498_8_gram74 : Tree 12 := .close 55 0x76b5b7959574978374a254a29842428092ba42a5927484a254a2a94242a0428084a542a5a0825471405171b07120541092ba40ba549792b6807387a2b0a270a250a2a082b0524051215095b754b742a7b49782a5ba75a9759675b765b265807387a276a275a265a250a2a082a072
private theorem box30498_8_gram74_checked : box30498_8_gram74.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram74_run (by decide +kernel)

def box30498_8_gram72 : Tree 12 := .split 5 0xb76265a7b2a582a575a2 2 10 (-74229032745759) box30498_8_gram73 box30498_8_gram74
private theorem box30498_8_gram72_checked : box30498_8_gram72.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram72_run box30498_8_gram72_left_eq box30498_8_gram72_right_eq box30498_8_gram73_checked box30498_8_gram74_checked

private def box30498_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram71_right.bind (run row30498Orientation.signs 5 0x75a887a250a882a581a5))).map Grid.toRows)
private def box30498_8_gram75_run0 : Option (Grid 12) := box30498_8_gram75_run0Rows.map Grid.ofRows
private theorem box30498_8_gram75_run0_eq : (box30498_8_gram71_right.bind (run row30498Orientation.signs 5 0x75a887a250a882a581a5)) = box30498_8_gram75_run0 := by decide +kernel

private theorem box30498_8_gram75_run : box30498_8_gram71_right.bind (run row30498Orientation.signs 5 0x75a887a250a882a581a5) = box30498_8_gram75_run0 :=
  box30498_8_gram75_run0_eq

private def box30498_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram75_run0 0 0 2 10 (-74229032745759) false).map Grid.toRows)
private def box30498_8_gram75_left : Option (Grid 12) := box30498_8_gram75_leftRows.map Grid.ofRows
private theorem box30498_8_gram75_left_eq : splitChild? row30498Orientation.signs box30498_8_gram75_run0 0 0 2 10 (-74229032745759) false = box30498_8_gram75_left := by decide +kernel

private def box30498_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram75_run0 0 0 2 10 (-74229032745759) true).map Grid.toRows)
private def box30498_8_gram75_right : Option (Grid 12) := box30498_8_gram75_rightRows.map Grid.ofRows
private theorem box30498_8_gram75_right_eq : splitChild? row30498Orientation.signs box30498_8_gram75_run0 0 0 2 10 (-74229032745759) true = box30498_8_gram75_right := by decide +kernel

private def box30498_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram75_left.bind (run row30498Orientation.signs 32 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471405171b07120541092ba40ba95b7b49792b6807387a254a2b0a270a2a082ba62b762b052405150a854a742a6b2a582a5a9759675647576a275a265a250a2a072))).map Grid.toRows)
private def box30498_8_gram76_run0 : Option (Grid 12) := box30498_8_gram76_run0Rows.map Grid.ofRows
private theorem box30498_8_gram76_run0_eq : (box30498_8_gram75_left.bind (run row30498Orientation.signs 32 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471405171b07120541092ba40ba95b7b49792b6807387a254a2b0a270a2a082ba62b762b052405150a854a742a6b2a582a5a9759675647576a275a265a250a2a072)) = box30498_8_gram76_run0 := by decide +kernel

private def box30498_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram76_run0.bind (run row30498Orientation.signs 32 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471))).map Grid.toRows)
private def box30498_8_gram76_run32 : Option (Grid 12) := box30498_8_gram76_run32Rows.map Grid.ofRows
private theorem box30498_8_gram76_run32_eq : (box30498_8_gram76_run0.bind (run row30498Orientation.signs 32 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471)) = box30498_8_gram76_run32 := by decide +kernel

private def box30498_8_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram76_run32.bind (run row30498Orientation.signs 15 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051))).map Grid.toRows)
private def box30498_8_gram76_run64 : Option (Grid 12) := box30498_8_gram76_run64Rows.map Grid.ofRows
private theorem box30498_8_gram76_run64_eq : (box30498_8_gram76_run32.bind (run row30498Orientation.signs 15 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051)) = box30498_8_gram76_run64 := by decide +kernel

private theorem box30498_8_gram76_run : box30498_8_gram75_left.bind (run row30498Orientation.signs 79 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471405171b07120541092ba40ba95b7b49792b6807387a254a2b0a270a2a082ba62b762b052405150a854a742a6b2a582a5a9759675647576a275a265a250a2a072) = box30498_8_gram76_run64 :=
  run_from_eq row30498Orientation.signs 32 47 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471405171b07120541092ba40ba95b7b49792b6807387a254a2b0a270a2a082ba62b762b052405150a854a742a6b2a582a5a9759675647576a275a265a250a2a072 box30498_8_gram76_run0_eq (run_from_eq row30498Orientation.signs 32 15 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471 box30498_8_gram76_run32_eq (box30498_8_gram76_run64_eq))

def box30498_8_gram76 : Tree 12 := .close 79 0x541050a854b7b49740a6b795b47560a49574978374a240a29842a0424051504184a042a0541092ba50a840a6927484a26052a942a0424051504164a0428040a684a554a25471405171b064a06480549742a640a684a56475b17560725471405171b07120541092ba40ba95b7b49792b6807387a254a2b0a270a2a082ba62b762b052405150a854a742a6b2a582a5a9759675647576a275a265a250a2a072
private theorem box30498_8_gram76_checked : box30498_8_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram75_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram76_run (by decide +kernel)

private def box30498_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram75_right.bind (run row30498Orientation.signs 30 0x405153a85497a375b0a2b05253a895b7ba75a37550a2a0826072b762712053a82185a375b265807387a265a270a2a08253a865a742a782a576a275a2))).map Grid.toRows)
private def box30498_8_gram77_run0 : Option (Grid 12) := box30498_8_gram77_run0Rows.map Grid.ofRows
private theorem box30498_8_gram77_run0_eq : (box30498_8_gram75_right.bind (run row30498Orientation.signs 30 0x405153a85497a375b0a2b05253a895b7ba75a37550a2a0826072b762712053a82185a375b265807387a265a270a2a08253a865a742a782a576a275a2)) = box30498_8_gram77_run0 := by decide +kernel

private theorem box30498_8_gram77_run : box30498_8_gram75_right.bind (run row30498Orientation.signs 30 0x405153a85497a375b0a2b05253a895b7ba75a37550a2a0826072b762712053a82185a375b265807387a265a270a2a08253a865a742a782a576a275a2) = box30498_8_gram77_run0 :=
  box30498_8_gram77_run0_eq

private def box30498_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram77_run0 0 0 5 10 (112300762635917) false).map Grid.toRows)
private def box30498_8_gram77_left : Option (Grid 12) := box30498_8_gram77_leftRows.map Grid.ofRows
private theorem box30498_8_gram77_left_eq : splitChild? row30498Orientation.signs box30498_8_gram77_run0 0 0 5 10 (112300762635917) false = box30498_8_gram77_left := by decide +kernel

private def box30498_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram77_run0 0 0 5 10 (112300762635917) true).map Grid.toRows)
private def box30498_8_gram77_right : Option (Grid 12) := box30498_8_gram77_rightRows.map Grid.ofRows
private theorem box30498_8_gram77_right_eq : splitChild? row30498Orientation.signs box30498_8_gram77_run0 0 0 5 10 (112300762635917) true = box30498_8_gram77_right := by decide +kernel

private def box30498_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram77_left.bind (run row30498Orientation.signs 32 0x50a440a2a082a04254714051504142807120549742a640a684a5218564758073975350a2a0825471405171b0541040ba53a895b754b7b49787a582a5a375b76575a265a250a2))).map Grid.toRows)
private def box30498_8_gram78_run0 : Option (Grid 12) := box30498_8_gram78_run0Rows.map Grid.ofRows
private theorem box30498_8_gram78_run0_eq : (box30498_8_gram77_left.bind (run row30498Orientation.signs 32 0x50a440a2a082a04254714051504142807120549742a640a684a5218564758073975350a2a0825471405171b0541040ba53a895b754b7b49787a582a5a375b76575a265a250a2)) = box30498_8_gram78_run0 := by decide +kernel

private def box30498_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram78_run0.bind (run row30498Orientation.signs 3 0x50a440a2a082))).map Grid.toRows)
private def box30498_8_gram78_run32 : Option (Grid 12) := box30498_8_gram78_run32Rows.map Grid.ofRows
private theorem box30498_8_gram78_run32_eq : (box30498_8_gram78_run0.bind (run row30498Orientation.signs 3 0x50a440a2a082)) = box30498_8_gram78_run32 := by decide +kernel

private theorem box30498_8_gram78_run : box30498_8_gram77_left.bind (run row30498Orientation.signs 35 0x50a440a2a082a04254714051504142807120549742a640a684a5218564758073975350a2a0825471405171b0541040ba53a895b754b7b49787a582a5a375b76575a265a250a2) = box30498_8_gram78_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x50a440a2a082a04254714051504142807120549742a640a684a5218564758073975350a2a0825471405171b0541040ba53a895b754b7b49787a582a5a375b76575a265a250a2 box30498_8_gram78_run0_eq (box30498_8_gram78_run32_eq)

def box30498_8_gram78 : Tree 12 := .close 35 0x50a440a2a082a04254714051504142807120549742a640a684a5218564758073975350a2a0825471405171b0541040ba53a895b754b7b49787a582a5a375b76575a265a250a2
private theorem box30498_8_gram78_checked : box30498_8_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram77_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram78_run (by decide +kernel)

private def box30498_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram77_right.bind (run row30498Orientation.signs 32 0x541050a8549740a660a4975340a2a082a0424051504142a0428053a895b7549742a640a684a56475a3758073975350a2a0825471405171b0541053a895b754a740a6b7a587a582a56475a375b76575a265a254a250a2))).map Grid.toRows)
private def box30498_8_gram79_run0 : Option (Grid 12) := box30498_8_gram79_run0Rows.map Grid.ofRows
private theorem box30498_8_gram79_run0_eq : (box30498_8_gram77_right.bind (run row30498Orientation.signs 32 0x541050a8549740a660a4975340a2a082a0424051504142a0428053a895b7549742a640a684a56475a3758073975350a2a0825471405171b0541053a895b754a740a6b7a587a582a56475a375b76575a265a254a250a2)) = box30498_8_gram79_run0 := by decide +kernel

private def box30498_8_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram79_run0.bind (run row30498Orientation.signs 11 0x541050a8549740a660a4975340a2a082a04240515041))).map Grid.toRows)
private def box30498_8_gram79_run32 : Option (Grid 12) := box30498_8_gram79_run32Rows.map Grid.ofRows
private theorem box30498_8_gram79_run32_eq : (box30498_8_gram79_run0.bind (run row30498Orientation.signs 11 0x541050a8549740a660a4975340a2a082a04240515041)) = box30498_8_gram79_run32 := by decide +kernel

private theorem box30498_8_gram79_run : box30498_8_gram77_right.bind (run row30498Orientation.signs 43 0x541050a8549740a660a4975340a2a082a0424051504142a0428053a895b7549742a640a684a56475a3758073975350a2a0825471405171b0541053a895b754a740a6b7a587a582a56475a375b76575a265a254a250a2) = box30498_8_gram79_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x541050a8549740a660a4975340a2a082a0424051504142a0428053a895b7549742a640a684a56475a3758073975350a2a0825471405171b0541053a895b754a740a6b7a587a582a56475a375b76575a265a254a250a2 box30498_8_gram79_run0_eq (box30498_8_gram79_run32_eq)

def box30498_8_gram79 : Tree 12 := .close 43 0x541050a8549740a660a4975340a2a082a0424051504142a0428053a895b7549742a640a684a56475a3758073975350a2a0825471405171b0541053a895b754a740a6b7a587a582a56475a375b76575a265a254a250a2
private theorem box30498_8_gram79_checked : box30498_8_gram79.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram79_run (by decide +kernel)

def box30498_8_gram77 : Tree 12 := .split 30 0x405153a85497a375b0a2b05253a895b7ba75a37550a2a0826072b762712053a82185a375b265807387a265a270a2a08253a865a742a782a576a275a2 5 10 (112300762635917) box30498_8_gram78 box30498_8_gram79
private theorem box30498_8_gram77_checked : box30498_8_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram77_run box30498_8_gram77_left_eq box30498_8_gram77_right_eq box30498_8_gram78_checked box30498_8_gram79_checked

def box30498_8_gram75 : Tree 12 := .split 5 0x75a887a250a882a581a5 2 10 (-74229032745759) box30498_8_gram76 box30498_8_gram77
private theorem box30498_8_gram75_checked : box30498_8_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram75_run box30498_8_gram75_left_eq box30498_8_gram75_right_eq box30498_8_gram76_checked box30498_8_gram77_checked

def box30498_8_gram71 : Tree 12 := .split 0 0x0 5 10 (108048499550862) box30498_8_gram72 box30498_8_gram75
private theorem box30498_8_gram71_checked : box30498_8_gram71.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram71_run box30498_8_gram71_left_eq box30498_8_gram71_right_eq box30498_8_gram72_checked box30498_8_gram75_checked

def box30498_8_gram65 : Tree 12 := .split 0 0x0 2 10 (-80006588117722) box30498_8_gram66 box30498_8_gram71
private theorem box30498_8_gram65_checked : box30498_8_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram65_run box30498_8_gram65_left_eq box30498_8_gram65_right_eq box30498_8_gram66_checked box30498_8_gram71_checked

private def box30498_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram64_right.bind (run row30498Orientation.signs 12 0x42a66480b49784a5b762405153a854a7b8a5b2a5a37550a2))).map Grid.toRows)
private def box30498_8_gram80_run0 : Option (Grid 12) := box30498_8_gram80_run0Rows.map Grid.ofRows
private theorem box30498_8_gram80_run0_eq : (box30498_8_gram64_right.bind (run row30498Orientation.signs 12 0x42a66480b49784a5b762405153a854a7b8a5b2a5a37550a2)) = box30498_8_gram80_run0 := by decide +kernel

private theorem box30498_8_gram80_run : box30498_8_gram64_right.bind (run row30498Orientation.signs 12 0x42a66480b49784a5b762405153a854a7b8a5b2a5a37550a2) = box30498_8_gram80_run0 :=
  box30498_8_gram80_run0_eq

private def box30498_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram80_run0 0 0 2 10 (-80006588117722) false).map Grid.toRows)
private def box30498_8_gram80_left : Option (Grid 12) := box30498_8_gram80_leftRows.map Grid.ofRows
private theorem box30498_8_gram80_left_eq : splitChild? row30498Orientation.signs box30498_8_gram80_run0 0 0 2 10 (-80006588117722) false = box30498_8_gram80_left := by decide +kernel

private def box30498_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram80_run0 0 0 2 10 (-80006588117722) true).map Grid.toRows)
private def box30498_8_gram80_right : Option (Grid 12) := box30498_8_gram80_rightRows.map Grid.ofRows
private theorem box30498_8_gram80_right_eq : splitChild? row30498Orientation.signs box30498_8_gram80_run0 0 0 2 10 (-80006588117722) true = box30498_8_gram80_right := by decide +kernel

private def box30498_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram80_left.bind (run row30498Orientation.signs 12 0xb074b762b0524051504140bab2a554a2b0a250a2a072ba52))).map Grid.toRows)
private def box30498_8_gram81_run0 : Option (Grid 12) := box30498_8_gram81_run0Rows.map Grid.ofRows
private theorem box30498_8_gram81_run0_eq : (box30498_8_gram80_left.bind (run row30498Orientation.signs 12 0xb074b762b0524051504140bab2a554a2b0a250a2a072ba52)) = box30498_8_gram81_run0 := by decide +kernel

private theorem box30498_8_gram81_run : box30498_8_gram80_left.bind (run row30498Orientation.signs 12 0xb074b762b0524051504140bab2a554a2b0a250a2a072ba52) = box30498_8_gram81_run0 :=
  box30498_8_gram81_run0_eq

def box30498_8_gram81 : Tree 12 := .close 12 0xb074b762b0524051504140bab2a554a2b0a250a2a072ba52
private theorem box30498_8_gram81_checked : box30498_8_gram81.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram81_run (by decide +kernel)

private def box30498_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram80_right.bind (run row30498Orientation.signs 32 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480b860541042a640a684a5807387a2b0a2a082608240516480541040ba54a782b56082b0524051b86075ba50a8b3a782b58073b8a287a265a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_8_gram82_run0 : Option (Grid 12) := box30498_8_gram82_run0Rows.map Grid.ofRows
private theorem box30498_8_gram82_run0_eq : (box30498_8_gram80_right.bind (run row30498Orientation.signs 32 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480b860541042a640a684a5807387a2b0a2a082608240516480541040ba54a782b56082b0524051b86075ba50a8b3a782b58073b8a287a265a2b0a250a2a072ba62)) = box30498_8_gram82_run0 := by decide +kernel

private def box30498_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram82_run0.bind (run row30498Orientation.signs 32 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480))).map Grid.toRows)
private def box30498_8_gram82_run32 : Option (Grid 12) := box30498_8_gram82_run32Rows.map Grid.ofRows
private theorem box30498_8_gram82_run32_eq : (box30498_8_gram82_run0.bind (run row30498Orientation.signs 32 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480)) = box30498_8_gram82_run32 := by decide +kernel

private def box30498_8_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram82_run32.bind (run row30498Orientation.signs 32 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052))).map Grid.toRows)
private def box30498_8_gram82_run64 : Option (Grid 12) := box30498_8_gram82_run64Rows.map Grid.ofRows
private theorem box30498_8_gram82_run64_eq : (box30498_8_gram82_run32.bind (run row30498Orientation.signs 32 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052)) = box30498_8_gram82_run64 := by decide +kernel

private def box30498_8_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram82_run64.bind (run row30498Orientation.signs 6 0x705375427042504242514051))).map Grid.toRows)
private def box30498_8_gram82_run96 : Option (Grid 12) := box30498_8_gram82_run96Rows.map Grid.ofRows
private theorem box30498_8_gram82_run96_eq : (box30498_8_gram82_run64.bind (run row30498Orientation.signs 6 0x705375427042504242514051)) = box30498_8_gram82_run96 := by decide +kernel

private theorem box30498_8_gram82_run : box30498_8_gram80_right.bind (run row30498Orientation.signs 102 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480b860541042a640a684a5807387a2b0a2a082608240516480541040ba54a782b56082b0524051b86075ba50a8b3a782b58073b8a287a265a2b0a250a2a072ba62) = box30498_8_gram82_run96 :=
  run_from_eq row30498Orientation.signs 32 70 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480b860541042a640a684a5807387a2b0a2a082608240516480541040ba54a782b56082b0524051b86075ba50a8b3a782b58073b8a287a265a2b0a250a2a072ba62 box30498_8_gram82_run0_eq (run_from_eq row30498Orientation.signs 32 38 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480 box30498_8_gram82_run32_eq (run_from_eq row30498Orientation.signs 32 6 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052 box30498_8_gram82_run64_eq (box30498_8_gram82_run96_eq)))

def box30498_8_gram82 : Tree 12 := .close 102 0x705375427042504242514051215053407420541043b950a840a64375807387a260527542a04240515041b4a064a042a0541050a840a682b56052a04250414280b86040a682b5807387a2b052a05260525041b8a084a064a040a682b5b05260524051504164a06480b86040a6807387a254a2a0826082b05240515041648042a640a682b584a584a254a26480b860541042a640a684a5807387a2b0a2a082608240516480541040ba54a782b56082b0524051b86075ba50a8b3a782b58073b8a287a265a2b0a250a2a072ba62
private theorem box30498_8_gram82_checked : box30498_8_gram82.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram82_run (by decide +kernel)

def box30498_8_gram80 : Tree 12 := .split 12 0x42a66480b49784a5b762405153a854a7b8a5b2a5a37550a2 2 10 (-80006588117722) box30498_8_gram81 box30498_8_gram82
private theorem box30498_8_gram80_checked : box30498_8_gram80.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram80_run box30498_8_gram80_left_eq box30498_8_gram80_right_eq box30498_8_gram81_checked box30498_8_gram82_checked

def box30498_8_gram64 : Tree 12 := .split 5 0xa072876270a676a2a072 5 10 (116553025720973) box30498_8_gram65 box30498_8_gram80
private theorem box30498_8_gram64_checked : box30498_8_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram64_run box30498_8_gram64_left_eq box30498_8_gram64_right_eq box30498_8_gram65_checked box30498_8_gram80_checked

def box30498_8_gram62 : Tree 12 := .split 1 0xb7a5 2 10 (-91561698861648) box30498_8_gram63 box30498_8_gram64
private theorem box30498_8_gram62_checked : box30498_8_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram61_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram62_run box30498_8_gram62_left_eq box30498_8_gram62_right_eq box30498_8_gram63_checked box30498_8_gram64_checked

private def box30498_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram61_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_8_gram83_run0 : Option (Grid 12) := box30498_8_gram83_run0Rows.map Grid.ofRows
private theorem box30498_8_gram83_run0_eq : (box30498_8_gram61_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_8_gram83_run0 := by decide +kernel

private theorem box30498_8_gram83_run : box30498_8_gram61_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_8_gram83_run0 :=
  box30498_8_gram83_run0_eq

def box30498_8_gram83 : Tree 12 := .close 1 0xb2a5
private theorem box30498_8_gram83_checked : box30498_8_gram83.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram83_run (by decide +kernel)

def box30498_8_gram61 : Tree 12 := .split 2 0x32a7a082 5 10 (133562078061194) box30498_8_gram62 box30498_8_gram83
private theorem box30498_8_gram61_checked : box30498_8_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram61_run box30498_8_gram61_left_eq box30498_8_gram61_right_eq box30498_8_gram62_checked box30498_8_gram83_checked

private def box30498_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram60_right.bind (run row30498Orientation.signs 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_8_gram84_run0 : Option (Grid 12) := box30498_8_gram84_run0Rows.map Grid.ofRows
private theorem box30498_8_gram84_run0_eq : (box30498_8_gram60_right.bind (run row30498Orientation.signs 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_8_gram84_run0 := by decide +kernel

private theorem box30498_8_gram84_run : box30498_8_gram60_right.bind (run row30498Orientation.signs 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_8_gram84_run0 :=
  box30498_8_gram84_run0_eq

private def box30498_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram84_run0 0 0 5 10 (133001552294238) false).map Grid.toRows)
private def box30498_8_gram84_left : Option (Grid 12) := box30498_8_gram84_leftRows.map Grid.ofRows
private theorem box30498_8_gram84_left_eq : splitChild? row30498Orientation.signs box30498_8_gram84_run0 0 0 5 10 (133001552294238) false = box30498_8_gram84_left := by decide +kernel

private def box30498_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram84_run0 0 0 5 10 (133001552294238) true).map Grid.toRows)
private def box30498_8_gram84_right : Option (Grid 12) := box30498_8_gram84_rightRows.map Grid.ofRows
private theorem box30498_8_gram84_right_eq : splitChild? row30498Orientation.signs box30498_8_gram84_run0 0 0 5 10 (133001552294238) true = box30498_8_gram84_right := by decide +kernel

private def box30498_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram84_left.bind (run row30498Orientation.signs 22 0xa27676a2a082b762b052a276b26576a265a250a2a27676a2a27676a2a27676a2a27676a2a27676a2a27676a2))).map Grid.toRows)
private def box30498_8_gram85_run0 : Option (Grid 12) := box30498_8_gram85_run0Rows.map Grid.ofRows
private theorem box30498_8_gram85_run0_eq : (box30498_8_gram84_left.bind (run row30498Orientation.signs 22 0xa27676a2a082b762b052a276b26576a265a250a2a27676a2a27676a2a27676a2a27676a2a27676a2a27676a2)) = box30498_8_gram85_run0 := by decide +kernel

private theorem box30498_8_gram85_run : box30498_8_gram84_left.bind (run row30498Orientation.signs 22 0xa27676a2a082b762b052a276b26576a265a250a2a27676a2a27676a2a27676a2a27676a2a27676a2a27676a2) = box30498_8_gram85_run0 :=
  box30498_8_gram85_run0_eq

private def box30498_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram85_run0 0 0 5 10 (116272762837495) false).map Grid.toRows)
private def box30498_8_gram85_left : Option (Grid 12) := box30498_8_gram85_leftRows.map Grid.ofRows
private theorem box30498_8_gram85_left_eq : splitChild? row30498Orientation.signs box30498_8_gram85_run0 0 0 5 10 (116272762837495) false = box30498_8_gram85_left := by decide +kernel

private def box30498_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram85_run0 0 0 5 10 (116272762837495) true).map Grid.toRows)
private def box30498_8_gram85_right : Option (Grid 12) := box30498_8_gram85_rightRows.map Grid.ofRows
private theorem box30498_8_gram85_right_eq : splitChild? row30498Orientation.signs box30498_8_gram85_run0 0 0 5 10 (116272762837495) true = box30498_8_gram85_right := by decide +kernel

private def box30498_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram85_left.bind (run row30498Orientation.signs 32 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0215092ba50a8549791758073b0a270a250a2a082ba6271b0712095b7b49792b69675b765b265807387a265a2b0a270a2a082215065a782a5ba75a97575a250a2))).map Grid.toRows)
private def box30498_8_gram86_run0 : Option (Grid 12) := box30498_8_gram86_run0Rows.map Grid.ofRows
private theorem box30498_8_gram86_run0_eq : (box30498_8_gram85_left.bind (run row30498Orientation.signs 32 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0215092ba50a8549791758073b0a270a250a2a082ba6271b0712095b7b49792b69675b765b265807387a265a2b0a270a2a082215065a782a5ba75a97575a250a2)) = box30498_8_gram86_run0 := by decide +kernel

private def box30498_8_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram86_run0.bind (run row30498Orientation.signs 32 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0))).map Grid.toRows)
private def box30498_8_gram86_run32 : Option (Grid 12) := box30498_8_gram86_run32Rows.map Grid.ofRows
private theorem box30498_8_gram86_run32_eq : (box30498_8_gram86_run0.bind (run row30498Orientation.signs 32 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0)) = box30498_8_gram86_run32 := by decide +kernel

private def box30498_8_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram86_run32.bind (run row30498Orientation.signs 32 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274))).map Grid.toRows)
private def box30498_8_gram86_run64 : Option (Grid 12) := box30498_8_gram86_run64Rows.map Grid.ofRows
private theorem box30498_8_gram86_run64_eq : (box30498_8_gram86_run32.bind (run row30498Orientation.signs 32 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274)) = box30498_8_gram86_run64 := by decide +kernel

private def box30498_8_gram86_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram86_run64.bind (run row30498Orientation.signs 5 0x504140ba50a8ba97b497))).map Grid.toRows)
private def box30498_8_gram86_run96 : Option (Grid 12) := box30498_8_gram86_run96Rows.map Grid.ofRows
private theorem box30498_8_gram86_run96_eq : (box30498_8_gram86_run64.bind (run row30498Orientation.signs 5 0x504140ba50a8ba97b497)) = box30498_8_gram86_run96 := by decide +kernel

private theorem box30498_8_gram86_run : box30498_8_gram85_left.bind (run row30498Orientation.signs 101 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0215092ba50a8549791758073b0a270a250a2a082ba6271b0712095b7b49792b69675b765b265807387a265a2b0a270a2a082215065a782a5ba75a97575a250a2) = box30498_8_gram86_run96 :=
  run_from_eq row30498Orientation.signs 32 69 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0215092ba50a8549791758073b0a270a250a2a082ba6271b0712095b7b49792b69675b765b265807387a265a2b0a270a2a082215065a782a5ba75a97575a250a2 box30498_8_gram86_run0_eq (run_from_eq row30498Orientation.signs 32 37 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0 box30498_8_gram86_run32_eq (run_from_eq row30498Orientation.signs 32 5 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274 box30498_8_gram86_run64_eq (box30498_8_gram86_run96_eq)))

def box30498_8_gram86 : Tree 12 := .close 101 0x504140ba50a8ba97b4975497b065b0a49783807370a2a082a9429842a04240515041428092ba50a895b7b497549792749783807384a270a2a0824082a94298424051428092ba50a89274807384a270a2a082a9424051428050a8807384a270a2a0824051428050a884a5807370a2a0825471405171205410421040ba50a87194807370a2a082405171b0215092ba50a8549791758073b0a270a250a2a082ba6271b0712095b7b49792b69675b765b265807387a265a2b0a270a2a082215065a782a5ba75a97575a250a2
private theorem box30498_8_gram86_checked : box30498_8_gram86.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram85_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram86_run (by decide +kernel)

private def box30498_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram85_right.bind (run row30498Orientation.signs 22 0xa24042a640a6a0b464a0643040ba63a7b49743a5b762ba52b052405153a850a8b2a5a37554a2b0a250a2ba52))).map Grid.toRows)
private def box30498_8_gram87_run0 : Option (Grid 12) := box30498_8_gram87_run0Rows.map Grid.ofRows
private theorem box30498_8_gram87_run0_eq : (box30498_8_gram85_right.bind (run row30498Orientation.signs 22 0xa24042a640a6a0b464a0643040ba63a7b49743a5b762ba52b052405153a850a8b2a5a37554a2b0a250a2ba52)) = box30498_8_gram87_run0 := by decide +kernel

private theorem box30498_8_gram87_run : box30498_8_gram85_right.bind (run row30498Orientation.signs 22 0xa24042a640a6a0b464a0643040ba63a7b49743a5b762ba52b052405153a850a8b2a5a37554a2b0a250a2ba52) = box30498_8_gram87_run0 :=
  box30498_8_gram87_run0_eq

def box30498_8_gram87 : Tree 12 := .close 22 0xa24042a640a6a0b464a0643040ba63a7b49743a5b762ba52b052405153a850a8b2a5a37554a2b0a250a2ba52
private theorem box30498_8_gram87_checked : box30498_8_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram85_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram87_run (by decide +kernel)

def box30498_8_gram85 : Tree 12 := .split 22 0xa27676a2a082b762b052a276b26576a265a250a2a27676a2a27676a2a27676a2a27676a2a27676a2a27676a2 5 10 (116272762837495) box30498_8_gram86 box30498_8_gram87
private theorem box30498_8_gram85_checked : box30498_8_gram85.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram85_run box30498_8_gram85_left_eq box30498_8_gram85_right_eq box30498_8_gram86_checked box30498_8_gram87_checked

private def box30498_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram84_right.bind (run row30498Orientation.signs 1 0xba52))).map Grid.toRows)
private def box30498_8_gram88_run0 : Option (Grid 12) := box30498_8_gram88_run0Rows.map Grid.ofRows
private theorem box30498_8_gram88_run0_eq : (box30498_8_gram84_right.bind (run row30498Orientation.signs 1 0xba52)) = box30498_8_gram88_run0 := by decide +kernel

private theorem box30498_8_gram88_run : box30498_8_gram84_right.bind (run row30498Orientation.signs 1 0xba52) = box30498_8_gram88_run0 :=
  box30498_8_gram88_run0_eq

def box30498_8_gram88 : Tree 12 := .close 1 0xba52
private theorem box30498_8_gram88_checked : box30498_8_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram88_run (by decide +kernel)

def box30498_8_gram84 : Tree 12 := .split 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (133001552294238) box30498_8_gram85 box30498_8_gram88
private theorem box30498_8_gram84_checked : box30498_8_gram84.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram84_run box30498_8_gram84_left_eq box30498_8_gram84_right_eq box30498_8_gram85_checked box30498_8_gram88_checked

def box30498_8_gram60 : Tree 12 := .split 1 0xa375 2 10 (-68451477373796) box30498_8_gram61 box30498_8_gram84
theorem box30498_8_gram60_checked : box30498_8_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram60_run box30498_8_gram60_left_eq box30498_8_gram60_right_eq box30498_8_gram61_checked box30498_8_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
