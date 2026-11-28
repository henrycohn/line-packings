module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram442_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram443_run0 : Option (Grid 11) := box17503_10_gram443_run0Rows.map Grid.ofRows
private theorem box17503_10_gram443_run0_eq : (box17503_10_gram442_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram443_run0 := by decide +kernel

private theorem box17503_10_gram443_run : box17503_10_gram442_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram443_run0 :=
  box17503_10_gram443_run0_eq

private def box17503_10_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram443_run0 0 0 1 10 (73693011649733) false).map Grid.toRows)
private def box17503_10_gram443_left : Option (Grid 11) := box17503_10_gram443_leftRows.map Grid.ofRows
private theorem box17503_10_gram443_left_eq : splitChild? row17503Orientation.signs box17503_10_gram443_run0 0 0 1 10 (73693011649733) false = box17503_10_gram443_left := by decide +kernel

private def box17503_10_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram443_run0 0 0 1 10 (73693011649733) true).map Grid.toRows)
private def box17503_10_gram443_right : Option (Grid 11) := box17503_10_gram443_rightRows.map Grid.ofRows
private theorem box17503_10_gram443_right_eq : splitChild? row17503Orientation.signs box17503_10_gram443_run0 0 0 1 10 (73693011649733) true = box17503_10_gram443_right := by decide +kernel

private theorem box17503_10_gram444_run : box17503_10_gram443_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram443_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram443_left

private def box17503_10_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram443_left 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram444_left : Option (Grid 11) := box17503_10_gram444_leftRows.map Grid.ofRows
private theorem box17503_10_gram444_left_eq : splitChild? row17503Orientation.signs box17503_10_gram443_left 0 0 8 10 (-73693011649734) false = box17503_10_gram444_left := by decide +kernel

private def box17503_10_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram443_left 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram444_right : Option (Grid 11) := box17503_10_gram444_rightRows.map Grid.ofRows
private theorem box17503_10_gram444_right_eq : splitChild? row17503Orientation.signs box17503_10_gram443_left 0 0 8 10 (-73693011649734) true = box17503_10_gram444_right := by decide +kernel

private theorem box17503_10_gram445_run : box17503_10_gram444_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram444_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram444_left

private def box17503_10_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram444_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram445_left : Option (Grid 11) := box17503_10_gram445_leftRows.map Grid.ofRows
private theorem box17503_10_gram445_left_eq : splitChild? row17503Orientation.signs box17503_10_gram444_left 0 0 1 8 (126034387028458) false = box17503_10_gram445_left := by decide +kernel

private def box17503_10_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram444_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram445_right : Option (Grid 11) := box17503_10_gram445_rightRows.map Grid.ofRows
private theorem box17503_10_gram445_right_eq : splitChild? row17503Orientation.signs box17503_10_gram444_left 0 0 1 8 (126034387028458) true = box17503_10_gram445_right := by decide +kernel

private def box17503_10_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram445_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram446_run0 : Option (Grid 11) := box17503_10_gram446_run0Rows.map Grid.ofRows
private theorem box17503_10_gram446_run0_eq : (box17503_10_gram445_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram446_run0 := by decide +kernel

private theorem box17503_10_gram446_run : box17503_10_gram445_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram446_run0 :=
  box17503_10_gram446_run0_eq

def box17503_10_gram446 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram446_checked : box17503_10_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram446_run (by decide +kernel)

private def box17503_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram445_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_10_gram447_run0 : Option (Grid 11) := box17503_10_gram447_run0Rows.map Grid.ofRows
private theorem box17503_10_gram447_run0_eq : (box17503_10_gram445_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_10_gram447_run0 := by decide +kernel

private theorem box17503_10_gram447_run : box17503_10_gram445_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_10_gram447_run0 :=
  box17503_10_gram447_run0_eq

def box17503_10_gram447 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_10_gram447_checked : box17503_10_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram445_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram447_run (by decide +kernel)

def box17503_10_gram445 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram446 box17503_10_gram447
private theorem box17503_10_gram445_checked : box17503_10_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram444_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram445_run box17503_10_gram445_left_eq box17503_10_gram445_right_eq box17503_10_gram446_checked box17503_10_gram447_checked

private def box17503_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram444_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram448_run0 : Option (Grid 11) := box17503_10_gram448_run0Rows.map Grid.ofRows
private theorem box17503_10_gram448_run0_eq : (box17503_10_gram444_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram448_run0 := by decide +kernel

private theorem box17503_10_gram448_run : box17503_10_gram444_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram448_run0 :=
  box17503_10_gram448_run0_eq

def box17503_10_gram448 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram448_checked : box17503_10_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram444_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram448_run (by decide +kernel)

def box17503_10_gram444 : Tree 11 := .split 0 0x0 8 10 (-73693011649734) box17503_10_gram445 box17503_10_gram448
private theorem box17503_10_gram444_checked : box17503_10_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram443_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram444_run box17503_10_gram444_left_eq box17503_10_gram444_right_eq box17503_10_gram445_checked box17503_10_gram448_checked

private def box17503_10_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram443_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_10_gram449_run0 : Option (Grid 11) := box17503_10_gram449_run0Rows.map Grid.ofRows
private theorem box17503_10_gram449_run0_eq : (box17503_10_gram443_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_10_gram449_run0 := by decide +kernel

private theorem box17503_10_gram449_run : box17503_10_gram443_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_10_gram449_run0 :=
  box17503_10_gram449_run0_eq

private def box17503_10_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram449_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram449_left : Option (Grid 11) := box17503_10_gram449_leftRows.map Grid.ofRows
private theorem box17503_10_gram449_left_eq : splitChild? row17503Orientation.signs box17503_10_gram449_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram449_left := by decide +kernel

private def box17503_10_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram449_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram449_right : Option (Grid 11) := box17503_10_gram449_rightRows.map Grid.ofRows
private theorem box17503_10_gram449_right_eq : splitChild? row17503Orientation.signs box17503_10_gram449_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram449_right := by decide +kernel

private def box17503_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram449_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_10_gram450_run0 : Option (Grid 11) := box17503_10_gram450_run0Rows.map Grid.ofRows
private theorem box17503_10_gram450_run0_eq : (box17503_10_gram449_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_10_gram450_run0 := by decide +kernel

private theorem box17503_10_gram450_run : box17503_10_gram449_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_10_gram450_run0 :=
  box17503_10_gram450_run0_eq

private def box17503_10_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram450_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram450_left : Option (Grid 11) := box17503_10_gram450_leftRows.map Grid.ofRows
private theorem box17503_10_gram450_left_eq : splitChild? row17503Orientation.signs box17503_10_gram450_run0 0 0 1 8 (126034387028458) false = box17503_10_gram450_left := by decide +kernel

private def box17503_10_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram450_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram450_right : Option (Grid 11) := box17503_10_gram450_rightRows.map Grid.ofRows
private theorem box17503_10_gram450_right_eq : splitChild? row17503Orientation.signs box17503_10_gram450_run0 0 0 1 8 (126034387028458) true = box17503_10_gram450_right := by decide +kernel

private def box17503_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram450_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_10_gram451_run0 : Option (Grid 11) := box17503_10_gram451_run0Rows.map Grid.ofRows
private theorem box17503_10_gram451_run0_eq : (box17503_10_gram450_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_10_gram451_run0 := by decide +kernel

private theorem box17503_10_gram451_run : box17503_10_gram450_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_10_gram451_run0 :=
  box17503_10_gram451_run0_eq

def box17503_10_gram451 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_10_gram451_checked : box17503_10_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram451_run (by decide +kernel)

private def box17503_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram450_right.bind (run row17503Orientation.signs 7 0x408151a870a8518384a1a0818031))).map Grid.toRows)
private def box17503_10_gram452_run0 : Option (Grid 11) := box17503_10_gram452_run0Rows.map Grid.ofRows
private theorem box17503_10_gram452_run0_eq : (box17503_10_gram450_right.bind (run row17503Orientation.signs 7 0x408151a870a8518384a1a0818031)) = box17503_10_gram452_run0 := by decide +kernel

private theorem box17503_10_gram452_run : box17503_10_gram450_right.bind (run row17503Orientation.signs 7 0x408151a870a8518384a1a0818031) = box17503_10_gram452_run0 :=
  box17503_10_gram452_run0_eq

private def box17503_10_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram452_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram452_left : Option (Grid 11) := box17503_10_gram452_leftRows.map Grid.ofRows
private theorem box17503_10_gram452_left_eq : splitChild? row17503Orientation.signs box17503_10_gram452_run0 0 0 1 10 (86218335450390) false = box17503_10_gram452_left := by decide +kernel

private def box17503_10_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram452_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram452_right : Option (Grid 11) := box17503_10_gram452_rightRows.map Grid.ofRows
private theorem box17503_10_gram452_right_eq : splitChild? row17503Orientation.signs box17503_10_gram452_run0 0 0 1 10 (86218335450390) true = box17503_10_gram452_right := by decide +kernel

private def box17503_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram452_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a08787a5a285918475a184a182a1a081a251))).map Grid.toRows)
private def box17503_10_gram453_run0 : Option (Grid 11) := box17503_10_gram453_run0Rows.map Grid.ofRows
private theorem box17503_10_gram453_run0_eq : (box17503_10_gram452_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a08787a5a285918475a184a182a1a081a251)) = box17503_10_gram453_run0 := by decide +kernel

private def box17503_10_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram453_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a087))).map Grid.toRows)
private def box17503_10_gram453_run8 : Option (Grid 11) := box17503_10_gram453_run8Rows.map Grid.ofRows
private theorem box17503_10_gram453_run8_eq : (box17503_10_gram453_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a087)) = box17503_10_gram453_run8 := by decide +kernel

private def box17503_10_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram453_run8.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184))).map Grid.toRows)
private def box17503_10_gram453_run16 : Option (Grid 11) := box17503_10_gram453_run16Rows.map Grid.ofRows
private theorem box17503_10_gram453_run16_eq : (box17503_10_gram453_run8.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184)) = box17503_10_gram453_run16 := by decide +kernel

private def box17503_10_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram453_run16.bind (run row17503Orientation.signs 2 0x92319321))).map Grid.toRows)
private def box17503_10_gram453_run24 : Option (Grid 11) := box17503_10_gram453_run24Rows.map Grid.ofRows
private theorem box17503_10_gram453_run24_eq : (box17503_10_gram453_run16.bind (run row17503Orientation.signs 2 0x92319321)) = box17503_10_gram453_run24 := by decide +kernel

private theorem box17503_10_gram453_run : box17503_10_gram452_left.bind (run row17503Orientation.signs 26 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a08787a5a285918475a184a182a1a081a251) = box17503_10_gram453_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a08787a5a285918475a184a182a1a081a251 box17503_10_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a087 box17503_10_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9231932121a0321021a9a0879276a28572859184 box17503_10_gram453_run16_eq (box17503_10_gram453_run24_eq)))

def box17503_10_gram453 : Tree 11 := .close 26 0x9231932121a0321021a9a0879276a2857285918487a1a9819781938184a082a071a8a08787a5a285918475a184a182a1a081a251
private theorem box17503_10_gram453_checked : box17503_10_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram452_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram453_run (by decide +kernel)

private def box17503_10_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram452_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a17481408184a087a3a381a371a251a041))).map Grid.toRows)
private def box17503_10_gram454_run0 : Option (Grid 11) := box17503_10_gram454_run0Rows.map Grid.ofRows
private theorem box17503_10_gram454_run0_eq : (box17503_10_gram452_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a17481408184a087a3a381a371a251a041)) = box17503_10_gram454_run0 := by decide +kernel

private def box17503_10_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram454_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a1))).map Grid.toRows)
private def box17503_10_gram454_run8 : Option (Grid 11) := box17503_10_gram454_run8Rows.map Grid.ofRows
private theorem box17503_10_gram454_run8_eq : (box17503_10_gram454_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a1)) = box17503_10_gram454_run8 := by decide +kernel

private def box17503_10_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram454_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781))).map Grid.toRows)
private def box17503_10_gram454_run16 : Option (Grid 11) := box17503_10_gram454_run16Rows.map Grid.ofRows
private theorem box17503_10_gram454_run16_eq : (box17503_10_gram454_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781)) = box17503_10_gram454_run16 := by decide +kernel

private def box17503_10_gram454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram454_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_10_gram454_run24 : Option (Grid 11) := box17503_10_gram454_run24Rows.map Grid.ofRows
private theorem box17503_10_gram454_run24_eq : (box17503_10_gram454_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_10_gram454_run24 := by decide +kernel

private theorem box17503_10_gram454_run : box17503_10_gram452_right.bind (run row17503Orientation.signs 26 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a17481408184a087a3a381a371a251a041) = box17503_10_gram454_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a17481408184a087a3a381a371a251a041 box17503_10_gram454_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a1 box17503_10_gram454_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a28572859184a97475a174a19781 box17503_10_gram454_run16_eq (box17503_10_gram454_run24_eq)))

def box17503_10_gram454 : Tree 11 := .close 26 0xa21021a99276a28572859184a97475a174a1978184a082a05187a08791847183708387a17481408184a087a3a381a371a251a041
private theorem box17503_10_gram454_checked : box17503_10_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram452_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram454_run (by decide +kernel)

def box17503_10_gram452 : Tree 11 := .split 7 0x408151a870a8518384a1a0818031 1 10 (86218335450390) box17503_10_gram453 box17503_10_gram454
private theorem box17503_10_gram452_checked : box17503_10_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram450_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram452_run box17503_10_gram452_left_eq box17503_10_gram452_right_eq box17503_10_gram453_checked box17503_10_gram454_checked

def box17503_10_gram450 : Tree 11 := .split 3 0x53a8a083a381 1 8 (126034387028458) box17503_10_gram451 box17503_10_gram452
private theorem box17503_10_gram450_checked : box17503_10_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram449_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram450_run box17503_10_gram450_left_eq box17503_10_gram450_right_eq box17503_10_gram451_checked box17503_10_gram452_checked

private def box17503_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram449_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_10_gram455_run0 : Option (Grid 11) := box17503_10_gram455_run0Rows.map Grid.ofRows
private theorem box17503_10_gram455_run0_eq : (box17503_10_gram449_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_10_gram455_run0 := by decide +kernel

private theorem box17503_10_gram455_run : box17503_10_gram449_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_10_gram455_run0 :=
  box17503_10_gram455_run0_eq

private def box17503_10_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram455_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram455_left : Option (Grid 11) := box17503_10_gram455_leftRows.map Grid.ofRows
private theorem box17503_10_gram455_left_eq : splitChild? row17503Orientation.signs box17503_10_gram455_run0 0 0 1 8 (126034387028458) false = box17503_10_gram455_left := by decide +kernel

private def box17503_10_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram455_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram455_right : Option (Grid 11) := box17503_10_gram455_rightRows.map Grid.ofRows
private theorem box17503_10_gram455_right_eq : splitChild? row17503Orientation.signs box17503_10_gram455_run0 0 0 1 8 (126034387028458) true = box17503_10_gram455_right := by decide +kernel

private def box17503_10_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram455_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_10_gram456_run0 : Option (Grid 11) := box17503_10_gram456_run0Rows.map Grid.ofRows
private theorem box17503_10_gram456_run0_eq : (box17503_10_gram455_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_10_gram456_run0 := by decide +kernel

private theorem box17503_10_gram456_run : box17503_10_gram455_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_10_gram456_run0 :=
  box17503_10_gram456_run0_eq

def box17503_10_gram456 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_10_gram456_checked : box17503_10_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram455_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram456_run (by decide +kernel)

private def box17503_10_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram455_right.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a175a175a851a887a3518384a1a3818031))).map Grid.toRows)
private def box17503_10_gram457_run0 : Option (Grid 11) := box17503_10_gram457_run0Rows.map Grid.ofRows
private theorem box17503_10_gram457_run0_eq : (box17503_10_gram455_right.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a175a175a851a887a3518384a1a3818031)) = box17503_10_gram457_run0 := by decide +kernel

private def box17503_10_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram457_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a1))).map Grid.toRows)
private def box17503_10_gram457_run8 : Option (Grid 11) := box17503_10_gram457_run8Rows.map Grid.ofRows
private theorem box17503_10_gram457_run8_eq : (box17503_10_gram457_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a1)) = box17503_10_gram457_run8 := by decide +kernel

private def box17503_10_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram457_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182707230))).map Grid.toRows)
private def box17503_10_gram457_run16 : Option (Grid 11) := box17503_10_gram457_run16Rows.map Grid.ofRows
private theorem box17503_10_gram457_run16_eq : (box17503_10_gram457_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182707230)) = box17503_10_gram457_run16 := by decide +kernel

private def box17503_10_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram457_run16.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_10_gram457_run24 : Option (Grid 11) := box17503_10_gram457_run24Rows.map Grid.ofRows
private theorem box17503_10_gram457_run24_eq : (box17503_10_gram457_run16.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_10_gram457_run24 := by decide +kernel

private theorem box17503_10_gram457_run : box17503_10_gram455_right.bind (run row17503Orientation.signs 27 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a175a175a851a887a3518384a1a3818031) = box17503_10_gram457_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a175a175a851a887a3518384a1a3818031 box17503_10_gram457_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a1 box17503_10_gram457_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285954354a1978193814381537182707230 box17503_10_gram457_run16_eq (box17503_10_gram457_run24_eq)))

def box17503_10_gram457 : Tree 11 := .close 27 0x927692857285954354a197819381438153718270723084a7a1875187918471837083817387a175a175a851a887a3518384a1a3818031
private theorem box17503_10_gram457_checked : box17503_10_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram455_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram457_run (by decide +kernel)

def box17503_10_gram455 : Tree 11 := .split 2 0x53a8a381 1 8 (126034387028458) box17503_10_gram456 box17503_10_gram457
private theorem box17503_10_gram455_checked : box17503_10_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram449_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram455_run box17503_10_gram455_left_eq box17503_10_gram455_right_eq box17503_10_gram456_checked box17503_10_gram457_checked

def box17503_10_gram449 : Tree 11 := .split 1 0xa371 8 10 (-73693011649734) box17503_10_gram450 box17503_10_gram455
private theorem box17503_10_gram449_checked : box17503_10_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram443_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram449_run box17503_10_gram449_left_eq box17503_10_gram449_right_eq box17503_10_gram450_checked box17503_10_gram455_checked

def box17503_10_gram443 : Tree 11 := .split 1 0x8031 1 10 (73693011649733) box17503_10_gram444 box17503_10_gram449
theorem box17503_10_gram443_checked : box17503_10_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram442_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram443_run box17503_10_gram443_left_eq box17503_10_gram443_right_eq box17503_10_gram444_checked box17503_10_gram449_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
