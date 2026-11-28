module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1085_run : box17503_7_gram1084_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1084_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1084_left

private def box17503_7_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1084_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1085_left : Option (Grid 11) := box17503_7_gram1085_leftRows.map Grid.ofRows
private theorem box17503_7_gram1085_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1084_left 0 0 1 8 (173097215861337) false = box17503_7_gram1085_left := by decide +kernel

private def box17503_7_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1084_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1085_right : Option (Grid 11) := box17503_7_gram1085_rightRows.map Grid.ofRows
private theorem box17503_7_gram1085_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1084_left 0 0 1 8 (173097215861337) true = box17503_7_gram1085_right := by decide +kernel

private def box17503_7_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1085_left.bind (run row17503Orientation.signs 8 0x9381918351839381a08153a89184a08384a1a3818031))).map Grid.toRows)
private def box17503_7_gram1086_run0 : Option (Grid 11) := box17503_7_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1086_run0_eq : (box17503_7_gram1085_left.bind (run row17503Orientation.signs 8 0x9381918351839381a08153a89184a08384a1a3818031)) = box17503_7_gram1086_run0 := by decide +kernel

private def box17503_7_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1086_run0.bind (run row17503Orientation.signs 3 0x938191835183))).map Grid.toRows)
private def box17503_7_gram1086_run8 : Option (Grid 11) := box17503_7_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1086_run8_eq : (box17503_7_gram1086_run0.bind (run row17503Orientation.signs 3 0x938191835183)) = box17503_7_gram1086_run8 := by decide +kernel

private theorem box17503_7_gram1086_run : box17503_7_gram1085_left.bind (run row17503Orientation.signs 11 0x9381918351839381a08153a89184a08384a1a3818031) = box17503_7_gram1086_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9381918351839381a08153a89184a08384a1a3818031 box17503_7_gram1086_run0_eq (box17503_7_gram1086_run8_eq)

private def box17503_7_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1086_run8 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1086_left : Option (Grid 11) := box17503_7_gram1086_leftRows.map Grid.ofRows
private theorem box17503_7_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1086_run8 0 0 8 10 (-32928917759124) false = box17503_7_gram1086_left := by decide +kernel

private def box17503_7_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1086_run8 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1086_right : Option (Grid 11) := box17503_7_gram1086_rightRows.map Grid.ofRows
private theorem box17503_7_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1086_run8 0 0 8 10 (-32928917759124) true = box17503_7_gram1086_right := by decide +kernel

private def box17503_7_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1086_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0a08787a575a154a1a25175a851a887a3))).map Grid.toRows)
private def box17503_7_gram1087_run0 : Option (Grid 11) := box17503_7_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1087_run0_eq : (box17503_7_gram1086_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0a08787a575a154a1a25175a851a887a3)) = box17503_7_gram1087_run0 := by decide +kernel

private def box17503_7_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1087_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0))).map Grid.toRows)
private def box17503_7_gram1087_run8 : Option (Grid 11) := box17503_7_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1087_run8_eq : (box17503_7_gram1087_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0)) = box17503_7_gram1087_run8 := by decide +kernel

private def box17503_7_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1087_run8.bind (run row17503Orientation.signs 8 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a0))).map Grid.toRows)
private def box17503_7_gram1087_run16 : Option (Grid 11) := box17503_7_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1087_run16_eq : (box17503_7_gram1087_run8.bind (run row17503Orientation.signs 8 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a0)) = box17503_7_gram1087_run16 := by decide +kernel

private def box17503_7_gram1087_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1087_run16.bind (run row17503Orientation.signs 7 0x9231932121a0321021a99276a285))).map Grid.toRows)
private def box17503_7_gram1087_run24 : Option (Grid 11) := box17503_7_gram1087_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1087_run24_eq : (box17503_7_gram1087_run16.bind (run row17503Orientation.signs 7 0x9231932121a0321021a99276a285)) = box17503_7_gram1087_run24 := by decide +kernel

private theorem box17503_7_gram1087_run : box17503_7_gram1086_left.bind (run row17503Orientation.signs 31 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0a08787a575a154a1a25175a851a887a3) = box17503_7_gram1087_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0a08787a575a154a1a25175a851a887a3 box17503_7_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0 box17503_7_gram1087_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a0 box17503_7_gram1087_run16_eq (box17503_7_gram1087_run24_eq)))

def box17503_7_gram1087 : Tree 11 := .close 31 0x9231932121a0321021a99276a28572859184a97474a1978184a082a021a075a871a8a087a28587a140a1745182a0a08787a575a154a1a25175a851a887a3
private theorem box17503_7_gram1087_checked : box17503_7_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1086_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1087_run (by decide +kernel)

private def box17503_7_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1086_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a575a154a1a25151a8518353a884a1a081))).map Grid.toRows)
private def box17503_7_gram1088_run0 : Option (Grid 11) := box17503_7_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1088_run0_eq : (box17503_7_gram1086_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a575a154a1a25151a8518353a884a1a081)) = box17503_7_gram1088_run0 := by decide +kernel

private def box17503_7_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1088_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a5))).map Grid.toRows)
private def box17503_7_gram1088_run8 : Option (Grid 11) := box17503_7_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1088_run8_eq : (box17503_7_gram1088_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a5)) = box17503_7_gram1088_run8 := by decide +kernel

private def box17503_7_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1088_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a1))).map Grid.toRows)
private def box17503_7_gram1088_run16 : Option (Grid 11) := box17503_7_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1088_run16_eq : (box17503_7_gram1088_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a1)) = box17503_7_gram1088_run16 := by decide +kernel

private def box17503_7_gram1088_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1088_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974))).map Grid.toRows)
private def box17503_7_gram1088_run24 : Option (Grid 11) := box17503_7_gram1088_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1088_run24_eq : (box17503_7_gram1088_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974)) = box17503_7_gram1088_run24 := by decide +kernel

private theorem box17503_7_gram1088_run : box17503_7_gram1086_right.bind (run row17503Orientation.signs 31 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a575a154a1a25151a8518353a884a1a081) = box17503_7_gram1088_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a575a154a1a25151a8518353a884a1a081 box17503_7_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a5 box17503_7_gram1088_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a1 box17503_7_gram1088_run16_eq (box17503_7_gram1088_run24_eq)))

def box17503_7_gram1088 : Tree 11 := .close 31 0xa21021a99276a28572859184a974978184a082a075a8a087a285918487a174a140a1745182a071a870a8a08787a575a154a1a25151a8518353a884a1a081
private theorem box17503_7_gram1088_checked : box17503_7_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1086_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1088_run (by decide +kernel)

def box17503_7_gram1086 : Tree 11 := .split 11 0x9381918351839381a08153a89184a08384a1a3818031 8 10 (-32928917759124) box17503_7_gram1087 box17503_7_gram1088
private theorem box17503_7_gram1086_checked : box17503_7_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1085_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1086_run box17503_7_gram1086_left_eq box17503_7_gram1086_right_eq box17503_7_gram1087_checked box17503_7_gram1088_checked

private def box17503_7_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1085_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031))).map Grid.toRows)
private def box17503_7_gram1089_run0 : Option (Grid 11) := box17503_7_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1089_run0_eq : (box17503_7_gram1085_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031)) = box17503_7_gram1089_run0 := by decide +kernel

private theorem box17503_7_gram1089_run : box17503_7_gram1085_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031) = box17503_7_gram1089_run0 :=
  box17503_7_gram1089_run0_eq

private def box17503_7_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1089_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1089_left : Option (Grid 11) := box17503_7_gram1089_leftRows.map Grid.ofRows
private theorem box17503_7_gram1089_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1089_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1089_left := by decide +kernel

private def box17503_7_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1089_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1089_right : Option (Grid 11) := box17503_7_gram1089_rightRows.map Grid.ofRows
private theorem box17503_7_gram1089_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1089_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1089_right := by decide +kernel

private def box17503_7_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1089_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_7_gram1090_run0 : Option (Grid 11) := box17503_7_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1090_run0_eq : (box17503_7_gram1089_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_7_gram1090_run0 := by decide +kernel

private theorem box17503_7_gram1090_run : box17503_7_gram1089_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_7_gram1090_run0 :=
  box17503_7_gram1090_run0_eq

private def box17503_7_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1090_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram1090_left : Option (Grid 11) := box17503_7_gram1090_leftRows.map Grid.ofRows
private theorem box17503_7_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1090_run0 0 0 1 10 (108957103927980) false = box17503_7_gram1090_left := by decide +kernel

private def box17503_7_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1090_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram1090_right : Option (Grid 11) := box17503_7_gram1090_rightRows.map Grid.ofRows
private theorem box17503_7_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1090_run0 0 0 1 10 (108957103927980) true = box17503_7_gram1090_right := by decide +kernel

private def box17503_7_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1090_left.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a25171a851a8a0879184708387a184a1a081))).map Grid.toRows)
private def box17503_7_gram1091_run0 : Option (Grid 11) := box17503_7_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1091_run0_eq : (box17503_7_gram1090_left.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a25171a851a8a0879184708387a184a1a081)) = box17503_7_gram1091_run0 := by decide +kernel

private def box17503_7_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a251))).map Grid.toRows)
private def box17503_7_gram1091_run8 : Option (Grid 11) := box17503_7_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1091_run8_eq : (box17503_7_gram1091_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a251)) = box17503_7_gram1091_run8 := by decide +kernel

private def box17503_7_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1091_run16 : Option (Grid 11) := box17503_7_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1091_run16_eq : (box17503_7_gram1091_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0)) = box17503_7_gram1091_run16 := by decide +kernel

private def box17503_7_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_7_gram1091_run24 : Option (Grid 11) := box17503_7_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1091_run24_eq : (box17503_7_gram1091_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285)) = box17503_7_gram1091_run24 := by decide +kernel

private def box17503_7_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_run24.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_7_gram1091_run32 : Option (Grid 11) := box17503_7_gram1091_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1091_run32_eq : (box17503_7_gram1091_run24.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a285)) = box17503_7_gram1091_run32 := by decide +kernel

private def box17503_7_gram1091_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_run32.bind (run row17503Orientation.signs 5 0xa2859183938182a0a285))).map Grid.toRows)
private def box17503_7_gram1091_run40 : Option (Grid 11) := box17503_7_gram1091_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1091_run40_eq : (box17503_7_gram1091_run32.bind (run row17503Orientation.signs 5 0xa2859183938182a0a285)) = box17503_7_gram1091_run40 := by decide +kernel

private theorem box17503_7_gram1091_run : box17503_7_gram1090_left.bind (run row17503Orientation.signs 45 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a25171a851a8a0879184708387a184a1a081) = box17503_7_gram1091_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a25171a851a8a0879184708387a184a1a081 box17503_7_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a251 box17503_7_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0 box17503_7_gram1091_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285 box17503_7_gram1091_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa2859183938182a0a2859183938182a0a2859183938182a0a285 box17503_7_gram1091_run32_eq (box17503_7_gram1091_run40_eq)))))

private def box17503_7_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1091_run40 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1091_left : Option (Grid 11) := box17503_7_gram1091_leftRows.map Grid.ofRows
private theorem box17503_7_gram1091_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1091_run40 0 0 1 8 (185376935159826) false = box17503_7_gram1091_left := by decide +kernel

private def box17503_7_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1091_run40 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1091_right : Option (Grid 11) := box17503_7_gram1091_rightRows.map Grid.ofRows
private theorem box17503_7_gram1091_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1091_run40 0 0 1 8 (185376935159826) true = box17503_7_gram1091_right := by decide +kernel

private def box17503_7_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184708387a184a197819381a081a941803182a0))).map Grid.toRows)
private def box17503_7_gram1092_run0 : Option (Grid 11) := box17503_7_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1092_run0_eq : (box17503_7_gram1091_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184708387a184a197819381a081a941803182a0)) = box17503_7_gram1092_run0 := by decide +kernel

private def box17503_7_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1092_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a285728591847083))).map Grid.toRows)
private def box17503_7_gram1092_run8 : Option (Grid 11) := box17503_7_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1092_run8_eq : (box17503_7_gram1092_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a285728591847083)) = box17503_7_gram1092_run8 := by decide +kernel

private def box17503_7_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1092_run8.bind (run row17503Orientation.signs 3 0x9231932121a0))).map Grid.toRows)
private def box17503_7_gram1092_run16 : Option (Grid 11) := box17503_7_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1092_run16_eq : (box17503_7_gram1092_run8.bind (run row17503Orientation.signs 3 0x9231932121a0)) = box17503_7_gram1092_run16 := by decide +kernel

private theorem box17503_7_gram1092_run : box17503_7_gram1091_left.bind (run row17503Orientation.signs 19 0x9231932121a0321021a9a0879276a28572859184708387a184a197819381a081a941803182a0) = box17503_7_gram1092_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9231932121a0321021a9a0879276a28572859184708387a184a197819381a081a941803182a0 box17503_7_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9231932121a0321021a9a0879276a285728591847083 box17503_7_gram1092_run8_eq (box17503_7_gram1092_run16_eq))

def box17503_7_gram1092 : Tree 11 := .close 19 0x9231932121a0321021a9a0879276a28572859184708387a184a197819381a081a941803182a0
private theorem box17503_7_gram1092_checked : box17503_7_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1091_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1092_run (by decide +kernel)

private def box17503_7_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1091_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a053a851a84398a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_7_gram1093_run0 : Option (Grid 11) := box17503_7_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1093_run0_eq : (box17503_7_gram1091_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a053a851a84398a2859184918384a1a3819381a081803182a0)) = box17503_7_gram1093_run0 := by decide +kernel

private def box17503_7_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1093_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a053a851a84398a285))).map Grid.toRows)
private def box17503_7_gram1093_run8 : Option (Grid 11) := box17503_7_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1093_run8_eq : (box17503_7_gram1093_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1938143817251a94182a021a053a851a84398a285)) = box17503_7_gram1093_run8 := by decide +kernel

private def box17503_7_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1093_run8.bind (run row17503Orientation.signs 7 0x92769285954397a154a193814381))).map Grid.toRows)
private def box17503_7_gram1093_run16 : Option (Grid 11) := box17503_7_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1093_run16_eq : (box17503_7_gram1093_run8.bind (run row17503Orientation.signs 7 0x92769285954397a154a193814381)) = box17503_7_gram1093_run16 := by decide +kernel

private theorem box17503_7_gram1093_run : box17503_7_gram1091_right.bind (run row17503Orientation.signs 23 0x92769285954397a154a1938143817251a94182a021a053a851a84398a2859184918384a1a3819381a081803182a0) = box17503_7_gram1093_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769285954397a154a1938143817251a94182a021a053a851a84398a2859184918384a1a3819381a081803182a0 box17503_7_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769285954397a154a1938143817251a94182a021a053a851a84398a285 box17503_7_gram1093_run8_eq (box17503_7_gram1093_run16_eq))

def box17503_7_gram1093 : Tree 11 := .close 23 0x92769285954397a154a1938143817251a94182a021a053a851a84398a2859184918384a1a3819381a081803182a0
private theorem box17503_7_gram1093_checked : box17503_7_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1091_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1093_run (by decide +kernel)

def box17503_7_gram1091 : Tree 11 := .split 45 0xa2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a0a28582a0a285938182a0918375a1a25171a851a8a0879184708387a184a1a081 1 8 (185376935159826) box17503_7_gram1092 box17503_7_gram1093
private theorem box17503_7_gram1091_checked : box17503_7_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1090_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1091_run box17503_7_gram1091_left_eq box17503_7_gram1091_right_eq box17503_7_gram1092_checked box17503_7_gram1093_checked

private def box17503_7_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1090_right.bind (run row17503Orientation.signs 5 0x918393819183918484a1))).map Grid.toRows)
private def box17503_7_gram1094_run0 : Option (Grid 11) := box17503_7_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1094_run0_eq : (box17503_7_gram1090_right.bind (run row17503Orientation.signs 5 0x918393819183918484a1)) = box17503_7_gram1094_run0 := by decide +kernel

private theorem box17503_7_gram1094_run : box17503_7_gram1090_right.bind (run row17503Orientation.signs 5 0x918393819183918484a1) = box17503_7_gram1094_run0 :=
  box17503_7_gram1094_run0_eq

private def box17503_7_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1094_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1094_left : Option (Grid 11) := box17503_7_gram1094_leftRows.map Grid.ofRows
private theorem box17503_7_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1094_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1094_left := by decide +kernel

private def box17503_7_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1094_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1094_right : Option (Grid 11) := box17503_7_gram1094_rightRows.map Grid.ofRows
private theorem box17503_7_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1094_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1094_right := by decide +kernel

private def box17503_7_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1094_left.bind (run row17503Orientation.signs 8 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1095_run0 : Option (Grid 11) := box17503_7_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1095_run0_eq : (box17503_7_gram1094_left.bind (run row17503Orientation.signs 8 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_7_gram1095_run0 := by decide +kernel

private def box17503_7_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1095_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a8))).map Grid.toRows)
private def box17503_7_gram1095_run8 : Option (Grid 11) := box17503_7_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1095_run8_eq : (box17503_7_gram1095_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a8)) = box17503_7_gram1095_run8 := by decide +kernel

private def box17503_7_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1095_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a8a0879276954397a154a19781938143814081a251))).map Grid.toRows)
private def box17503_7_gram1095_run16 : Option (Grid 11) := box17503_7_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1095_run16_eq : (box17503_7_gram1095_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a8a0879276954397a154a19781938143814081a251)) = box17503_7_gram1095_run16 := by decide +kernel

private def box17503_7_gram1095_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1095_run16.bind (run row17503Orientation.signs 6 0x8094905292a150a8a0879276))).map Grid.toRows)
private def box17503_7_gram1095_run24 : Option (Grid 11) := box17503_7_gram1095_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1095_run24_eq : (box17503_7_gram1095_run16.bind (run row17503Orientation.signs 6 0x8094905292a150a8a0879276)) = box17503_7_gram1095_run24 := by decide +kernel

private theorem box17503_7_gram1095_run : box17503_7_gram1094_left.bind (run row17503Orientation.signs 30 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a89184918387a184a1a3819381a0818031) = box17503_7_gram1095_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a89184918387a184a1a3819381a0818031 box17503_7_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a8 box17503_7_gram1095_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a150a8a0879276954397a154a19781938143814081a251 box17503_7_gram1095_run16_eq (box17503_7_gram1095_run24_eq)))

def box17503_7_gram1095 : Tree 11 := .close 30 0x8094905292a150a8a0879276954397a154a19781938143814081a2517251a9419031215075a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_7_gram1095_checked : box17503_7_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1094_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1095_run (by decide +kernel)

private def box17503_7_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1094_right.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1096_run0 : Option (Grid 11) := box17503_7_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1096_run0_eq : (box17503_7_gram1094_right.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031)) = box17503_7_gram1096_run0 := by decide +kernel

private def box17503_7_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1096_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a8))).map Grid.toRows)
private def box17503_7_gram1096_run8 : Option (Grid 11) := box17503_7_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1096_run8_eq : (box17503_7_gram1096_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a8)) = box17503_7_gram1096_run8 := by decide +kernel

private def box17503_7_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1096_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a1))).map Grid.toRows)
private def box17503_7_gram1096_run16 : Option (Grid 11) := box17503_7_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1096_run16_eq : (box17503_7_gram1096_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a1)) = box17503_7_gram1096_run16 := by decide +kernel

private def box17503_7_gram1096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1096_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8))).map Grid.toRows)
private def box17503_7_gram1096_run24 : Option (Grid 11) := box17503_7_gram1096_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1096_run24_eq : (box17503_7_gram1096_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8)) = box17503_7_gram1096_run24 := by decide +kernel

private def box17503_7_gram1096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1096_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285))).map Grid.toRows)
private def box17503_7_gram1096_run32 : Option (Grid 11) := box17503_7_gram1096_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1096_run32_eq : (box17503_7_gram1096_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285)) = box17503_7_gram1096_run32 := by decide +kernel

private def box17503_7_gram1096_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1096_run32.bind (run row17503Orientation.signs 7 0x943292a142a1a251213051203210))).map Grid.toRows)
private def box17503_7_gram1096_run40 : Option (Grid 11) := box17503_7_gram1096_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1096_run40_eq : (box17503_7_gram1096_run32.bind (run row17503Orientation.signs 7 0x943292a142a1a251213051203210)) = box17503_7_gram1096_run40 := by decide +kernel

private theorem box17503_7_gram1096_run : box17503_7_gram1094_right.bind (run row17503Orientation.signs 47 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031) = box17503_7_gram1096_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031 box17503_7_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a8 box17503_7_gram1096_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a1 box17503_7_gram1096_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8 box17503_7_gram1096_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285 box17503_7_gram1096_run32_eq (box17503_7_gram1096_run40_eq)))))

def box17503_7_gram1096 : Tree 11 := .close 47 0x943292a142a1a25121305120321021a9a298429882a772969276a2859285954372514251a94182a021a097a893a8a285918397a1a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_7_gram1096_checked : box17503_7_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1094_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1096_run (by decide +kernel)

def box17503_7_gram1094 : Tree 11 := .split 5 0x918393819183918484a1 1 8 (185376935159826) box17503_7_gram1095 box17503_7_gram1096
private theorem box17503_7_gram1094_checked : box17503_7_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1090_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1094_run box17503_7_gram1094_left_eq box17503_7_gram1094_right_eq box17503_7_gram1095_checked box17503_7_gram1096_checked

def box17503_7_gram1090 : Tree 11 := .split 4 0x87a187a575a151a8 1 10 (108957103927980) box17503_7_gram1091 box17503_7_gram1094
private theorem box17503_7_gram1090_checked : box17503_7_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1089_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1090_run box17503_7_gram1090_left_eq box17503_7_gram1090_right_eq box17503_7_gram1091_checked box17503_7_gram1094_checked

private def box17503_7_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1089_right.bind (run row17503Orientation.signs 8 0x91839381918393819183938187a1745187a5918375a154a151a8918484a1))).map Grid.toRows)
private def box17503_7_gram1097_run0 : Option (Grid 11) := box17503_7_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1097_run0_eq : (box17503_7_gram1089_right.bind (run row17503Orientation.signs 8 0x91839381918393819183938187a1745187a5918375a154a151a8918484a1)) = box17503_7_gram1097_run0 := by decide +kernel

private def box17503_7_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1097_run0.bind (run row17503Orientation.signs 7 0x91839381918393819183938187a1))).map Grid.toRows)
private def box17503_7_gram1097_run8 : Option (Grid 11) := box17503_7_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1097_run8_eq : (box17503_7_gram1097_run0.bind (run row17503Orientation.signs 7 0x91839381918393819183938187a1)) = box17503_7_gram1097_run8 := by decide +kernel

private theorem box17503_7_gram1097_run : box17503_7_gram1089_right.bind (run row17503Orientation.signs 15 0x91839381918393819183938187a1745187a5918375a154a151a8918484a1) = box17503_7_gram1097_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91839381918393819183938187a1745187a5918375a154a151a8918484a1 box17503_7_gram1097_run0_eq (box17503_7_gram1097_run8_eq)

private def box17503_7_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1097_run8 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram1097_left : Option (Grid 11) := box17503_7_gram1097_leftRows.map Grid.ofRows
private theorem box17503_7_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1097_run8 0 0 1 10 (108957103927980) false = box17503_7_gram1097_left := by decide +kernel

private def box17503_7_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1097_run8 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram1097_right : Option (Grid 11) := box17503_7_gram1097_rightRows.map Grid.ofRows
private theorem box17503_7_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1097_run8 0 0 1 10 (108957103927980) true = box17503_7_gram1097_right := by decide +kernel

private def box17503_7_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1097_left.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a251703171a851a8a3879184708387a184a1a381))).map Grid.toRows)
private def box17503_7_gram1098_run0 : Option (Grid 11) := box17503_7_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1098_run0_eq : (box17503_7_gram1097_left.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a251703171a851a8a3879184708387a184a1a381)) = box17503_7_gram1098_run0 := by decide +kernel

private def box17503_7_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1098_run0.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a2517031))).map Grid.toRows)
private def box17503_7_gram1098_run8 : Option (Grid 11) := box17503_7_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1098_run8_eq : (box17503_7_gram1098_run0.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a2517031)) = box17503_7_gram1098_run8 := by decide +kernel

private def box17503_7_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1098_run8.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a087))).map Grid.toRows)
private def box17503_7_gram1098_run16 : Option (Grid 11) := box17503_7_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1098_run16_eq : (box17503_7_gram1098_run8.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a087)) = box17503_7_gram1098_run16 := by decide +kernel

private def box17503_7_gram1098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1098_run16.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285))).map Grid.toRows)
private def box17503_7_gram1098_run24 : Option (Grid 11) := box17503_7_gram1098_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1098_run24_eq : (box17503_7_gram1098_run16.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285)) = box17503_7_gram1098_run24 := by decide +kernel

private def box17503_7_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1098_run24.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285))).map Grid.toRows)
private def box17503_7_gram1098_run32 : Option (Grid 11) := box17503_7_gram1098_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1098_run32_eq : (box17503_7_gram1098_run24.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2514251a94193212130321021a99276a2857285)) = box17503_7_gram1098_run32 := by decide +kernel

private def box17503_7_gram1098_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1098_run32.bind (run row17503Orientation.signs 6 0x943242a1a2913291a2514251))).map Grid.toRows)
private def box17503_7_gram1098_run40 : Option (Grid 11) := box17503_7_gram1098_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1098_run40_eq : (box17503_7_gram1098_run32.bind (run row17503Orientation.signs 6 0x943242a1a2913291a2514251)) = box17503_7_gram1098_run40 := by decide +kernel

private theorem box17503_7_gram1098_run : box17503_7_gram1097_left.bind (run row17503Orientation.signs 46 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a251703171a851a8a3879184708387a184a1a381) = box17503_7_gram1098_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a251703171a851a8a3879184708387a184a1a381 box17503_7_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a2517031 box17503_7_gram1098_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a087 box17503_7_gram1098_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285 box17503_7_gram1098_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a2913291a2514251a94193212130321021a99276a2857285 box17503_7_gram1098_run32_eq (box17503_7_gram1098_run40_eq)))))

def box17503_7_gram1098 : Tree 11 := .close 46 0x943242a1a2913291a2514251a94193212130321021a99276a2857285a974918392a182a021a097a893a8a285a974918397a197819381a94182a0a0879183a08375a174a19381a371a251703171a851a8a3879184708387a184a1a381
private theorem box17503_7_gram1098_checked : box17503_7_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1097_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1098_run (by decide +kernel)

private def box17503_7_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1097_right.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_7_gram1099_run0 : Option (Grid 11) := box17503_7_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1099_run0_eq : (box17503_7_gram1097_right.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_7_gram1099_run0 := by decide +kernel

private theorem box17503_7_gram1099_run : box17503_7_gram1097_right.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_7_gram1099_run0 :=
  box17503_7_gram1099_run0_eq

private def box17503_7_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1099_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1099_left : Option (Grid 11) := box17503_7_gram1099_leftRows.map Grid.ofRows
private theorem box17503_7_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1099_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1099_left := by decide +kernel

private def box17503_7_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1099_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1099_right : Option (Grid 11) := box17503_7_gram1099_rightRows.map Grid.ofRows
private theorem box17503_7_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1099_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1099_right := by decide +kernel

private def box17503_7_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1099_left.bind (run row17503Orientation.signs 8 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_7_gram1100_run0 : Option (Grid 11) := box17503_7_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1100_run0_eq : (box17503_7_gram1099_left.bind (run row17503Orientation.signs 8 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_7_gram1100_run0 := by decide +kernel

private def box17503_7_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1100_run0.bind (run row17503Orientation.signs 8 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8))).map Grid.toRows)
private def box17503_7_gram1100_run8 : Option (Grid 11) := box17503_7_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1100_run8_eq : (box17503_7_gram1100_run0.bind (run row17503Orientation.signs 8 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8)) = box17503_7_gram1100_run8 := by decide +kernel

private def box17503_7_gram1100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1100_run8.bind (run row17503Orientation.signs 6 0x92a882a77296927692a19781))).map Grid.toRows)
private def box17503_7_gram1100_run16 : Option (Grid 11) := box17503_7_gram1100_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1100_run16_eq : (box17503_7_gram1100_run8.bind (run row17503Orientation.signs 6 0x92a882a77296927692a19781)) = box17503_7_gram1100_run16 := by decide +kernel

private theorem box17503_7_gram1100_run : box17503_7_gram1099_left.bind (run row17503Orientation.signs 22 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_7_gram1100_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_7_gram1100_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8 box17503_7_gram1100_run8_eq (box17503_7_gram1100_run16_eq))

def box17503_7_gram1100 : Tree 11 := .close 22 0x92a882a77296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_7_gram1100_checked : box17503_7_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1099_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1100_run (by decide +kernel)

private def box17503_7_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1099_right.bind (run row17503Orientation.signs 8 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a94151a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1101_run0 : Option (Grid 11) := box17503_7_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1101_run0_eq : (box17503_7_gram1099_right.bind (run row17503Orientation.signs 8 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a94151a89184918384a1a3819381a0818031)) = box17503_7_gram1101_run0 := by decide +kernel

private def box17503_7_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1101_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a941))).map Grid.toRows)
private def box17503_7_gram1101_run8 : Option (Grid 11) := box17503_7_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1101_run8_eq : (box17503_7_gram1101_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a941)) = box17503_7_gram1101_run8 := by decide +kernel

private def box17503_7_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1101_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a941954190319276918340a17251))).map Grid.toRows)
private def box17503_7_gram1101_run16 : Option (Grid 11) := box17503_7_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1101_run16_eq : (box17503_7_gram1101_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a941954190319276918340a17251)) = box17503_7_gram1101_run16 := by decide +kernel

private def box17503_7_gram1101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1101_run16.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_7_gram1101_run24 : Option (Grid 11) := box17503_7_gram1101_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1101_run24_eq : (box17503_7_gram1101_run16.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_7_gram1101_run24 := by decide +kernel

private theorem box17503_7_gram1101_run : box17503_7_gram1099_right.bind (run row17503Orientation.signs 26 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a94151a89184918384a1a3819381a0818031) = box17503_7_gram1101_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a94151a89184918384a1a3819381a0818031 box17503_7_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a941 box17503_7_gram1101_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4098905292a1a941954190319276918340a17251 box17503_7_gram1101_run16_eq (box17503_7_gram1101_run24_eq)))

def box17503_7_gram1101 : Tree 11 := .close 26 0x4098905292a1a941954190319276918340a1725197a893a850a8a08775a154a1a251a94151a89184918384a1a3819381a0818031
private theorem box17503_7_gram1101_checked : box17503_7_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1099_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1101_run (by decide +kernel)

def box17503_7_gram1099 : Tree 11 := .split 2 0x918484a1 1 8 (185376935159826) box17503_7_gram1100 box17503_7_gram1101
private theorem box17503_7_gram1099_checked : box17503_7_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1097_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1099_run box17503_7_gram1099_left_eq box17503_7_gram1099_right_eq box17503_7_gram1100_checked box17503_7_gram1101_checked

def box17503_7_gram1097 : Tree 11 := .split 15 0x91839381918393819183938187a1745187a5918375a154a151a8918484a1 1 10 (108957103927980) box17503_7_gram1098 box17503_7_gram1099
private theorem box17503_7_gram1097_checked : box17503_7_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1089_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1097_run box17503_7_gram1097_left_eq box17503_7_gram1097_right_eq box17503_7_gram1098_checked box17503_7_gram1099_checked

def box17503_7_gram1089 : Tree 11 := .split 5 0xa083a381438184318031 8 10 (-32928917759124) box17503_7_gram1090 box17503_7_gram1097
private theorem box17503_7_gram1089_checked : box17503_7_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1085_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1089_run box17503_7_gram1089_left_eq box17503_7_gram1089_right_eq box17503_7_gram1090_checked box17503_7_gram1097_checked

def box17503_7_gram1085 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram1086 box17503_7_gram1089
theorem box17503_7_gram1085_checked : box17503_7_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1084_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1085_run box17503_7_gram1085_left_eq box17503_7_gram1085_right_eq box17503_7_gram1086_checked box17503_7_gram1089_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
