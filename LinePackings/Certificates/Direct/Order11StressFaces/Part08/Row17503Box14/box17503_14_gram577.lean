module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram577_run : box17503_14_gram576_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram576_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram576_left

private def box17503_14_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram576_left 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram577_left : Option (Grid 11) := box17503_14_gram577_leftRows.map Grid.ofRows
private theorem box17503_14_gram577_left_eq : splitChild? row17503Orientation.signs box17503_14_gram576_left 0 0 8 10 (-77382656350752) false = box17503_14_gram577_left := by decide +kernel

private def box17503_14_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram576_left 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram577_right : Option (Grid 11) := box17503_14_gram577_rightRows.map Grid.ofRows
private theorem box17503_14_gram577_right_eq : splitChild? row17503Orientation.signs box17503_14_gram576_left 0 0 8 10 (-77382656350752) true = box17503_14_gram577_right := by decide +kernel

private theorem box17503_14_gram578_run : box17503_14_gram577_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram577_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram577_left

private def box17503_14_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram577_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram578_left : Option (Grid 11) := box17503_14_gram578_leftRows.map Grid.ofRows
private theorem box17503_14_gram578_left_eq : splitChild? row17503Orientation.signs box17503_14_gram577_left 0 0 1 8 (176708850399454) false = box17503_14_gram578_left := by decide +kernel

private def box17503_14_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram577_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram578_right : Option (Grid 11) := box17503_14_gram578_rightRows.map Grid.ofRows
private theorem box17503_14_gram578_right_eq : splitChild? row17503Orientation.signs box17503_14_gram577_left 0 0 1 8 (176708850399454) true = box17503_14_gram578_right := by decide +kernel

private def box17503_14_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram578_left.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8518340a19381a08153a8a083a3818031))).map Grid.toRows)
private def box17503_14_gram579_run0 : Option (Grid 11) := box17503_14_gram579_run0Rows.map Grid.ofRows
private theorem box17503_14_gram579_run0_eq : (box17503_14_gram578_left.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8518340a19381a08153a8a083a3818031)) = box17503_14_gram579_run0 := by decide +kernel

private def box17503_14_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram579_run0.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8))).map Grid.toRows)
private def box17503_14_gram579_run8 : Option (Grid 11) := box17503_14_gram579_run8Rows.map Grid.ofRows
private theorem box17503_14_gram579_run8_eq : (box17503_14_gram579_run0.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8)) = box17503_14_gram579_run8 := by decide +kernel

private def box17503_14_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram579_run8.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a08791837083))).map Grid.toRows)
private def box17503_14_gram579_run16 : Option (Grid 11) := box17503_14_gram579_run16Rows.map Grid.ofRows
private theorem box17503_14_gram579_run16_eq : (box17503_14_gram579_run8.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a08791837083)) = box17503_14_gram579_run16 := by decide +kernel

private def box17503_14_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram579_run16.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a0))).map Grid.toRows)
private def box17503_14_gram579_run24 : Option (Grid 11) := box17503_14_gram579_run24Rows.map Grid.ofRows
private theorem box17503_14_gram579_run24_eq : (box17503_14_gram579_run16.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a0)) = box17503_14_gram579_run24 := by decide +kernel

private def box17503_14_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram579_run24.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a2859043))).map Grid.toRows)
private def box17503_14_gram579_run32 : Option (Grid 11) := box17503_14_gram579_run32Rows.map Grid.ofRows
private theorem box17503_14_gram579_run32_eq : (box17503_14_gram579_run24.bind (run row17503Orientation.signs 8 0x5187a28575a182a042a05187a2859043)) = box17503_14_gram579_run32 := by decide +kernel

private theorem box17503_14_gram579_run : box17503_14_gram578_left.bind (run row17503Orientation.signs 40 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8518340a19381a08153a8a083a3818031) = box17503_14_gram579_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8518340a19381a08153a8a083a3818031 box17503_14_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8 box17503_14_gram579_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a08791837083 box17503_14_gram579_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a0 box17503_14_gram579_run24_eq (box17503_14_gram579_run32_eq))))

private def box17503_14_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram579_run32 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram579_left : Option (Grid 11) := box17503_14_gram579_leftRows.map Grid.ofRows
private theorem box17503_14_gram579_left_eq : splitChild? row17503Orientation.signs box17503_14_gram579_run32 0 0 1 10 (65054350993799) false = box17503_14_gram579_left := by decide +kernel

private def box17503_14_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram579_run32 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram579_right : Option (Grid 11) := box17503_14_gram579_rightRows.map Grid.ofRows
private theorem box17503_14_gram579_right_eq : splitChild? row17503Orientation.signs box17503_14_gram579_run32 0 0 1 10 (65054350993799) true = box17503_14_gram579_right := by decide +kernel

private def box17503_14_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram579_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a0879276728591847183708387a175a184a1a081a25121a0))).map Grid.toRows)
private def box17503_14_gram580_run0 : Option (Grid 11) := box17503_14_gram580_run0Rows.map Grid.ofRows
private theorem box17503_14_gram580_run0_eq : (box17503_14_gram579_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a0879276728591847183708387a175a184a1a081a25121a0)) = box17503_14_gram580_run0 := by decide +kernel

private def box17503_14_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram580_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a087927672859184))).map Grid.toRows)
private def box17503_14_gram580_run8 : Option (Grid 11) := box17503_14_gram580_run8Rows.map Grid.ofRows
private theorem box17503_14_gram580_run8_eq : (box17503_14_gram580_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a087927672859184)) = box17503_14_gram580_run8 := by decide +kernel

private def box17503_14_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram580_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a97491a2976274a192a172a19781a251))).map Grid.toRows)
private def box17503_14_gram580_run16 : Option (Grid 11) := box17503_14_gram580_run16Rows.map Grid.ofRows
private theorem box17503_14_gram580_run16_eq : (box17503_14_gram580_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a97491a2976274a192a172a19781a251)) = box17503_14_gram580_run16 := by decide +kernel

private def box17503_14_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram580_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_14_gram580_run24 : Option (Grid 11) := box17503_14_gram580_run24Rows.map Grid.ofRows
private theorem box17503_14_gram580_run24_eq : (box17503_14_gram580_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_14_gram580_run24 := by decide +kernel

private theorem box17503_14_gram580_run : box17503_14_gram579_left.bind (run row17503Orientation.signs 27 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a0879276728591847183708387a175a184a1a081a25121a0) = box17503_14_gram580_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a0879276728591847183708387a175a184a1a081a25121a0 box17503_14_gram580_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a087927672859184 box17503_14_gram580_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a97491a2976274a192a172a19781a251 box17503_14_gram580_run16_eq (box17503_14_gram580_run24_eq)))

def box17503_14_gram580 : Tree 11 := .close 27 0xa21021a99276a97491a2976274a192a172a19781a25121a0a98071a85187a0879276728591847183708387a175a184a1a081a25121a0
private theorem box17503_14_gram580_checked : box17503_14_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram579_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram580_run (by decide +kernel)

private def box17503_14_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram579_right.bind (run row17503Orientation.signs 8 0xa2859183904375a14381904182a0a2859384918484a140a182a0))).map Grid.toRows)
private def box17503_14_gram581_run0 : Option (Grid 11) := box17503_14_gram581_run0Rows.map Grid.ofRows
private theorem box17503_14_gram581_run0_eq : (box17503_14_gram579_right.bind (run row17503Orientation.signs 8 0xa2859183904375a14381904182a0a2859384918484a140a182a0)) = box17503_14_gram581_run0 := by decide +kernel

private def box17503_14_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram581_run0.bind (run row17503Orientation.signs 5 0xa2859183904375a14381))).map Grid.toRows)
private def box17503_14_gram581_run8 : Option (Grid 11) := box17503_14_gram581_run8Rows.map Grid.ofRows
private theorem box17503_14_gram581_run8_eq : (box17503_14_gram581_run0.bind (run row17503Orientation.signs 5 0xa2859183904375a14381)) = box17503_14_gram581_run8 := by decide +kernel

private theorem box17503_14_gram581_run : box17503_14_gram579_right.bind (run row17503Orientation.signs 13 0xa2859183904375a14381904182a0a2859384918484a140a182a0) = box17503_14_gram581_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa2859183904375a14381904182a0a2859384918484a140a182a0 box17503_14_gram581_run0_eq (box17503_14_gram581_run8_eq)

private def box17503_14_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram581_run8 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram581_left : Option (Grid 11) := box17503_14_gram581_leftRows.map Grid.ofRows
private theorem box17503_14_gram581_left_eq : splitChild? row17503Orientation.signs box17503_14_gram581_run8 0 0 8 10 (-89710961707705) false = box17503_14_gram581_left := by decide +kernel

private def box17503_14_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram581_run8 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram581_right : Option (Grid 11) := box17503_14_gram581_rightRows.map Grid.ofRows
private theorem box17503_14_gram581_right_eq : splitChild? row17503Orientation.signs box17503_14_gram581_run8 0 0 8 10 (-89710961707705) true = box17503_14_gram581_right := by decide +kernel

private def box17503_14_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram581_left.bind (run row17503Orientation.signs 8 0xa942a9214298927692a172a142a1978121a0a980a285918484a1))).map Grid.toRows)
private def box17503_14_gram582_run0 : Option (Grid 11) := box17503_14_gram582_run0Rows.map Grid.ofRows
private theorem box17503_14_gram582_run0_eq : (box17503_14_gram581_left.bind (run row17503Orientation.signs 8 0xa942a9214298927692a172a142a1978121a0a980a285918484a1)) = box17503_14_gram582_run0 := by decide +kernel

private def box17503_14_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram582_run0.bind (run row17503Orientation.signs 5 0xa942a9214298927692a1))).map Grid.toRows)
private def box17503_14_gram582_run8 : Option (Grid 11) := box17503_14_gram582_run8Rows.map Grid.ofRows
private theorem box17503_14_gram582_run8_eq : (box17503_14_gram582_run0.bind (run row17503Orientation.signs 5 0xa942a9214298927692a1)) = box17503_14_gram582_run8 := by decide +kernel

private theorem box17503_14_gram582_run : box17503_14_gram581_left.bind (run row17503Orientation.signs 13 0xa942a9214298927692a172a142a1978121a0a980a285918484a1) = box17503_14_gram582_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa942a9214298927692a172a142a1978121a0a980a285918484a1 box17503_14_gram582_run0_eq (box17503_14_gram582_run8_eq)

def box17503_14_gram582 : Tree 11 := .close 13 0xa942a9214298927692a172a142a1978121a0a980a285918484a1
private theorem box17503_14_gram582_checked : box17503_14_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram581_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram582_run (by decide +kernel)

private def box17503_14_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram581_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a28572859184708387a184a140a1a08182a0))).map Grid.toRows)
private def box17503_14_gram583_run0 : Option (Grid 11) := box17503_14_gram583_run0Rows.map Grid.ofRows
private theorem box17503_14_gram583_run0_eq : (box17503_14_gram581_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a28572859184708387a184a140a1a08182a0)) = box17503_14_gram583_run0 := by decide +kernel

private def box17503_14_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram583_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a285))).map Grid.toRows)
private def box17503_14_gram583_run8 : Option (Grid 11) := box17503_14_gram583_run8Rows.map Grid.ofRows
private theorem box17503_14_gram583_run8_eq : (box17503_14_gram583_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a285)) = box17503_14_gram583_run8 := by decide +kernel

private def box17503_14_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram583_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859184976292a19781725184a0))).map Grid.toRows)
private def box17503_14_gram583_run16 : Option (Grid 11) := box17503_14_gram583_run16Rows.map Grid.ofRows
private theorem box17503_14_gram583_run16_eq : (box17503_14_gram583_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859184976292a19781725184a0)) = box17503_14_gram583_run16 := by decide +kernel

private def box17503_14_gram583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram583_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_14_gram583_run24 : Option (Grid 11) := box17503_14_gram583_run24Rows.map Grid.ofRows
private theorem box17503_14_gram583_run24_eq : (box17503_14_gram583_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_14_gram583_run24 := by decide +kernel

private theorem box17503_14_gram583_run : box17503_14_gram581_right.bind (run row17503Orientation.signs 27 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a28572859184708387a184a140a1a08182a0) = box17503_14_gram583_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a28572859184708387a184a140a1a08182a0 box17503_14_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a285 box17503_14_gram583_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a2859184976292a19781725184a0 box17503_14_gram583_run16_eq (box17503_14_gram583_run24_eq)))

def box17503_14_gram583 : Tree 11 := .close 27 0x21a7219772969276a2859184976292a19781725184a082a021a0a98071a85187a0879276a28572859184708387a184a140a1a08182a0
private theorem box17503_14_gram583_checked : box17503_14_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram581_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram583_run (by decide +kernel)

def box17503_14_gram581 : Tree 11 := .split 13 0xa2859183904375a14381904182a0a2859384918484a140a182a0 8 10 (-89710961707705) box17503_14_gram582 box17503_14_gram583
private theorem box17503_14_gram581_checked : box17503_14_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram581_run box17503_14_gram581_left_eq box17503_14_gram581_right_eq box17503_14_gram582_checked box17503_14_gram583_checked

def box17503_14_gram579 : Tree 11 := .split 40 0x5187a28575a182a042a05187a285904375a1438182a05187a28575a184a184a082a040a17451a2515187a0879183708387a1938187a5918375a154a1904151a8518340a19381a08153a8a083a3818031 1 10 (65054350993799) box17503_14_gram580 box17503_14_gram581
private theorem box17503_14_gram579_checked : box17503_14_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram578_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram579_run box17503_14_gram579_left_eq box17503_14_gram579_right_eq box17503_14_gram580_checked box17503_14_gram581_checked

private def box17503_14_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram578_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031))).map Grid.toRows)
private def box17503_14_gram584_run0 : Option (Grid 11) := box17503_14_gram584_run0Rows.map Grid.ofRows
private theorem box17503_14_gram584_run0_eq : (box17503_14_gram578_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031)) = box17503_14_gram584_run0 := by decide +kernel

private theorem box17503_14_gram584_run : box17503_14_gram578_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031) = box17503_14_gram584_run0 :=
  box17503_14_gram584_run0_eq

private def box17503_14_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram584_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram584_left : Option (Grid 11) := box17503_14_gram584_leftRows.map Grid.ofRows
private theorem box17503_14_gram584_left_eq : splitChild? row17503Orientation.signs box17503_14_gram584_run0 0 0 1 10 (65054350993799) false = box17503_14_gram584_left := by decide +kernel

private def box17503_14_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram584_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram584_right : Option (Grid 11) := box17503_14_gram584_rightRows.map Grid.ofRows
private theorem box17503_14_gram584_right_eq : splitChild? row17503Orientation.signs box17503_14_gram584_run0 0 0 1 10 (65054350993799) true = box17503_14_gram584_right := by decide +kernel

private def box17503_14_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram584_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram585_run0 : Option (Grid 11) := box17503_14_gram585_run0Rows.map Grid.ofRows
private theorem box17503_14_gram585_run0_eq : (box17503_14_gram584_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram585_run0 := by decide +kernel

private theorem box17503_14_gram585_run : box17503_14_gram584_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram585_run0 :=
  box17503_14_gram585_run0_eq

private def box17503_14_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram585_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram585_left : Option (Grid 11) := box17503_14_gram585_leftRows.map Grid.ofRows
private theorem box17503_14_gram585_left_eq : splitChild? row17503Orientation.signs box17503_14_gram585_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram585_left := by decide +kernel

private def box17503_14_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram585_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram585_right : Option (Grid 11) := box17503_14_gram585_rightRows.map Grid.ofRows
private theorem box17503_14_gram585_right_eq : splitChild? row17503Orientation.signs box17503_14_gram585_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram585_right := by decide +kernel

private def box17503_14_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram585_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_14_gram586_run0 : Option (Grid 11) := box17503_14_gram586_run0Rows.map Grid.ofRows
private theorem box17503_14_gram586_run0_eq : (box17503_14_gram585_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381)) = box17503_14_gram586_run0 := by decide +kernel

private theorem box17503_14_gram586_run : box17503_14_gram585_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381) = box17503_14_gram586_run0 :=
  box17503_14_gram586_run0_eq

private def box17503_14_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram586_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram586_left : Option (Grid 11) := box17503_14_gram586_leftRows.map Grid.ofRows
private theorem box17503_14_gram586_left_eq : splitChild? row17503Orientation.signs box17503_14_gram586_run0 0 0 1 8 (188687280159868) false = box17503_14_gram586_left := by decide +kernel

private def box17503_14_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram586_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram586_right : Option (Grid 11) := box17503_14_gram586_rightRows.map Grid.ofRows
private theorem box17503_14_gram586_right_eq : splitChild? row17503Orientation.signs box17503_14_gram586_run0 0 0 1 8 (188687280159868) true = box17503_14_gram586_right := by decide +kernel

private def box17503_14_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram586_left.bind (run row17503Orientation.signs 8 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a850a8a0879184708387a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram587_run0 : Option (Grid 11) := box17503_14_gram587_run0Rows.map Grid.ofRows
private theorem box17503_14_gram587_run0_eq : (box17503_14_gram586_left.bind (run row17503Orientation.signs 8 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a850a8a0879184708387a184a1a0818031)) = box17503_14_gram587_run0 := by decide +kernel

private def box17503_14_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram587_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a8))).map Grid.toRows)
private def box17503_14_gram587_run8 : Option (Grid 11) := box17503_14_gram587_run8Rows.map Grid.ofRows
private theorem box17503_14_gram587_run8_eq : (box17503_14_gram587_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a8)) = box17503_14_gram587_run8 := by decide +kernel

private def box17503_14_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram587_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a251932142a021a0321021a992769384))).map Grid.toRows)
private def box17503_14_gram587_run16 : Option (Grid 11) := box17503_14_gram587_run16Rows.map Grid.ofRows
private theorem box17503_14_gram587_run16_eq : (box17503_14_gram587_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a251932142a021a0321021a992769384)) = box17503_14_gram587_run16 := by decide +kernel

private def box17503_14_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram587_run16.bind (run row17503Orientation.signs 3 0x943242a1a291))).map Grid.toRows)
private def box17503_14_gram587_run24 : Option (Grid 11) := box17503_14_gram587_run24Rows.map Grid.ofRows
private theorem box17503_14_gram587_run24_eq : (box17503_14_gram587_run16.bind (run row17503Orientation.signs 3 0x943242a1a291)) = box17503_14_gram587_run24 := by decide +kernel

private theorem box17503_14_gram587_run : box17503_14_gram586_left.bind (run row17503Orientation.signs 27 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a850a8a0879184708387a184a1a0818031) = box17503_14_gram587_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a850a8a0879184708387a184a1a0818031 box17503_14_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a8 box17503_14_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x943242a1a291a251932142a021a0321021a992769384 box17503_14_gram587_run16_eq (box17503_14_gram587_run24_eq)))

def box17503_14_gram587 : Tree 11 := .close 27 0x943242a1a291a251932142a021a0321021a99276938497a1a98143814081a2517251215051a850a8a0879184708387a184a1a0818031
private theorem box17503_14_gram587_checked : box17503_14_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram586_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram587_run (by decide +kernel)

private def box17503_14_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram586_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381a251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram588_run0 : Option (Grid 11) := box17503_14_gram588_run0Rows.map Grid.ofRows
private theorem box17503_14_gram588_run0_eq : (box17503_14_gram586_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381a251a94121a051a8918484a1a0818031)) = box17503_14_gram588_run0 := by decide +kernel

private def box17503_14_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram588_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381))).map Grid.toRows)
private def box17503_14_gram588_run8 : Option (Grid 11) := box17503_14_gram588_run8Rows.map Grid.ofRows
private theorem box17503_14_gram588_run8_eq : (box17503_14_gram588_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381)) = box17503_14_gram588_run8 := by decide +kernel

private def box17503_14_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram588_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251))).map Grid.toRows)
private def box17503_14_gram588_run16 : Option (Grid 11) := box17503_14_gram588_run16Rows.map Grid.ofRows
private theorem box17503_14_gram588_run16_eq : (box17503_14_gram588_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251)) = box17503_14_gram588_run16 := by decide +kernel

private def box17503_14_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram588_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1))).map Grid.toRows)
private def box17503_14_gram588_run24 : Option (Grid 11) := box17503_14_gram588_run24Rows.map Grid.ofRows
private theorem box17503_14_gram588_run24_eq : (box17503_14_gram588_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a072969276a285924391a242a1)) = box17503_14_gram588_run24 := by decide +kernel

private def box17503_14_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram588_run24.bind (run row17503Orientation.signs 4 0x976297a192a1a941))).map Grid.toRows)
private def box17503_14_gram588_run32 : Option (Grid 11) := box17503_14_gram588_run32Rows.map Grid.ofRows
private theorem box17503_14_gram588_run32_eq : (box17503_14_gram588_run24.bind (run row17503Orientation.signs 4 0x976297a192a1a941)) = box17503_14_gram588_run32 := by decide +kernel

private theorem box17503_14_gram588_run : box17503_14_gram586_right.bind (run row17503Orientation.signs 36 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381a251a94121a051a8918484a1a0818031) = box17503_14_gram588_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381a251a94121a051a8918484a1a0818031 box17503_14_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381 box17503_14_gram588_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251 box17503_14_gram588_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a1a941a92121a072969276a285924391a242a1 box17503_14_gram588_run24_eq (box17503_14_gram588_run32_eq))))

def box17503_14_gram588 : Tree 11 := .close 36 0x976297a192a1a941a92121a072969276a285924391a242a1a251725182a021a032109276a2857251425182a021a0938475a154a197814381a251a94121a051a8918484a1a0818031
private theorem box17503_14_gram588_checked : box17503_14_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram586_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram588_run (by decide +kernel)

def box17503_14_gram586 : Tree 11 := .split 8 0x87a187a575a1a25151a8518353a8a381 1 8 (188687280159868) box17503_14_gram587 box17503_14_gram588
private theorem box17503_14_gram586_checked : box17503_14_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram585_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram586_run box17503_14_gram586_left_eq box17503_14_gram586_right_eq box17503_14_gram587_checked box17503_14_gram588_checked

private def box17503_14_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram585_right.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1a25151a89384518353a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram589_run0 : Option (Grid 11) := box17503_14_gram589_run0Rows.map Grid.ofRows
private theorem box17503_14_gram589_run0_eq : (box17503_14_gram585_right.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1a25151a89384518353a884a1a381a081)) = box17503_14_gram589_run0 := by decide +kernel

private def box17503_14_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram589_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1))).map Grid.toRows)
private def box17503_14_gram589_run8 : Option (Grid 11) := box17503_14_gram589_run8Rows.map Grid.ofRows
private theorem box17503_14_gram589_run8_eq : (box17503_14_gram589_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1)) = box17503_14_gram589_run8 := by decide +kernel

private def box17503_14_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram589_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_14_gram589_run16 : Option (Grid 11) := box17503_14_gram589_run16Rows.map Grid.ofRows
private theorem box17503_14_gram589_run16_eq : (box17503_14_gram589_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_14_gram589_run16 := by decide +kernel

private def box17503_14_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram589_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a251))).map Grid.toRows)
private def box17503_14_gram589_run24 : Option (Grid 11) := box17503_14_gram589_run24Rows.map Grid.ofRows
private theorem box17503_14_gram589_run24_eq : (box17503_14_gram589_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a251)) = box17503_14_gram589_run24 := by decide +kernel

private def box17503_14_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram589_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram589_run32 : Option (Grid 11) := box17503_14_gram589_run32Rows.map Grid.ofRows
private theorem box17503_14_gram589_run32_eq : (box17503_14_gram589_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram589_run32 := by decide +kernel

private theorem box17503_14_gram589_run : box17503_14_gram585_right.bind (run row17503Orientation.signs 33 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1a25151a89384518353a884a1a381a081) = box17503_14_gram589_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1a25151a89384518353a884a1a381a081 box17503_14_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1 box17503_14_gram589_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a251 box17503_14_gram589_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a285425182a021a0a28582a0a251 box17503_14_gram589_run24_eq (box17503_14_gram589_run32_eq))))

private def box17503_14_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram589_run32 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram589_left : Option (Grid 11) := box17503_14_gram589_leftRows.map Grid.ofRows
private theorem box17503_14_gram589_left_eq : splitChild? row17503Orientation.signs box17503_14_gram589_run32 0 0 1 8 (188687280159868) false = box17503_14_gram589_left := by decide +kernel

private def box17503_14_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram589_run32 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram589_right : Option (Grid 11) := box17503_14_gram589_rightRows.map Grid.ofRows
private theorem box17503_14_gram589_right_eq : splitChild? row17503Orientation.signs box17503_14_gram589_run32 0 0 1 8 (188687280159868) true = box17503_14_gram589_right := by decide +kernel

private def box17503_14_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram589_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0))).map Grid.toRows)
private def box17503_14_gram590_run0 : Option (Grid 11) := box17503_14_gram590_run0Rows.map Grid.ofRows
private theorem box17503_14_gram590_run0_eq : (box17503_14_gram589_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0)) = box17503_14_gram590_run0 := by decide +kernel

private def box17503_14_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram590_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a05187a0879276a2859184))).map Grid.toRows)
private def box17503_14_gram590_run8 : Option (Grid 11) := box17503_14_gram590_run8Rows.map Grid.ofRows
private theorem box17503_14_gram590_run8_eq : (box17503_14_gram590_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a05187a0879276a2859184)) = box17503_14_gram590_run8 := by decide +kernel

private def box17503_14_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram590_run8.bind (run row17503Orientation.signs 5 0x976297a192a172a1a981))).map Grid.toRows)
private def box17503_14_gram590_run16 : Option (Grid 11) := box17503_14_gram590_run16Rows.map Grid.ofRows
private theorem box17503_14_gram590_run16_eq : (box17503_14_gram590_run8.bind (run row17503Orientation.signs 5 0x976297a192a172a1a981)) = box17503_14_gram590_run16 := by decide +kernel

private theorem box17503_14_gram590_run : box17503_14_gram589_left.bind (run row17503Orientation.signs 21 0x976297a192a172a1a981a251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0) = box17503_14_gram590_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a981a251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0 box17503_14_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a981a251a92121a05187a0879276a2859184 box17503_14_gram590_run8_eq (box17503_14_gram590_run16_eq))

def box17503_14_gram590 : Tree 11 := .close 21 0x976297a192a172a1a981a251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0
private theorem box17503_14_gram590_checked : box17503_14_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram589_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram590_run (by decide +kernel)

private def box17503_14_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram589_right.bind (run row17503Orientation.signs 8 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a2859384918484a14381a081803182a03210))).map Grid.toRows)
private def box17503_14_gram591_run0 : Option (Grid 11) := box17503_14_gram591_run0Rows.map Grid.ofRows
private theorem box17503_14_gram591_run0_eq : (box17503_14_gram589_right.bind (run row17503Orientation.signs 8 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a2859384918484a14381a081803182a03210)) = box17503_14_gram591_run0 := by decide +kernel

private def box17503_14_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram591_run0.bind (run row17503Orientation.signs 8 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a285))).map Grid.toRows)
private def box17503_14_gram591_run8 : Option (Grid 11) := box17503_14_gram591_run8Rows.map Grid.ofRows
private theorem box17503_14_gram591_run8_eq : (box17503_14_gram591_run0.bind (run row17503Orientation.signs 8 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a285)) = box17503_14_gram591_run8 := by decide +kernel

private def box17503_14_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram591_run8.bind (run row17503Orientation.signs 8 0x9142913242a121a0324042989276a285924342a1))).map Grid.toRows)
private def box17503_14_gram591_run16 : Option (Grid 11) := box17503_14_gram591_run16Rows.map Grid.ofRows
private theorem box17503_14_gram591_run16_eq : (box17503_14_gram591_run8.bind (run row17503Orientation.signs 8 0x9142913242a121a0324042989276a285924342a1)) = box17503_14_gram591_run16 := by decide +kernel

private def box17503_14_gram591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram591_run16.bind (run row17503Orientation.signs 2 0x91429132))).map Grid.toRows)
private def box17503_14_gram591_run24 : Option (Grid 11) := box17503_14_gram591_run24Rows.map Grid.ofRows
private theorem box17503_14_gram591_run24_eq : (box17503_14_gram591_run16.bind (run row17503Orientation.signs 2 0x91429132)) = box17503_14_gram591_run24 := by decide +kernel

private theorem box17503_14_gram591_run : box17503_14_gram589_right.bind (run row17503Orientation.signs 26 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a2859384918484a14381a081803182a03210) = box17503_14_gram591_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a2859384918484a14381a081803182a03210 box17503_14_gram591_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a285 box17503_14_gram591_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9142913242a121a0324042989276a285924342a1 box17503_14_gram591_run16_eq (box17503_14_gram591_run24_eq)))

def box17503_14_gram591 : Tree 11 := .close 26 0x9142913242a121a0324042989276a285924342a1978143814081725182a021a05187a2859384918484a14381a081803182a03210
private theorem box17503_14_gram591_checked : box17503_14_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram589_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram591_run (by decide +kernel)

def box17503_14_gram589 : Tree 11 := .split 33 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a087708387a19183875375a154a1a25151a89384518353a884a1a381a081 1 8 (188687280159868) box17503_14_gram590 box17503_14_gram591
private theorem box17503_14_gram589_checked : box17503_14_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram585_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram589_run box17503_14_gram589_left_eq box17503_14_gram589_right_eq box17503_14_gram590_checked box17503_14_gram591_checked

def box17503_14_gram585 : Tree 11 := .split 1 0xa041 8 10 (-89710961707705) box17503_14_gram586 box17503_14_gram589
private theorem box17503_14_gram585_checked : box17503_14_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram584_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram585_run box17503_14_gram585_left_eq box17503_14_gram585_right_eq box17503_14_gram586_checked box17503_14_gram589_checked

private def box17503_14_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram584_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram592_run0 : Option (Grid 11) := box17503_14_gram592_run0Rows.map Grid.ofRows
private theorem box17503_14_gram592_run0_eq : (box17503_14_gram584_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram592_run0 := by decide +kernel

private theorem box17503_14_gram592_run : box17503_14_gram584_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram592_run0 :=
  box17503_14_gram592_run0_eq

private def box17503_14_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram592_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram592_left : Option (Grid 11) := box17503_14_gram592_leftRows.map Grid.ofRows
private theorem box17503_14_gram592_left_eq : splitChild? row17503Orientation.signs box17503_14_gram592_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram592_left := by decide +kernel

private def box17503_14_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram592_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram592_right : Option (Grid 11) := box17503_14_gram592_rightRows.map Grid.ofRows
private theorem box17503_14_gram592_right_eq : splitChild? row17503Orientation.signs box17503_14_gram592_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram592_right := by decide +kernel

private def box17503_14_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram592_left.bind (run row17503Orientation.signs 3 0xa04153a8a381))).map Grid.toRows)
private def box17503_14_gram593_run0 : Option (Grid 11) := box17503_14_gram593_run0Rows.map Grid.ofRows
private theorem box17503_14_gram593_run0_eq : (box17503_14_gram592_left.bind (run row17503Orientation.signs 3 0xa04153a8a381)) = box17503_14_gram593_run0 := by decide +kernel

private theorem box17503_14_gram593_run : box17503_14_gram592_left.bind (run row17503Orientation.signs 3 0xa04153a8a381) = box17503_14_gram593_run0 :=
  box17503_14_gram593_run0_eq

private def box17503_14_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram593_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram593_left : Option (Grid 11) := box17503_14_gram593_leftRows.map Grid.ofRows
private theorem box17503_14_gram593_left_eq : splitChild? row17503Orientation.signs box17503_14_gram593_run0 0 0 1 8 (188687280159868) false = box17503_14_gram593_left := by decide +kernel

private def box17503_14_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram593_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram593_right : Option (Grid 11) := box17503_14_gram593_rightRows.map Grid.ofRows
private theorem box17503_14_gram593_right_eq : splitChild? row17503Orientation.signs box17503_14_gram593_run0 0 0 1 8 (188687280159868) true = box17503_14_gram593_right := by decide +kernel

private def box17503_14_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram593_left.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a850a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram594_run0 : Option (Grid 11) := box17503_14_gram594_run0Rows.map Grid.ofRows
private theorem box17503_14_gram594_run0_eq : (box17503_14_gram593_left.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a850a8918487a3518384a1a381a0818031)) = box17503_14_gram594_run0 := by decide +kernel

private def box17503_14_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram594_run0.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a8))).map Grid.toRows)
private def box17503_14_gram594_run8 : Option (Grid 11) := box17503_14_gram594_run8Rows.map Grid.ofRows
private theorem box17503_14_gram594_run8_eq : (box17503_14_gram594_run0.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a8)) = box17503_14_gram594_run8 := by decide +kernel

private def box17503_14_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram594_run8.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a59384))).map Grid.toRows)
private def box17503_14_gram594_run16 : Option (Grid 11) := box17503_14_gram594_run16Rows.map Grid.ofRows
private theorem box17503_14_gram594_run16_eq : (box17503_14_gram594_run8.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a59384)) = box17503_14_gram594_run16 := by decide +kernel

private def box17503_14_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram594_run16.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a1))).map Grid.toRows)
private def box17503_14_gram594_run24 : Option (Grid 11) := box17503_14_gram594_run24Rows.map Grid.ofRows
private theorem box17503_14_gram594_run24_eq : (box17503_14_gram594_run16.bind (run row17503Orientation.signs 8 0x943242a1a2515120321021a942989276a28597a192a1)) = box17503_14_gram594_run24 := by decide +kernel

private def box17503_14_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram594_run24.bind (run row17503Orientation.signs 3 0x943242a1a251))).map Grid.toRows)
private def box17503_14_gram594_run32 : Option (Grid 11) := box17503_14_gram594_run32Rows.map Grid.ofRows
private theorem box17503_14_gram594_run32_eq : (box17503_14_gram594_run24.bind (run row17503Orientation.signs 3 0x943242a1a251)) = box17503_14_gram594_run32 := by decide +kernel

private theorem box17503_14_gram594_run : box17503_14_gram593_left.bind (run row17503Orientation.signs 35 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a850a8918487a3518384a1a381a0818031) = box17503_14_gram594_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a850a8918487a3518384a1a381a0818031 box17503_14_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a8 box17503_14_gram594_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a59384 box17503_14_gram594_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x943242a1a2515120321021a942989276a28597a192a1 box17503_14_gram594_run24_eq (box17503_14_gram594_run32_eq))))

def box17503_14_gram594 : Tree 11 := .close 35 0x943242a1a2515120321021a942989276a28597a192a19781a2517251425182a021a082a5938487a175a154a1a9814381a251215051a850a8918487a3518384a1a381a0818031
private theorem box17503_14_gram594_checked : box17503_14_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram594_run (by decide +kernel)

private def box17503_14_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram593_right.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a890a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram595_run0 : Option (Grid 11) := box17503_14_gram595_run0Rows.map Grid.ofRows
private theorem box17503_14_gram595_run0_eq : (box17503_14_gram593_right.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a890a850a8918484a140a1a381a0818031)) = box17503_14_gram595_run0 := by decide +kernel

private def box17503_14_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram595_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a8))).map Grid.toRows)
private def box17503_14_gram595_run8 : Option (Grid 11) := box17503_14_gram595_run8Rows.map Grid.ofRows
private theorem box17503_14_gram595_run8_eq : (box17503_14_gram595_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a8)) = box17503_14_gram595_run8 := by decide +kernel

private def box17503_14_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram595_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a8938490845183))).map Grid.toRows)
private def box17503_14_gram595_run16 : Option (Grid 11) := box17503_14_gram595_run16Rows.map Grid.ofRows
private theorem box17503_14_gram595_run16_eq : (box17503_14_gram595_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a8938490845183)) = box17503_14_gram595_run16 := by decide +kernel

private def box17503_14_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram595_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a1))).map Grid.toRows)
private def box17503_14_gram595_run24 : Option (Grid 11) := box17503_14_gram595_run24Rows.map Grid.ofRows
private theorem box17503_14_gram595_run24_eq : (box17503_14_gram595_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a1)) = box17503_14_gram595_run24 := by decide +kernel

private def box17503_14_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram595_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276))).map Grid.toRows)
private def box17503_14_gram595_run32 : Option (Grid 11) := box17503_14_gram595_run32Rows.map Grid.ofRows
private theorem box17503_14_gram595_run32_eq : (box17503_14_gram595_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276)) = box17503_14_gram595_run32 := by decide +kernel

private def box17503_14_gram595_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram595_run32.bind (run row17503Orientation.signs 7 0xa941a921918021303210329491a2))).map Grid.toRows)
private def box17503_14_gram595_run40 : Option (Grid 11) := box17503_14_gram595_run40Rows.map Grid.ofRows
private theorem box17503_14_gram595_run40_eq : (box17503_14_gram595_run32.bind (run row17503Orientation.signs 7 0xa941a921918021303210329491a2)) = box17503_14_gram595_run40 := by decide +kernel

private theorem box17503_14_gram595_run : box17503_14_gram593_right.bind (run row17503Orientation.signs 47 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a890a850a8918484a140a1a381a0818031) = box17503_14_gram595_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a890a850a8918484a140a1a381a0818031 box17503_14_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a8 box17503_14_gram595_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a8938490845183 box17503_14_gram595_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a1 box17503_14_gram595_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276 box17503_14_gram595_run32_eq (box17503_14_gram595_run40_eq)))))

def box17503_14_gram595 : Tree 11 := .close 47 0xa941a921918021303210329491a290a2905292a142a1a251502121a09276a2517251425121a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a891a851a890a850a8918484a140a1a381a0818031
private theorem box17503_14_gram595_checked : box17503_14_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram595_run (by decide +kernel)

def box17503_14_gram593 : Tree 11 := .split 3 0xa04153a8a381 1 8 (188687280159868) box17503_14_gram594 box17503_14_gram595
private theorem box17503_14_gram593_checked : box17503_14_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram592_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram593_run box17503_14_gram593_left_eq box17503_14_gram593_right_eq box17503_14_gram594_checked box17503_14_gram595_checked

private def box17503_14_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram592_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_14_gram596_run0 : Option (Grid 11) := box17503_14_gram596_run0Rows.map Grid.ofRows
private theorem box17503_14_gram596_run0_eq : (box17503_14_gram592_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a151a8518353a8a381)) = box17503_14_gram596_run0 := by decide +kernel

private def box17503_14_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram596_run0.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_14_gram596_run8 : Option (Grid 11) := box17503_14_gram596_run8Rows.map Grid.ofRows
private theorem box17503_14_gram596_run8_eq : (box17503_14_gram596_run0.bind (run row17503Orientation.signs 1 0xa087)) = box17503_14_gram596_run8 := by decide +kernel

private theorem box17503_14_gram596_run : box17503_14_gram592_right.bind (run row17503Orientation.signs 9 0xa087708387a187a575a151a8518353a8a381) = box17503_14_gram596_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa087708387a187a575a151a8518353a8a381 box17503_14_gram596_run0_eq (box17503_14_gram596_run8_eq)

private def box17503_14_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram596_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram596_left : Option (Grid 11) := box17503_14_gram596_leftRows.map Grid.ofRows
private theorem box17503_14_gram596_left_eq : splitChild? row17503Orientation.signs box17503_14_gram596_run8 0 0 1 8 (188687280159868) false = box17503_14_gram596_left := by decide +kernel

private def box17503_14_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram596_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram596_right : Option (Grid 11) := box17503_14_gram596_rightRows.map Grid.ofRows
private theorem box17503_14_gram596_right_eq : splitChild? row17503Orientation.signs box17503_14_gram596_run8 0 0 1 8 (188687280159868) true = box17503_14_gram596_right := by decide +kernel

private def box17503_14_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram596_left.bind (run row17503Orientation.signs 8 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a850a8a0879384918487a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram597_run0 : Option (Grid 11) := box17503_14_gram597_run0Rows.map Grid.ofRows
private theorem box17503_14_gram597_run0_eq : (box17503_14_gram596_left.bind (run row17503Orientation.signs 8 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a850a8a0879384918487a184a1a0818031)) = box17503_14_gram597_run0 := by decide +kernel

private def box17503_14_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram597_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a8))).map Grid.toRows)
private def box17503_14_gram597_run8 : Option (Grid 11) := box17503_14_gram597_run8Rows.map Grid.ofRows
private theorem box17503_14_gram597_run8_eq : (box17503_14_gram597_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a8)) = box17503_14_gram597_run8 := by decide +kernel

private def box17503_14_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram597_run8.bind (run row17503Orientation.signs 8 0x8094905292a121a09276954397a154a1a981))).map Grid.toRows)
private def box17503_14_gram597_run16 : Option (Grid 11) := box17503_14_gram597_run16Rows.map Grid.ofRows
private theorem box17503_14_gram597_run16_eq : (box17503_14_gram597_run8.bind (run row17503Orientation.signs 8 0x8094905292a121a09276954397a154a1a981)) = box17503_14_gram597_run16 := by decide +kernel

private def box17503_14_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram597_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram597_run24 : Option (Grid 11) := box17503_14_gram597_run24Rows.map Grid.ofRows
private theorem box17503_14_gram597_run24_eq : (box17503_14_gram597_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram597_run24 := by decide +kernel

private theorem box17503_14_gram597_run : box17503_14_gram596_left.bind (run row17503Orientation.signs 25 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a850a8a0879384918487a184a1a0818031) = box17503_14_gram597_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a850a8a0879384918487a184a1a0818031 box17503_14_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a8 box17503_14_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a121a09276954397a154a1a981 box17503_14_gram597_run16_eq (box17503_14_gram597_run24_eq)))

def box17503_14_gram597 : Tree 11 := .close 25 0x8094905292a121a09276954397a154a1a981978143814081a25172519031215051a850a8a0879384918487a184a1a0818031
private theorem box17503_14_gram597_checked : box17503_14_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram596_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram597_run (by decide +kernel)

private def box17503_14_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram596_right.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0938454a14381a25151a884a1a0818031))).map Grid.toRows)
private def box17503_14_gram598_run0 : Option (Grid 11) := box17503_14_gram598_run0Rows.map Grid.ofRows
private theorem box17503_14_gram598_run0_eq : (box17503_14_gram596_right.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0938454a14381a25151a884a1a0818031)) = box17503_14_gram598_run0 := by decide +kernel

private def box17503_14_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram598_run0.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0))).map Grid.toRows)
private def box17503_14_gram598_run8 : Option (Grid 11) := box17503_14_gram598_run8Rows.map Grid.ofRows
private theorem box17503_14_gram598_run8_eq : (box17503_14_gram598_run0.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0)) = box17503_14_gram598_run8 := by decide +kernel

private def box17503_14_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram598_run8.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0))).map Grid.toRows)
private def box17503_14_gram598_run16 : Option (Grid 11) := box17503_14_gram598_run16Rows.map Grid.ofRows
private theorem box17503_14_gram598_run16_eq : (box17503_14_gram598_run8.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0)) = box17503_14_gram598_run16 := by decide +kernel

private def box17503_14_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram598_run16.bind (run row17503Orientation.signs 6 0x53a87296a285924342a1a321))).map Grid.toRows)
private def box17503_14_gram598_run24 : Option (Grid 11) := box17503_14_gram598_run24Rows.map Grid.ofRows
private theorem box17503_14_gram598_run24_eq : (box17503_14_gram598_run16.bind (run row17503Orientation.signs 6 0x53a87296a285924342a1a321)) = box17503_14_gram598_run24 := by decide +kernel

private theorem box17503_14_gram598_run : box17503_14_gram596_right.bind (run row17503Orientation.signs 30 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0938454a14381a25151a884a1a0818031) = box17503_14_gram598_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0938454a14381a25151a884a1a0818031 box17503_14_gram598_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0 box17503_14_gram598_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0 box17503_14_gram598_run16_eq (box17503_14_gram598_run24_eq)))

private def box17503_14_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram598_run24 0 0 1 10 (71218503672275) false).map Grid.toRows)
private def box17503_14_gram598_left : Option (Grid 11) := box17503_14_gram598_leftRows.map Grid.ofRows
private theorem box17503_14_gram598_left_eq : splitChild? row17503Orientation.signs box17503_14_gram598_run24 0 0 1 10 (71218503672275) false = box17503_14_gram598_left := by decide +kernel

private def box17503_14_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram598_run24 0 0 1 10 (71218503672275) true).map Grid.toRows)
private def box17503_14_gram598_right : Option (Grid 11) := box17503_14_gram598_rightRows.map Grid.ofRows
private theorem box17503_14_gram598_right_eq : splitChild? row17503Orientation.signs box17503_14_gram598_run24 0 0 1 10 (71218503672275) true = box17503_14_gram598_right := by decide +kernel

private def box17503_14_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram598_left.bind (run row17503Orientation.signs 8 0x21a72197729692769785918495439243976287a175a184a154a172a142a1))).map Grid.toRows)
private def box17503_14_gram599_run0 : Option (Grid 11) := box17503_14_gram599_run0Rows.map Grid.ofRows
private theorem box17503_14_gram599_run0_eq : (box17503_14_gram598_left.bind (run row17503Orientation.signs 8 0x21a72197729692769785918495439243976287a175a184a154a172a142a1)) = box17503_14_gram599_run0 := by decide +kernel

private def box17503_14_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram599_run0.bind (run row17503Orientation.signs 7 0x21a7219772969276978591849543))).map Grid.toRows)
private def box17503_14_gram599_run8 : Option (Grid 11) := box17503_14_gram599_run8Rows.map Grid.ofRows
private theorem box17503_14_gram599_run8_eq : (box17503_14_gram599_run0.bind (run row17503Orientation.signs 7 0x21a7219772969276978591849543)) = box17503_14_gram599_run8 := by decide +kernel

private theorem box17503_14_gram599_run : box17503_14_gram598_left.bind (run row17503Orientation.signs 15 0x21a72197729692769785918495439243976287a175a184a154a172a142a1) = box17503_14_gram599_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a72197729692769785918495439243976287a175a184a154a172a142a1 box17503_14_gram599_run0_eq (box17503_14_gram599_run8_eq)

def box17503_14_gram599 : Tree 11 := .close 15 0x21a72197729692769785918495439243976287a175a184a154a172a142a1
private theorem box17503_14_gram599_checked : box17503_14_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram598_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram599_run (by decide +kernel)

private def box17503_14_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram598_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a0429892769785a2859184954375a184a154a182a172a1a08182a0))).map Grid.toRows)
private def box17503_14_gram600_run0 : Option (Grid 11) := box17503_14_gram600_run0Rows.map Grid.ofRows
private theorem box17503_14_gram600_run0_eq : (box17503_14_gram598_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a0429892769785a2859184954375a184a154a182a172a1a08182a0)) = box17503_14_gram600_run0 := by decide +kernel

private def box17503_14_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram600_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a0429892769785a2859184))).map Grid.toRows)
private def box17503_14_gram600_run8 : Option (Grid 11) := box17503_14_gram600_run8Rows.map Grid.ofRows
private theorem box17503_14_gram600_run8_eq : (box17503_14_gram600_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a0429892769785a2859184)) = box17503_14_gram600_run8 := by decide +kernel

private def box17503_14_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram600_run8.bind (run row17503Orientation.signs 3 0xa94292a142a1))).map Grid.toRows)
private def box17503_14_gram600_run16 : Option (Grid 11) := box17503_14_gram600_run16Rows.map Grid.ofRows
private theorem box17503_14_gram600_run16_eq : (box17503_14_gram600_run8.bind (run row17503Orientation.signs 3 0xa94292a142a1)) = box17503_14_gram600_run16 := by decide +kernel

private theorem box17503_14_gram600_run : box17503_14_gram598_right.bind (run row17503Orientation.signs 19 0xa94292a142a1a941a92121a0429892769785a2859184954375a184a154a182a172a1a08182a0) = box17503_14_gram600_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa94292a142a1a941a92121a0429892769785a2859184954375a184a154a182a172a1a08182a0 box17503_14_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a142a1a941a92121a0429892769785a2859184 box17503_14_gram600_run8_eq (box17503_14_gram600_run16_eq))

def box17503_14_gram600 : Tree 11 := .close 19 0xa94292a142a1a941a92121a0429892769785a2859184954375a184a154a182a172a1a08182a0
private theorem box17503_14_gram600_checked : box17503_14_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram598_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram600_run (by decide +kernel)

def box17503_14_gram598 : Tree 11 := .split 30 0x53a87296a285924342a1a32182a021a03210a28582a021a0a28582a0a28582a0a28582a0a285425182a021a0938454a14381a25151a884a1a0818031 1 10 (71218503672275) box17503_14_gram599 box17503_14_gram600
private theorem box17503_14_gram598_checked : box17503_14_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram596_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram598_run box17503_14_gram598_left_eq box17503_14_gram598_right_eq box17503_14_gram599_checked box17503_14_gram600_checked

def box17503_14_gram596 : Tree 11 := .split 9 0xa087708387a187a575a151a8518353a8a381 1 8 (188687280159868) box17503_14_gram597 box17503_14_gram598
private theorem box17503_14_gram596_checked : box17503_14_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram592_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram596_run box17503_14_gram596_left_eq box17503_14_gram596_right_eq box17503_14_gram597_checked box17503_14_gram598_checked

def box17503_14_gram592 : Tree 11 := .split 1 0xa371 8 10 (-89710961707705) box17503_14_gram593 box17503_14_gram596
private theorem box17503_14_gram592_checked : box17503_14_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram584_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram592_run box17503_14_gram592_left_eq box17503_14_gram592_right_eq box17503_14_gram593_checked box17503_14_gram596_checked

def box17503_14_gram584 : Tree 11 := .split 5 0x4031438184a184318031 1 10 (65054350993799) box17503_14_gram585 box17503_14_gram592
private theorem box17503_14_gram584_checked : box17503_14_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram584_run box17503_14_gram584_left_eq box17503_14_gram584_right_eq box17503_14_gram585_checked box17503_14_gram592_checked

def box17503_14_gram578 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram579 box17503_14_gram584
private theorem box17503_14_gram578_checked : box17503_14_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram577_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram578_run box17503_14_gram578_left_eq box17503_14_gram578_right_eq box17503_14_gram579_checked box17503_14_gram584_checked

private theorem box17503_14_gram601_run : box17503_14_gram577_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram577_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram577_right

private def box17503_14_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram577_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram601_left : Option (Grid 11) := box17503_14_gram601_leftRows.map Grid.ofRows
private theorem box17503_14_gram601_left_eq : splitChild? row17503Orientation.signs box17503_14_gram577_right 0 0 1 8 (176708850399454) false = box17503_14_gram601_left := by decide +kernel

private def box17503_14_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram577_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram601_right : Option (Grid 11) := box17503_14_gram601_rightRows.map Grid.ofRows
private theorem box17503_14_gram601_right_eq : splitChild? row17503Orientation.signs box17503_14_gram577_right 0 0 1 8 (176708850399454) true = box17503_14_gram601_right := by decide +kernel

private def box17503_14_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram601_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8918351839381a08153a8a083a3818031))).map Grid.toRows)
private def box17503_14_gram602_run0 : Option (Grid 11) := box17503_14_gram602_run0Rows.map Grid.ofRows
private theorem box17503_14_gram602_run0_eq : (box17503_14_gram601_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8918351839381a08153a8a083a3818031)) = box17503_14_gram602_run0 := by decide +kernel

private def box17503_14_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram602_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8))).map Grid.toRows)
private def box17503_14_gram602_run8 : Option (Grid 11) := box17503_14_gram602_run8Rows.map Grid.ofRows
private theorem box17503_14_gram602_run8_eq : (box17503_14_gram602_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8)) = box17503_14_gram602_run8 := by decide +kernel

private def box17503_14_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram602_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a1))).map Grid.toRows)
private def box17503_14_gram602_run16 : Option (Grid 11) := box17503_14_gram602_run16Rows.map Grid.ofRows
private theorem box17503_14_gram602_run16_eq : (box17503_14_gram602_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a1)) = box17503_14_gram602_run16 := by decide +kernel

private def box17503_14_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram602_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a8))).map Grid.toRows)
private def box17503_14_gram602_run24 : Option (Grid 11) := box17503_14_gram602_run24Rows.map Grid.ofRows
private theorem box17503_14_gram602_run24_eq : (box17503_14_gram602_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a8)) = box17503_14_gram602_run24 := by decide +kernel

private def box17503_14_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram602_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a974))).map Grid.toRows)
private def box17503_14_gram602_run32 : Option (Grid 11) := box17503_14_gram602_run32Rows.map Grid.ofRows
private theorem box17503_14_gram602_run32_eq : (box17503_14_gram602_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a974)) = box17503_14_gram602_run32 := by decide +kernel

private def box17503_14_gram602_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram602_run32.bind (run row17503Orientation.signs 7 0xa94292a142a1a291a2514251a921))).map Grid.toRows)
private def box17503_14_gram602_run40 : Option (Grid 11) := box17503_14_gram602_run40Rows.map Grid.ofRows
private theorem box17503_14_gram602_run40_eq : (box17503_14_gram602_run32.bind (run row17503Orientation.signs 7 0xa94292a142a1a291a2514251a921)) = box17503_14_gram602_run40 := by decide +kernel

private theorem box17503_14_gram602_run : box17503_14_gram601_left.bind (run row17503Orientation.signs 47 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8918351839381a08153a8a083a3818031) = box17503_14_gram602_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8918351839381a08153a8a083a3818031 box17503_14_gram602_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8 box17503_14_gram602_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a1 box17503_14_gram602_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a8 box17503_14_gram602_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a974 box17503_14_gram602_run32_eq (box17503_14_gram602_run40_eq)))))

def box17503_14_gram602 : Tree 11 := .close 47 0xa94292a142a1a291a2514251a92121a021a951874296927672859184a97475a184a174a19781a25182a021a075a871a884a7a1875187a087708387a175a17451a25171a8518787a575a154a151a8918351839381a08153a8a083a3818031
private theorem box17503_14_gram602_checked : box17503_14_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram601_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram602_run (by decide +kernel)

private def box17503_14_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram601_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_14_gram603_run0 : Option (Grid 11) := box17503_14_gram603_run0Rows.map Grid.ofRows
private theorem box17503_14_gram603_run0_eq : (box17503_14_gram601_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_14_gram603_run0 := by decide +kernel

private theorem box17503_14_gram603_run : box17503_14_gram601_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_14_gram603_run0 :=
  box17503_14_gram603_run0_eq

private def box17503_14_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram603_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram603_left : Option (Grid 11) := box17503_14_gram603_leftRows.map Grid.ofRows
private theorem box17503_14_gram603_left_eq : splitChild? row17503Orientation.signs box17503_14_gram603_run0 0 0 1 10 (65054350993799) false = box17503_14_gram603_left := by decide +kernel

private def box17503_14_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram603_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram603_right : Option (Grid 11) := box17503_14_gram603_rightRows.map Grid.ofRows
private theorem box17503_14_gram603_right_eq : splitChild? row17503Orientation.signs box17503_14_gram603_run0 0 0 1 10 (65054350993799) true = box17503_14_gram603_right := by decide +kernel

private def box17503_14_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram603_left.bind (run row17503Orientation.signs 7 0x5183438153a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram604_run0 : Option (Grid 11) := box17503_14_gram604_run0Rows.map Grid.ofRows
private theorem box17503_14_gram604_run0_eq : (box17503_14_gram603_left.bind (run row17503Orientation.signs 7 0x5183438153a887a384a1a381a081)) = box17503_14_gram604_run0 := by decide +kernel

private theorem box17503_14_gram604_run : box17503_14_gram603_left.bind (run row17503Orientation.signs 7 0x5183438153a887a384a1a381a081) = box17503_14_gram604_run0 :=
  box17503_14_gram604_run0_eq

private def box17503_14_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram604_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram604_left : Option (Grid 11) := box17503_14_gram604_leftRows.map Grid.ofRows
private theorem box17503_14_gram604_left_eq : splitChild? row17503Orientation.signs box17503_14_gram604_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram604_left := by decide +kernel

private def box17503_14_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram604_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram604_right : Option (Grid 11) := box17503_14_gram604_rightRows.map Grid.ofRows
private theorem box17503_14_gram604_right_eq : splitChild? row17503Orientation.signs box17503_14_gram604_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram604_right := by decide +kernel

private def box17503_14_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram604_left.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381a25175a871a851a89184708387a184a1))).map Grid.toRows)
private def box17503_14_gram605_run0 : Option (Grid 11) := box17503_14_gram605_run0Rows.map Grid.ofRows
private theorem box17503_14_gram605_run0_eq : (box17503_14_gram604_left.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381a25175a871a851a89184708387a184a1)) = box17503_14_gram605_run0 := by decide +kernel

private def box17503_14_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram605_run0.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381))).map Grid.toRows)
private def box17503_14_gram605_run8 : Option (Grid 11) := box17503_14_gram605_run8Rows.map Grid.ofRows
private theorem box17503_14_gram605_run8_eq : (box17503_14_gram605_run0.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381)) = box17503_14_gram605_run8 := by decide +kernel

private def box17503_14_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram605_run8.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a1))).map Grid.toRows)
private def box17503_14_gram605_run16 : Option (Grid 11) := box17503_14_gram605_run16Rows.map Grid.ofRows
private theorem box17503_14_gram605_run16_eq : (box17503_14_gram605_run8.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a1)) = box17503_14_gram605_run16 := by decide +kernel

private def box17503_14_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram605_run16.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251))).map Grid.toRows)
private def box17503_14_gram605_run24 : Option (Grid 11) := box17503_14_gram605_run24Rows.map Grid.ofRows
private theorem box17503_14_gram605_run24_eq : (box17503_14_gram605_run16.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251)) = box17503_14_gram605_run24 := by decide +kernel

private def box17503_14_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram605_run24.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a0))).map Grid.toRows)
private def box17503_14_gram605_run32 : Option (Grid 11) := box17503_14_gram605_run32Rows.map Grid.ofRows
private theorem box17503_14_gram605_run32_eq : (box17503_14_gram605_run24.bind (run row17503Orientation.signs 8 0x7296728597a475a192a1a251a92182a0)) = box17503_14_gram605_run32 := by decide +kernel

private theorem box17503_14_gram605_run : box17503_14_gram604_left.bind (run row17503Orientation.signs 40 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381a25175a871a851a89184708387a184a1) = box17503_14_gram605_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381a25175a871a851a89184708387a184a1 box17503_14_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381 box17503_14_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a1 box17503_14_gram605_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251 box17503_14_gram605_run24_eq (box17503_14_gram605_run32_eq))))

def box17503_14_gram605 : Tree 11 := .close 40 0x7296728597a475a192a1a251a92182a021a0a98051879276728575a19781a251904182a021a0a25121a05187918375a140a1a25121a0a087938474a174814381a25175a871a851a89184708387a184a1
private theorem box17503_14_gram605_checked : box17503_14_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram604_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram605_run (by decide +kernel)

private def box17503_14_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram604_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381))).map Grid.toRows)
private def box17503_14_gram606_run0 : Option (Grid 11) := box17503_14_gram606_run0Rows.map Grid.ofRows
private theorem box17503_14_gram606_run0_eq : (box17503_14_gram604_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381)) = box17503_14_gram606_run0 := by decide +kernel

private def box17503_14_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram606_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a8))).map Grid.toRows)
private def box17503_14_gram606_run8 : Option (Grid 11) := box17503_14_gram606_run8Rows.map Grid.ofRows
private theorem box17503_14_gram606_run8_eq : (box17503_14_gram606_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a8)) = box17503_14_gram606_run8 := by decide +kernel

private def box17503_14_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram606_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a087))).map Grid.toRows)
private def box17503_14_gram606_run16 : Option (Grid 11) := box17503_14_gram606_run16Rows.map Grid.ofRows
private theorem box17503_14_gram606_run16_eq : (box17503_14_gram606_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a087)) = box17503_14_gram606_run16 := by decide +kernel

private def box17503_14_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram606_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371))).map Grid.toRows)
private def box17503_14_gram606_run24 : Option (Grid 11) := box17503_14_gram606_run24Rows.map Grid.ofRows
private theorem box17503_14_gram606_run24_eq : (box17503_14_gram606_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371)) = box17503_14_gram606_run24 := by decide +kernel

private def box17503_14_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram606_run24.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9508792767285))).map Grid.toRows)
private def box17503_14_gram606_run32 : Option (Grid 11) := box17503_14_gram606_run32Rows.map Grid.ofRows
private theorem box17503_14_gram606_run32_eq : (box17503_14_gram606_run24.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9508792767285)) = box17503_14_gram606_run32 := by decide +kernel

private theorem box17503_14_gram606_run : box17503_14_gram604_right.bind (run row17503Orientation.signs 40 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381) = box17503_14_gram606_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381 box17503_14_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a8 box17503_14_gram606_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a087 box17503_14_gram606_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371 box17503_14_gram606_run24_eq (box17503_14_gram606_run32_eq))))

def box17503_14_gram606 : Tree 11 := .close 40 0xa25121a05120a21021a95087927672859184a974a08375a184a174a19781a371a25182a021a071a884a781a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381
private theorem box17503_14_gram606_checked : box17503_14_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram604_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram606_run (by decide +kernel)

def box17503_14_gram604 : Tree 11 := .split 7 0x5183438153a887a384a1a381a081 8 10 (-65054350993799) box17503_14_gram605 box17503_14_gram606
private theorem box17503_14_gram604_checked : box17503_14_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram603_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram604_run box17503_14_gram604_left_eq box17503_14_gram604_right_eq box17503_14_gram605_checked box17503_14_gram606_checked

private theorem box17503_14_gram607_run : box17503_14_gram603_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram603_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram603_right

private def box17503_14_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram603_right 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram607_left : Option (Grid 11) := box17503_14_gram607_leftRows.map Grid.ofRows
private theorem box17503_14_gram607_left_eq : splitChild? row17503Orientation.signs box17503_14_gram603_right 0 0 8 10 (-65054350993799) false = box17503_14_gram607_left := by decide +kernel

private def box17503_14_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram603_right 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram607_right : Option (Grid 11) := box17503_14_gram607_rightRows.map Grid.ofRows
private theorem box17503_14_gram607_right_eq : splitChild? row17503Orientation.signs box17503_14_gram603_right 0 0 8 10 (-65054350993799) true = box17503_14_gram607_right := by decide +kernel

private def box17503_14_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram607_left.bind (run row17503Orientation.signs 8 0xa087708387a187a5918375a151a8518353a8a381a081))).map Grid.toRows)
private def box17503_14_gram608_run0 : Option (Grid 11) := box17503_14_gram608_run0Rows.map Grid.ofRows
private theorem box17503_14_gram608_run0_eq : (box17503_14_gram607_left.bind (run row17503Orientation.signs 8 0xa087708387a187a5918375a151a8518353a8a381a081)) = box17503_14_gram608_run0 := by decide +kernel

private def box17503_14_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram608_run0.bind (run row17503Orientation.signs 3 0xa087708387a1))).map Grid.toRows)
private def box17503_14_gram608_run8 : Option (Grid 11) := box17503_14_gram608_run8Rows.map Grid.ofRows
private theorem box17503_14_gram608_run8_eq : (box17503_14_gram608_run0.bind (run row17503Orientation.signs 3 0xa087708387a1)) = box17503_14_gram608_run8 := by decide +kernel

private theorem box17503_14_gram608_run : box17503_14_gram607_left.bind (run row17503Orientation.signs 11 0xa087708387a187a5918375a151a8518353a8a381a081) = box17503_14_gram608_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa087708387a187a5918375a151a8518353a8a381a081 box17503_14_gram608_run0_eq (box17503_14_gram608_run8_eq)

private def box17503_14_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram608_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram608_left : Option (Grid 11) := box17503_14_gram608_leftRows.map Grid.ofRows
private theorem box17503_14_gram608_left_eq : splitChild? row17503Orientation.signs box17503_14_gram608_run8 0 0 1 8 (188687280159868) false = box17503_14_gram608_left := by decide +kernel

private def box17503_14_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram608_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram608_right : Option (Grid 11) := box17503_14_gram608_rightRows.map Grid.ofRows
private theorem box17503_14_gram608_right_eq : splitChild? row17503Orientation.signs box17503_14_gram608_run8 0 0 1 8 (188687280159868) true = box17503_14_gram608_right := by decide +kernel

private def box17503_14_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram608_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a08791849183708387a184a19381a0818031))).map Grid.toRows)
private def box17503_14_gram609_run0 : Option (Grid 11) := box17503_14_gram609_run0Rows.map Grid.ofRows
private theorem box17503_14_gram609_run0_eq : (box17503_14_gram608_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a08791849183708387a184a19381a0818031)) = box17503_14_gram609_run0 := by decide +kernel

private def box17503_14_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram609_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a087))).map Grid.toRows)
private def box17503_14_gram609_run8 : Option (Grid 11) := box17503_14_gram609_run8Rows.map Grid.ofRows
private theorem box17503_14_gram609_run8_eq : (box17503_14_gram609_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a087)) = box17503_14_gram609_run8 := by decide +kernel

private def box17503_14_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram609_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a9927697a1a981))).map Grid.toRows)
private def box17503_14_gram609_run16 : Option (Grid 11) := box17503_14_gram609_run16Rows.map Grid.ofRows
private theorem box17503_14_gram609_run16_eq : (box17503_14_gram609_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a9927697a1a981)) = box17503_14_gram609_run16 := by decide +kernel

private theorem box17503_14_gram609_run : box17503_14_gram608_left.bind (run row17503Orientation.signs 24 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a08791849183708387a184a19381a0818031) = box17503_14_gram609_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a08791849183708387a184a19381a0818031 box17503_14_gram609_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a087 box17503_14_gram609_run8_eq (box17503_14_gram609_run16_eq))

def box17503_14_gram609 : Tree 11 := .close 24 0x8051502121a0512021a9927697a1a9819781a2517251215075a851a850a8a08791849183708387a184a19381a0818031
private theorem box17503_14_gram609_checked : box17503_14_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram608_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram609_run (by decide +kernel)

private def box17503_14_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram608_right.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251215051a870a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram610_run0 : Option (Grid 11) := box17503_14_gram610_run0Rows.map Grid.ofRows
private theorem box17503_14_gram610_run0_eq : (box17503_14_gram608_right.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251215051a870a850a8918484a1a0818031)) = box17503_14_gram610_run0 := by decide +kernel

private def box17503_14_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram610_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251))).map Grid.toRows)
private def box17503_14_gram610_run8 : Option (Grid 11) := box17503_14_gram610_run8Rows.map Grid.ofRows
private theorem box17503_14_gram610_run8_eq : (box17503_14_gram610_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251)) = box17503_14_gram610_run8 := by decide +kernel

private def box17503_14_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram610_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a2859183))).map Grid.toRows)
private def box17503_14_gram610_run16 : Option (Grid 11) := box17503_14_gram610_run16Rows.map Grid.ofRows
private theorem box17503_14_gram610_run16_eq : (box17503_14_gram610_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a2859183)) = box17503_14_gram610_run16 := by decide +kernel

private def box17503_14_gram610_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram610_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172514251))).map Grid.toRows)
private def box17503_14_gram610_run24 : Option (Grid 11) := box17503_14_gram610_run24Rows.map Grid.ofRows
private theorem box17503_14_gram610_run24_eq : (box17503_14_gram610_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172514251)) = box17503_14_gram610_run24 := by decide +kernel

private def box17503_14_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram610_run24.bind (run row17503Orientation.signs 3 0x9183934242a1))).map Grid.toRows)
private def box17503_14_gram610_run32 : Option (Grid 11) := box17503_14_gram610_run32Rows.map Grid.ofRows
private theorem box17503_14_gram610_run32_eq : (box17503_14_gram610_run24.bind (run row17503Orientation.signs 3 0x9183934242a1)) = box17503_14_gram610_run32 := by decide +kernel

private theorem box17503_14_gram610_run : box17503_14_gram608_right.bind (run row17503Orientation.signs 35 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251215051a870a850a8918484a1a0818031) = box17503_14_gram610_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251215051a870a850a8918484a1a0818031 box17503_14_gram610_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251 box17503_14_gram610_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a2859183 box17503_14_gram610_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9183934242a121a0324042989276a28592a172514251 box17503_14_gram610_run24_eq (box17503_14_gram610_run32_eq))))

def box17503_14_gram610 : Tree 11 := .close 35 0x9183934242a121a0324042989276a28592a17251425182a021a0a2859781a94182a0a285918382a0a087938475a154a143814081a251215051a870a850a8918484a1a0818031
private theorem box17503_14_gram610_checked : box17503_14_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram608_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram610_run (by decide +kernel)

def box17503_14_gram608 : Tree 11 := .split 11 0xa087708387a187a5918375a151a8518353a8a381a081 1 8 (188687280159868) box17503_14_gram609 box17503_14_gram610
private theorem box17503_14_gram608_checked : box17503_14_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram607_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram608_run box17503_14_gram608_left_eq box17503_14_gram608_right_eq box17503_14_gram609_checked box17503_14_gram610_checked

private def box17503_14_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram607_right.bind (run row17503Orientation.signs 8 0x918393849184438175a174a1748171a851a8a0875183708387a153a887a384a1a381))).map Grid.toRows)
private def box17503_14_gram611_run0 : Option (Grid 11) := box17503_14_gram611_run0Rows.map Grid.ofRows
private theorem box17503_14_gram611_run0_eq : (box17503_14_gram607_right.bind (run row17503Orientation.signs 8 0x918393849184438175a174a1748171a851a8a0875183708387a153a887a384a1a381)) = box17503_14_gram611_run0 := by decide +kernel

private def box17503_14_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram611_run0.bind (run row17503Orientation.signs 8 0x918393849184438175a174a1748171a851a8))).map Grid.toRows)
private def box17503_14_gram611_run8 : Option (Grid 11) := box17503_14_gram611_run8Rows.map Grid.ofRows
private theorem box17503_14_gram611_run8_eq : (box17503_14_gram611_run0.bind (run row17503Orientation.signs 8 0x918393849184438175a174a1748171a851a8)) = box17503_14_gram611_run8 := by decide +kernel

private def box17503_14_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram611_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram611_run16 : Option (Grid 11) := box17503_14_gram611_run16Rows.map Grid.ofRows
private theorem box17503_14_gram611_run16_eq : (box17503_14_gram611_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram611_run16 := by decide +kernel

private theorem box17503_14_gram611_run : box17503_14_gram607_right.bind (run row17503Orientation.signs 17 0x918393849184438175a174a1748171a851a8a0875183708387a153a887a384a1a381) = box17503_14_gram611_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393849184438175a174a1748171a851a8a0875183708387a153a887a384a1a381 box17503_14_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393849184438175a174a1748171a851a8 box17503_14_gram611_run8_eq (box17503_14_gram611_run16_eq))

private def box17503_14_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram611_run16 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram611_left : Option (Grid 11) := box17503_14_gram611_leftRows.map Grid.ofRows
private theorem box17503_14_gram611_left_eq : splitChild? row17503Orientation.signs box17503_14_gram611_run16 0 0 1 8 (188687280159868) false = box17503_14_gram611_left := by decide +kernel

private def box17503_14_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram611_run16 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram611_right : Option (Grid 11) := box17503_14_gram611_rightRows.map Grid.ofRows
private theorem box17503_14_gram611_right_eq : splitChild? row17503Orientation.signs box17503_14_gram611_run16 0 0 1 8 (188687280159868) true = box17503_14_gram611_right := by decide +kernel

private def box17503_14_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram611_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a851a850a8a0879184a97487a184a19781a0818031))).map Grid.toRows)
private def box17503_14_gram612_run0 : Option (Grid 11) := box17503_14_gram612_run0Rows.map Grid.ofRows
private theorem box17503_14_gram612_run0_eq : (box17503_14_gram611_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a851a850a8a0879184a97487a184a19781a0818031)) = box17503_14_gram612_run0 := by decide +kernel

private def box17503_14_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram612_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a851a850a8))).map Grid.toRows)
private def box17503_14_gram612_run8 : Option (Grid 11) := box17503_14_gram612_run8Rows.map Grid.ofRows
private theorem box17503_14_gram612_run8_eq : (box17503_14_gram612_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a851a850a8)) = box17503_14_gram612_run8 := by decide +kernel

private def box17503_14_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram612_run8.bind (run row17503Orientation.signs 4 0x9276728575a192a1))).map Grid.toRows)
private def box17503_14_gram612_run16 : Option (Grid 11) := box17503_14_gram612_run16Rows.map Grid.ofRows
private theorem box17503_14_gram612_run16_eq : (box17503_14_gram612_run8.bind (run row17503Orientation.signs 4 0x9276728575a192a1)) = box17503_14_gram612_run16 := by decide +kernel

private theorem box17503_14_gram612_run : box17503_14_gram611_left.bind (run row17503Orientation.signs 20 0x9276728575a192a19781a25182a0a250215071a851a850a8a0879184a97487a184a19781a0818031) = box17503_14_gram612_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276728575a192a19781a25182a0a250215071a851a850a8a0879184a97487a184a19781a0818031 box17503_14_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728575a192a19781a25182a0a250215071a851a850a8 box17503_14_gram612_run8_eq (box17503_14_gram612_run16_eq))

def box17503_14_gram612 : Tree 11 := .close 20 0x9276728575a192a19781a25182a0a250215071a851a850a8a0879184a97487a184a19781a0818031
private theorem box17503_14_gram612_checked : box17503_14_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram611_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram612_run (by decide +kernel)

private def box17503_14_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram611_right.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a893849184918384a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram613_run0 : Option (Grid 11) := box17503_14_gram613_run0Rows.map Grid.ofRows
private theorem box17503_14_gram613_run0_eq : (box17503_14_gram611_right.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a893849184918384a193814381a0818031)) = box17503_14_gram613_run0 := by decide +kernel

private def box17503_14_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram613_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a8))).map Grid.toRows)
private def box17503_14_gram613_run8 : Option (Grid 11) := box17503_14_gram613_run8Rows.map Grid.ofRows
private theorem box17503_14_gram613_run8_eq : (box17503_14_gram613_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a8)) = box17503_14_gram613_run8 := by decide +kernel

private def box17503_14_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram613_run8.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a981))).map Grid.toRows)
private def box17503_14_gram613_run16 : Option (Grid 11) := box17503_14_gram613_run16Rows.map Grid.ofRows
private theorem box17503_14_gram613_run16_eq : (box17503_14_gram613_run8.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a981)) = box17503_14_gram613_run16 := by decide +kernel

private def box17503_14_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram613_run16.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a921))).map Grid.toRows)
private def box17503_14_gram613_run24 : Option (Grid 11) := box17503_14_gram613_run24Rows.map Grid.ofRows
private theorem box17503_14_gram613_run24_eq : (box17503_14_gram613_run16.bind (run row17503Orientation.signs 8 0x9276728597a4976292a1a2517251a941a921)) = box17503_14_gram613_run24 := by decide +kernel

private def box17503_14_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram613_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_14_gram613_run32 : Option (Grid 11) := box17503_14_gram613_run32Rows.map Grid.ofRows
private theorem box17503_14_gram613_run32_eq : (box17503_14_gram613_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_14_gram613_run32 := by decide +kernel

private theorem box17503_14_gram613_run : box17503_14_gram611_right.bind (run row17503Orientation.signs 33 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a893849184918384a193814381a0818031) = box17503_14_gram613_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a893849184918384a193814381a0818031 box17503_14_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a8 box17503_14_gram613_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a981 box17503_14_gram613_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276728597a4976292a1a2517251a941a921 box17503_14_gram613_run24_eq (box17503_14_gram613_run32_eq))))

def box17503_14_gram613 : Tree 11 := .close 33 0x9276728597a4976292a1a2517251a941a92182a021a0a0879276918397a175a1a9819781a2517251215071a851a870a850a893849184918384a193814381a0818031
private theorem box17503_14_gram613_checked : box17503_14_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram611_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram613_run (by decide +kernel)

def box17503_14_gram611 : Tree 11 := .split 17 0x918393849184438175a174a1748171a851a8a0875183708387a153a887a384a1a381 1 8 (188687280159868) box17503_14_gram612 box17503_14_gram613
private theorem box17503_14_gram611_checked : box17503_14_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram607_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram611_run box17503_14_gram611_left_eq box17503_14_gram611_right_eq box17503_14_gram612_checked box17503_14_gram613_checked

def box17503_14_gram607 : Tree 11 := .split 0 0x0 8 10 (-65054350993799) box17503_14_gram608 box17503_14_gram611
private theorem box17503_14_gram607_checked : box17503_14_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram603_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram607_run box17503_14_gram607_left_eq box17503_14_gram607_right_eq box17503_14_gram608_checked box17503_14_gram611_checked

def box17503_14_gram603 : Tree 11 := .split 4 0xa083a38184318031 1 10 (65054350993799) box17503_14_gram604 box17503_14_gram607
private theorem box17503_14_gram603_checked : box17503_14_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram603_run box17503_14_gram603_left_eq box17503_14_gram603_right_eq box17503_14_gram604_checked box17503_14_gram607_checked

def box17503_14_gram601 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram602 box17503_14_gram603
private theorem box17503_14_gram601_checked : box17503_14_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram577_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram601_run box17503_14_gram601_left_eq box17503_14_gram601_right_eq box17503_14_gram602_checked box17503_14_gram603_checked

def box17503_14_gram577 : Tree 11 := .split 0 0x0 8 10 (-77382656350752) box17503_14_gram578 box17503_14_gram601
theorem box17503_14_gram577_checked : box17503_14_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram576_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram577_run box17503_14_gram577_left_eq box17503_14_gram577_right_eq box17503_14_gram578_checked box17503_14_gram601_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
