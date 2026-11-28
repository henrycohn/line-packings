module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram59_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_0_gram93_run0 : Option (Grid 11) := box17503_0_gram93_run0Rows.map Grid.ofRows
private theorem box17503_0_gram93_run0_eq : (box17503_0_gram59_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram93_run0 := by decide +kernel

private theorem box17503_0_gram93_run : box17503_0_gram59_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram93_run0 :=
  box17503_0_gram93_run0_eq

private def box17503_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram93_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
private def box17503_0_gram93_left : Option (Grid 11) := box17503_0_gram93_leftRows.map Grid.ofRows
private theorem box17503_0_gram93_left_eq : splitChild? row17503Orientation.signs box17503_0_gram93_run0 0 0 1 10 (64583784694397) false = box17503_0_gram93_left := by decide +kernel

private def box17503_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram93_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
private def box17503_0_gram93_right : Option (Grid 11) := box17503_0_gram93_rightRows.map Grid.ofRows
private theorem box17503_0_gram93_right_eq : splitChild? row17503Orientation.signs box17503_0_gram93_run0 0 0 1 10 (64583784694397) true = box17503_0_gram93_right := by decide +kernel

private def box17503_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram93_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_0_gram94_run0 : Option (Grid 11) := box17503_0_gram94_run0Rows.map Grid.ofRows
private theorem box17503_0_gram94_run0_eq : (box17503_0_gram93_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_0_gram94_run0 := by decide +kernel

private theorem box17503_0_gram94_run : box17503_0_gram93_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_0_gram94_run0 :=
  box17503_0_gram94_run0_eq

private def box17503_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram94_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram94_left : Option (Grid 11) := box17503_0_gram94_leftRows.map Grid.ofRows
private theorem box17503_0_gram94_left_eq : splitChild? row17503Orientation.signs box17503_0_gram94_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram94_left := by decide +kernel

private def box17503_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram94_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram94_right : Option (Grid 11) := box17503_0_gram94_rightRows.map Grid.ofRows
private theorem box17503_0_gram94_right_eq : splitChild? row17503Orientation.signs box17503_0_gram94_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram94_right := by decide +kernel

private def box17503_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram94_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_0_gram95_run0 : Option (Grid 11) := box17503_0_gram95_run0Rows.map Grid.ofRows
private theorem box17503_0_gram95_run0_eq : (box17503_0_gram94_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_0_gram95_run0 := by decide +kernel

private theorem box17503_0_gram95_run : box17503_0_gram94_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_0_gram95_run0 :=
  box17503_0_gram95_run0_eq

private def box17503_0_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram95_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram95_left : Option (Grid 11) := box17503_0_gram95_leftRows.map Grid.ofRows
private theorem box17503_0_gram95_left_eq : splitChild? row17503Orientation.signs box17503_0_gram95_run0 0 0 1 8 (169508286910362) false = box17503_0_gram95_left := by decide +kernel

private def box17503_0_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram95_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram95_right : Option (Grid 11) := box17503_0_gram95_rightRows.map Grid.ofRows
private theorem box17503_0_gram95_right_eq : splitChild? row17503Orientation.signs box17503_0_gram95_run0 0 0 1 8 (169508286910362) true = box17503_0_gram95_right := by decide +kernel

private def box17503_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram95_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04140319184908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_0_gram96_run0 : Option (Grid 11) := box17503_0_gram96_run0Rows.map Grid.ofRows
private theorem box17503_0_gram96_run0_eq : (box17503_0_gram95_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04140319184908384a1a98193814381a0818031)) = box17503_0_gram96_run0 := by decide +kernel

private def box17503_0_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram96_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a0414031))).map Grid.toRows)
private def box17503_0_gram96_run8 : Option (Grid 11) := box17503_0_gram96_run8Rows.map Grid.ofRows
private theorem box17503_0_gram96_run8_eq : (box17503_0_gram96_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a0414031)) = box17503_0_gram96_run8 := by decide +kernel

private def box17503_0_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram96_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a98021303210))).map Grid.toRows)
private def box17503_0_gram96_run16 : Option (Grid 11) := box17503_0_gram96_run16Rows.map Grid.ofRows
private theorem box17503_0_gram96_run16_eq : (box17503_0_gram96_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231a98021303210)) = box17503_0_gram96_run16 := by decide +kernel

private theorem box17503_0_gram96_run : box17503_0_gram95_left.bind (run row17503Orientation.signs 24 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04140319184908384a1a98193814381a0818031) = box17503_0_gram96_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04140319184908384a1a98193814381a0818031 box17503_0_gram96_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a0414031 box17503_0_gram96_run8_eq (box17503_0_gram96_run16_eq))

def box17503_0_gram96 : Tree 11 := .close 24 0x21a77296a28592a18231a9802130321021a9927697a190a1a98090a1a04140319184908384a1a98193814381a0818031
private theorem box17503_0_gram96_checked : box17503_0_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram95_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram96_run (by decide +kernel)

private def box17503_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram95_right.bind (run row17503Orientation.signs 8 0xa85282312130a210321021a99276a98497a1a981a0818431))).map Grid.toRows)
private def box17503_0_gram97_run0 : Option (Grid 11) := box17503_0_gram97_run0Rows.map Grid.ofRows
private theorem box17503_0_gram97_run0_eq : (box17503_0_gram95_right.bind (run row17503Orientation.signs 8 0xa85282312130a210321021a99276a98497a1a981a0818431)) = box17503_0_gram97_run0 := by decide +kernel

private def box17503_0_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram97_run0.bind (run row17503Orientation.signs 4 0xa85282312130a210))).map Grid.toRows)
private def box17503_0_gram97_run8 : Option (Grid 11) := box17503_0_gram97_run8Rows.map Grid.ofRows
private theorem box17503_0_gram97_run8_eq : (box17503_0_gram97_run0.bind (run row17503Orientation.signs 4 0xa85282312130a210)) = box17503_0_gram97_run8 := by decide +kernel

private theorem box17503_0_gram97_run : box17503_0_gram95_right.bind (run row17503Orientation.signs 12 0xa85282312130a210321021a99276a98497a1a981a0818431) = box17503_0_gram97_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa85282312130a210321021a99276a98497a1a981a0818431 box17503_0_gram97_run0_eq (box17503_0_gram97_run8_eq)

def box17503_0_gram97 : Tree 11 := .close 12 0xa85282312130a210321021a99276a98497a1a981a0818431
private theorem box17503_0_gram97_checked : box17503_0_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram95_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram97_run (by decide +kernel)

def box17503_0_gram95 : Tree 11 := .split 2 0x918484a1 1 8 (169508286910362) box17503_0_gram96 box17503_0_gram97
private theorem box17503_0_gram95_checked : box17503_0_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram94_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram95_run box17503_0_gram95_left_eq box17503_0_gram95_right_eq box17503_0_gram96_checked box17503_0_gram97_checked

private theorem box17503_0_gram98_run : box17503_0_gram94_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram94_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram94_right

private def box17503_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram94_right 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram98_left : Option (Grid 11) := box17503_0_gram98_leftRows.map Grid.ofRows
private theorem box17503_0_gram98_left_eq : splitChild? row17503Orientation.signs box17503_0_gram94_right 0 0 1 8 (169508286910362) false = box17503_0_gram98_left := by decide +kernel

private def box17503_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram94_right 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram98_right : Option (Grid 11) := box17503_0_gram98_rightRows.map Grid.ofRows
private theorem box17503_0_gram98_right_eq : splitChild? row17503Orientation.signs box17503_0_gram94_right 0 0 1 8 (169508286910362) true = box17503_0_gram98_right := by decide +kernel

private def box17503_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram98_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_0_gram99_run0 : Option (Grid 11) := box17503_0_gram99_run0Rows.map Grid.ofRows
private theorem box17503_0_gram99_run0_eq : (box17503_0_gram98_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_0_gram99_run0 := by decide +kernel

private theorem box17503_0_gram99_run : box17503_0_gram98_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_0_gram99_run0 :=
  box17503_0_gram99_run0_eq

private def box17503_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram99_run0 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram99_left : Option (Grid 11) := box17503_0_gram99_leftRows.map Grid.ofRows
private theorem box17503_0_gram99_left_eq : splitChild? row17503Orientation.signs box17503_0_gram99_run0 0 0 1 10 (51577403264202) false = box17503_0_gram99_left := by decide +kernel

private def box17503_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram99_run0 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram99_right : Option (Grid 11) := box17503_0_gram99_rightRows.map Grid.ofRows
private theorem box17503_0_gram99_right_eq : splitChild? row17503Orientation.signs box17503_0_gram99_run0 0 0 1 10 (51577403264202) true = box17503_0_gram99_right := by decide +kernel

private def box17503_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram99_left.bind (run row17503Orientation.signs 5 0x512050a872a1a081a041))).map Grid.toRows)
private def box17503_0_gram100_run0 : Option (Grid 11) := box17503_0_gram100_run0Rows.map Grid.ofRows
private theorem box17503_0_gram100_run0_eq : (box17503_0_gram99_left.bind (run row17503Orientation.signs 5 0x512050a872a1a081a041)) = box17503_0_gram100_run0 := by decide +kernel

private theorem box17503_0_gram100_run : box17503_0_gram99_left.bind (run row17503Orientation.signs 5 0x512050a872a1a081a041) = box17503_0_gram100_run0 :=
  box17503_0_gram100_run0_eq

private def box17503_0_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram100_run0 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram100_left : Option (Grid 11) := box17503_0_gram100_leftRows.map Grid.ofRows
private theorem box17503_0_gram100_left_eq : splitChild? row17503Orientation.signs box17503_0_gram100_run0 0 0 8 10 (-155628454705763) false = box17503_0_gram100_left := by decide +kernel

private def box17503_0_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram100_run0 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram100_right : Option (Grid 11) := box17503_0_gram100_rightRows.map Grid.ofRows
private theorem box17503_0_gram100_right_eq : splitChild? row17503Orientation.signs box17503_0_gram100_run0 0 0 8 10 (-155628454705763) true = box17503_0_gram100_right := by decide +kernel

private def box17503_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram100_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251a9802130321021a951a8927697a190a1a9419041512050a8918484a140a1a081))).map Grid.toRows)
private def box17503_0_gram101_run0 : Option (Grid 11) := box17503_0_gram101_run0Rows.map Grid.ofRows
private theorem box17503_0_gram101_run0_eq : (box17503_0_gram100_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251a9802130321021a951a8927697a190a1a9419041512050a8918484a140a1a081)) = box17503_0_gram101_run0 := by decide +kernel

private def box17503_0_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram101_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a251a9802130321021a951a8927697a190a1))).map Grid.toRows)
private def box17503_0_gram101_run8 : Option (Grid 11) := box17503_0_gram101_run8Rows.map Grid.ofRows
private theorem box17503_0_gram101_run8_eq : (box17503_0_gram101_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a251a9802130321021a951a8927697a190a1)) = box17503_0_gram101_run8 := by decide +kernel

private def box17503_0_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram101_run8.bind (run row17503Orientation.signs 4 0x927692a172a1a251))).map Grid.toRows)
private def box17503_0_gram101_run16 : Option (Grid 11) := box17503_0_gram101_run16Rows.map Grid.ofRows
private theorem box17503_0_gram101_run16_eq : (box17503_0_gram101_run8.bind (run row17503Orientation.signs 4 0x927692a172a1a251)) = box17503_0_gram101_run16 := by decide +kernel

private theorem box17503_0_gram101_run : box17503_0_gram100_left.bind (run row17503Orientation.signs 20 0x927692a172a1a251a9802130321021a951a8927697a190a1a9419041512050a8918484a140a1a081) = box17503_0_gram101_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927692a172a1a251a9802130321021a951a8927697a190a1a9419041512050a8918484a140a1a081 box17503_0_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927692a172a1a251a9802130321021a951a8927697a190a1 box17503_0_gram101_run8_eq (box17503_0_gram101_run16_eq))

def box17503_0_gram101 : Tree 11 := .close 20 0x927692a172a1a251a9802130321021a951a8927697a190a1a9419041512050a8918484a140a1a081
private theorem box17503_0_gram101_checked : box17503_0_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram101_run (by decide +kernel)

private def box17503_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram100_right.bind (run row17503Orientation.signs 8 0x82312130321021a932a8927682a597a474a172a17481a25151a8a98487a384a1a381))).map Grid.toRows)
private def box17503_0_gram102_run0 : Option (Grid 11) := box17503_0_gram102_run0Rows.map Grid.ofRows
private theorem box17503_0_gram102_run0_eq : (box17503_0_gram100_right.bind (run row17503Orientation.signs 8 0x82312130321021a932a8927682a597a474a172a17481a25151a8a98487a384a1a381)) = box17503_0_gram102_run0 := by decide +kernel

private def box17503_0_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram102_run0.bind (run row17503Orientation.signs 8 0x82312130321021a932a8927682a597a474a1))).map Grid.toRows)
private def box17503_0_gram102_run8 : Option (Grid 11) := box17503_0_gram102_run8Rows.map Grid.ofRows
private theorem box17503_0_gram102_run8_eq : (box17503_0_gram102_run0.bind (run row17503Orientation.signs 8 0x82312130321021a932a8927682a597a474a1)) = box17503_0_gram102_run8 := by decide +kernel

private def box17503_0_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram102_run8.bind (run row17503Orientation.signs 1 0x8231))).map Grid.toRows)
private def box17503_0_gram102_run16 : Option (Grid 11) := box17503_0_gram102_run16Rows.map Grid.ofRows
private theorem box17503_0_gram102_run16_eq : (box17503_0_gram102_run8.bind (run row17503Orientation.signs 1 0x8231)) = box17503_0_gram102_run16 := by decide +kernel

private theorem box17503_0_gram102_run : box17503_0_gram100_right.bind (run row17503Orientation.signs 17 0x82312130321021a932a8927682a597a474a172a17481a25151a8a98487a384a1a381) = box17503_0_gram102_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82312130321021a932a8927682a597a474a172a17481a25151a8a98487a384a1a381 box17503_0_gram102_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82312130321021a932a8927682a597a474a1 box17503_0_gram102_run8_eq (box17503_0_gram102_run16_eq))

def box17503_0_gram102 : Tree 11 := .close 17 0x82312130321021a932a8927682a597a474a172a17481a25151a8a98487a384a1a381
private theorem box17503_0_gram102_checked : box17503_0_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram100_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram102_run (by decide +kernel)

def box17503_0_gram100 : Tree 11 := .split 5 0x512050a872a1a081a041 8 10 (-155628454705763) box17503_0_gram101 box17503_0_gram102
private theorem box17503_0_gram100_checked : box17503_0_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram99_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram100_run box17503_0_gram100_left_eq box17503_0_gram100_right_eq box17503_0_gram101_checked box17503_0_gram102_checked

private def box17503_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram99_right.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_0_gram103_run0 : Option (Grid 11) := box17503_0_gram103_run0Rows.map Grid.ofRows
private theorem box17503_0_gram103_run0_eq : (box17503_0_gram99_right.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_0_gram103_run0 := by decide +kernel

private theorem box17503_0_gram103_run : box17503_0_gram99_right.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_0_gram103_run0 :=
  box17503_0_gram103_run0_eq

private def box17503_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram103_run0 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram103_left : Option (Grid 11) := box17503_0_gram103_leftRows.map Grid.ofRows
private theorem box17503_0_gram103_left_eq : splitChild? row17503Orientation.signs box17503_0_gram103_run0 0 0 8 10 (-155628454705763) false = box17503_0_gram103_left := by decide +kernel

private def box17503_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram103_run0 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram103_right : Option (Grid 11) := box17503_0_gram103_rightRows.map Grid.ofRows
private theorem box17503_0_gram103_right_eq : splitChild? row17503Orientation.signs box17503_0_gram103_run0 0 0 8 10 (-155628454705763) true = box17503_0_gram103_right := by decide +kernel

private def box17503_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram103_left.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram104_run0 : Option (Grid 11) := box17503_0_gram104_run0Rows.map Grid.ofRows
private theorem box17503_0_gram104_run0_eq : (box17503_0_gram103_left.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a140a1a381a081)) = box17503_0_gram104_run0 := by decide +kernel

private def box17503_0_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram104_run0.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a05120))).map Grid.toRows)
private def box17503_0_gram104_run8 : Option (Grid 11) := box17503_0_gram104_run8Rows.map Grid.ofRows
private theorem box17503_0_gram104_run8_eq : (box17503_0_gram104_run0.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a05120)) = box17503_0_gram104_run8 := by decide +kernel

private def box17503_0_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram104_run8.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a1))).map Grid.toRows)
private def box17503_0_gram104_run16 : Option (Grid 11) := box17503_0_gram104_run16Rows.map Grid.ofRows
private theorem box17503_0_gram104_run16_eq : (box17503_0_gram104_run8.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a1)) = box17503_0_gram104_run16 := by decide +kernel

private def box17503_0_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram104_run16.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a974))).map Grid.toRows)
private def box17503_0_gram104_run24 : Option (Grid 11) := box17503_0_gram104_run24Rows.map Grid.ofRows
private theorem box17503_0_gram104_run24_eq : (box17503_0_gram104_run16.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a974)) = box17503_0_gram104_run24 := by decide +kernel

private def box17503_0_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram104_run24.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a25142518231))).map Grid.toRows)
private def box17503_0_gram104_run32 : Option (Grid 11) := box17503_0_gram104_run32Rows.map Grid.ofRows
private theorem box17503_0_gram104_run32_eq : (box17503_0_gram104_run24.bind (run row17503Orientation.signs 8 0x4293925342539543958254a192a1a25142518231)) = box17503_0_gram104_run32 := by decide +kernel

private def box17503_0_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram104_run32.bind (run row17503Orientation.signs 2 0x42939253))).map Grid.toRows)
private def box17503_0_gram104_run40 : Option (Grid 11) := box17503_0_gram104_run40Rows.map Grid.ofRows
private theorem box17503_0_gram104_run40_eq : (box17503_0_gram104_run32.bind (run row17503Orientation.signs 2 0x42939253)) = box17503_0_gram104_run40 := by decide +kernel

private theorem box17503_0_gram104_run : box17503_0_gram103_left.bind (run row17503Orientation.signs 42 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a140a1a381a081) = box17503_0_gram104_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a140a1a381a081 box17503_0_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a05120 box17503_0_gram104_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a1 box17503_0_gram104_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a974 box17503_0_gram104_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x4293925342539543958254a192a1a25142518231 box17503_0_gram104_run32_eq (box17503_0_gram104_run40_eq)))))

def box17503_0_gram104 : Tree 11 := .close 42 0x4293925342539543958254a192a1a2514251823121305120321021a953a842969276a97497a174a172a1a371a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a140a1a381a081
private theorem box17503_0_gram104_checked : box17503_0_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram104_run (by decide +kernel)

private def box17503_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram103_right.bind (run row17503Orientation.signs 8 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_0_gram105_run0 : Option (Grid 11) := box17503_0_gram105_run0Rows.map Grid.ofRows
private theorem box17503_0_gram105_run0_eq : (box17503_0_gram103_right.bind (run row17503Orientation.signs 8 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081)) = box17503_0_gram105_run0 := by decide +kernel

private def box17503_0_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram105_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381))).map Grid.toRows)
private def box17503_0_gram105_run8 : Option (Grid 11) := box17503_0_gram105_run8Rows.map Grid.ofRows
private theorem box17503_0_gram105_run8_eq : (box17503_0_gram105_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381)) = box17503_0_gram105_run8 := by decide +kernel

private def box17503_0_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram105_run8.bind (run row17503Orientation.signs 8 0x934242a1a25142a021305120a210321021a94298927697a474a172a1))).map Grid.toRows)
private def box17503_0_gram105_run16 : Option (Grid 11) := box17503_0_gram105_run16Rows.map Grid.ofRows
private theorem box17503_0_gram105_run16_eq : (box17503_0_gram105_run8.bind (run row17503Orientation.signs 8 0x934242a1a25142a021305120a210321021a94298927697a474a172a1)) = box17503_0_gram105_run16 := by decide +kernel

private def box17503_0_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram105_run16.bind (run row17503Orientation.signs 6 0x934242a1a25142a021305120))).map Grid.toRows)
private def box17503_0_gram105_run24 : Option (Grid 11) := box17503_0_gram105_run24Rows.map Grid.ofRows
private theorem box17503_0_gram105_run24_eq : (box17503_0_gram105_run16.bind (run row17503Orientation.signs 6 0x934242a1a25142a021305120)) = box17503_0_gram105_run24 := by decide +kernel

private theorem box17503_0_gram105_run : box17503_0_gram103_right.bind (run row17503Orientation.signs 30 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081) = box17503_0_gram105_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081 box17503_0_gram105_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381 box17503_0_gram105_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a1a25142a021305120a210321021a94298927697a474a172a1 box17503_0_gram105_run16_eq (box17503_0_gram105_run24_eq)))

def box17503_0_gram105 : Tree 11 := .close 30 0x934242a1a25142a021305120a210321021a94298927697a474a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081
private theorem box17503_0_gram105_checked : box17503_0_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram105_run (by decide +kernel)

def box17503_0_gram103 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-155628454705763) box17503_0_gram104 box17503_0_gram105
private theorem box17503_0_gram103_checked : box17503_0_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram99_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram103_run box17503_0_gram103_left_eq box17503_0_gram103_right_eq box17503_0_gram104_checked box17503_0_gram105_checked

def box17503_0_gram99 : Tree 11 := .split 4 0x4031438184a18031 1 10 (51577403264202) box17503_0_gram100 box17503_0_gram103
private theorem box17503_0_gram99_checked : box17503_0_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram98_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram99_run box17503_0_gram99_left_eq box17503_0_gram99_right_eq box17503_0_gram100_checked box17503_0_gram103_checked

private def box17503_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram98_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031))).map Grid.toRows)
private def box17503_0_gram106_run0 : Option (Grid 11) := box17503_0_gram106_run0Rows.map Grid.ofRows
private theorem box17503_0_gram106_run0_eq : (box17503_0_gram98_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031)) = box17503_0_gram106_run0 := by decide +kernel

private theorem box17503_0_gram106_run : box17503_0_gram98_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031) = box17503_0_gram106_run0 :=
  box17503_0_gram106_run0_eq

private def box17503_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram106_run0 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram106_left : Option (Grid 11) := box17503_0_gram106_leftRows.map Grid.ofRows
private theorem box17503_0_gram106_left_eq : splitChild? row17503Orientation.signs box17503_0_gram106_run0 0 0 1 10 (51577403264202) false = box17503_0_gram106_left := by decide +kernel

private def box17503_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram106_run0 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram106_right : Option (Grid 11) := box17503_0_gram106_rightRows.map Grid.ofRows
private theorem box17503_0_gram106_right_eq : splitChild? row17503Orientation.signs box17503_0_gram106_run0 0 0 1 10 (51577403264202) true = box17503_0_gram106_right := by decide +kernel

private def box17503_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram106_left.bind (run row17503Orientation.signs 8 0x943242a1a25142515120a210321021a94298927697a154a172a1a94121a0512051a850a89384918484a1a041))).map Grid.toRows)
private def box17503_0_gram107_run0 : Option (Grid 11) := box17503_0_gram107_run0Rows.map Grid.ofRows
private theorem box17503_0_gram107_run0_eq : (box17503_0_gram106_left.bind (run row17503Orientation.signs 8 0x943242a1a25142515120a210321021a94298927697a154a172a1a94121a0512051a850a89384918484a1a041)) = box17503_0_gram107_run0 := by decide +kernel

private def box17503_0_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram107_run0.bind (run row17503Orientation.signs 8 0x943242a1a25142515120a210321021a94298927697a154a172a1a941))).map Grid.toRows)
private def box17503_0_gram107_run8 : Option (Grid 11) := box17503_0_gram107_run8Rows.map Grid.ofRows
private theorem box17503_0_gram107_run8_eq : (box17503_0_gram107_run0.bind (run row17503Orientation.signs 8 0x943242a1a25142515120a210321021a94298927697a154a172a1a941)) = box17503_0_gram107_run8 := by decide +kernel

private def box17503_0_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram107_run8.bind (run row17503Orientation.signs 6 0x943242a1a25142515120a210))).map Grid.toRows)
private def box17503_0_gram107_run16 : Option (Grid 11) := box17503_0_gram107_run16Rows.map Grid.ofRows
private theorem box17503_0_gram107_run16_eq : (box17503_0_gram107_run8.bind (run row17503Orientation.signs 6 0x943242a1a25142515120a210)) = box17503_0_gram107_run16 := by decide +kernel

private theorem box17503_0_gram107_run : box17503_0_gram106_left.bind (run row17503Orientation.signs 22 0x943242a1a25142515120a210321021a94298927697a154a172a1a94121a0512051a850a89384918484a1a041) = box17503_0_gram107_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x943242a1a25142515120a210321021a94298927697a154a172a1a94121a0512051a850a89384918484a1a041 box17503_0_gram107_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a25142515120a210321021a94298927697a154a172a1a941 box17503_0_gram107_run8_eq (box17503_0_gram107_run16_eq))

def box17503_0_gram107 : Tree 11 := .close 22 0x943242a1a25142515120a210321021a94298927697a154a172a1a94121a0512051a850a89384918484a1a041
private theorem box17503_0_gram107_checked : box17503_0_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram106_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram107_run (by decide +kernel)

private def box17503_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram106_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081))).map Grid.toRows)
private def box17503_0_gram108_run0 : Option (Grid 11) := box17503_0_gram108_run0Rows.map Grid.ofRows
private theorem box17503_0_gram108_run0_eq : (box17503_0_gram106_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081)) = box17503_0_gram108_run0 := by decide +kernel

private def box17503_0_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram108_run0.bind (run row17503Orientation.signs 5 0xa2515120a21021a99276))).map Grid.toRows)
private def box17503_0_gram108_run8 : Option (Grid 11) := box17503_0_gram108_run8Rows.map Grid.ofRows
private theorem box17503_0_gram108_run8_eq : (box17503_0_gram108_run0.bind (run row17503Orientation.signs 5 0xa2515120a21021a99276)) = box17503_0_gram108_run8 := by decide +kernel

private theorem box17503_0_gram108_run : box17503_0_gram106_right.bind (run row17503Orientation.signs 13 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081) = box17503_0_gram108_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081 box17503_0_gram108_run0_eq (box17503_0_gram108_run8_eq)

def box17503_0_gram108 : Tree 11 := .close 13 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081
private theorem box17503_0_gram108_checked : box17503_0_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram106_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram108_run (by decide +kernel)

def box17503_0_gram106 : Tree 11 := .split 7 0xa0414031438184a1a08184318031 1 10 (51577403264202) box17503_0_gram107 box17503_0_gram108
private theorem box17503_0_gram106_checked : box17503_0_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram98_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram106_run box17503_0_gram106_left_eq box17503_0_gram106_right_eq box17503_0_gram107_checked box17503_0_gram108_checked

def box17503_0_gram98 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram99 box17503_0_gram106
private theorem box17503_0_gram98_checked : box17503_0_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram94_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram98_run box17503_0_gram98_left_eq box17503_0_gram98_right_eq box17503_0_gram99_checked box17503_0_gram106_checked

def box17503_0_gram94 : Tree 11 := .split 1 0x72a1 8 10 (-168634836135958) box17503_0_gram95 box17503_0_gram98
private theorem box17503_0_gram94_checked : box17503_0_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram94_run box17503_0_gram94_left_eq box17503_0_gram94_right_eq box17503_0_gram95_checked box17503_0_gram98_checked

private def box17503_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram93_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram109_run0 : Option (Grid 11) := box17503_0_gram109_run0Rows.map Grid.ofRows
private theorem box17503_0_gram109_run0_eq : (box17503_0_gram93_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram109_run0 := by decide +kernel

private theorem box17503_0_gram109_run : box17503_0_gram93_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_0_gram109_run0 :=
  box17503_0_gram109_run0_eq

private def box17503_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram109_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram109_left : Option (Grid 11) := box17503_0_gram109_leftRows.map Grid.ofRows
private theorem box17503_0_gram109_left_eq : splitChild? row17503Orientation.signs box17503_0_gram109_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram109_left := by decide +kernel

private def box17503_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram109_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram109_right : Option (Grid 11) := box17503_0_gram109_rightRows.map Grid.ofRows
private theorem box17503_0_gram109_right_eq : splitChild? row17503Orientation.signs box17503_0_gram109_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram109_right := by decide +kernel

private def box17503_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram109_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_0_gram110_run0 : Option (Grid 11) := box17503_0_gram110_run0Rows.map Grid.ofRows
private theorem box17503_0_gram110_run0_eq : (box17503_0_gram109_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_0_gram110_run0 := by decide +kernel

private theorem box17503_0_gram110_run : box17503_0_gram109_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_0_gram110_run0 :=
  box17503_0_gram110_run0_eq

private def box17503_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram110_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram110_left : Option (Grid 11) := box17503_0_gram110_leftRows.map Grid.ofRows
private theorem box17503_0_gram110_left_eq : splitChild? row17503Orientation.signs box17503_0_gram110_run0 0 0 1 8 (169508286910362) false = box17503_0_gram110_left := by decide +kernel

private def box17503_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram110_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram110_right : Option (Grid 11) := box17503_0_gram110_rightRows.map Grid.ofRows
private theorem box17503_0_gram110_right_eq : splitChild? row17503Orientation.signs box17503_0_gram110_run0 0 0 1 8 (169508286910362) true = box17503_0_gram110_right := by decide +kernel

private def box17503_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram110_left.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a041403171a4748387a184a140a14381a0818031))).map Grid.toRows)
private def box17503_0_gram111_run0 : Option (Grid 11) := box17503_0_gram111_run0Rows.map Grid.ofRows
private theorem box17503_0_gram111_run0_eq : (box17503_0_gram110_left.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a041403171a4748387a184a140a14381a0818031)) = box17503_0_gram111_run0 := by decide +kernel

private def box17503_0_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram111_run0.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a0414031))).map Grid.toRows)
private def box17503_0_gram111_run8 : Option (Grid 11) := box17503_0_gram111_run8Rows.map Grid.ofRows
private theorem box17503_0_gram111_run8_eq : (box17503_0_gram111_run0.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a0414031)) = box17503_0_gram111_run8 := by decide +kernel

private def box17503_0_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram111_run8.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a0414031))).map Grid.toRows)
private def box17503_0_gram111_run16 : Option (Grid 11) := box17503_0_gram111_run16Rows.map Grid.ofRows
private theorem box17503_0_gram111_run16_eq : (box17503_0_gram111_run8.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a0414031)) = box17503_0_gram111_run16 := by decide +kernel

private def box17503_0_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram111_run16.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a7))).map Grid.toRows)
private def box17503_0_gram111_run24 : Option (Grid 11) := box17503_0_gram111_run24Rows.map Grid.ofRows
private theorem box17503_0_gram111_run24_eq : (box17503_0_gram111_run16.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a7)) = box17503_0_gram111_run24 := by decide +kernel

private def box17503_0_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram111_run24.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a942969276))).map Grid.toRows)
private def box17503_0_gram111_run32 : Option (Grid 11) := box17503_0_gram111_run32Rows.map Grid.ofRows
private theorem box17503_0_gram111_run32_eq : (box17503_0_gram111_run24.bind (run row17503Orientation.signs 8 0x81323281823121808240321021a942969276)) = box17503_0_gram111_run32 := by decide +kernel

private def box17503_0_gram111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram111_run32.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_0_gram111_run40 : Option (Grid 11) := box17503_0_gram111_run40Rows.map Grid.ofRows
private theorem box17503_0_gram111_run40_eq : (box17503_0_gram111_run32.bind (run row17503Orientation.signs 1 0x8132)) = box17503_0_gram111_run40 := by decide +kernel

private theorem box17503_0_gram111_run : box17503_0_gram110_left.bind (run row17503Orientation.signs 41 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a041403171a4748387a184a140a14381a0818031) = box17503_0_gram111_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a041403171a4748387a184a140a14381a0818031 box17503_0_gram111_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a0414031 box17503_0_gram111_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a0414031 box17503_0_gram111_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a7 box17503_0_gram111_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x81323281823121808240321021a942969276 box17503_0_gram111_run32_eq (box17503_0_gram111_run40_eq)))))

def box17503_0_gram111 : Tree 11 := .close 41 0x81323281823121808240321021a94296927682a597a192a172a1a27142a021a064a77296718397a187a174a192a1a041403121a071a4718387a174a14381a041403171a4748387a184a140a14381a0818031
private theorem box17503_0_gram111_checked : box17503_0_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram110_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram111_run (by decide +kernel)

private def box17503_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram110_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_0_gram112_run0 : Option (Grid 11) := box17503_0_gram112_run0Rows.map Grid.ofRows
private theorem box17503_0_gram112_run0_eq : (box17503_0_gram110_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_0_gram112_run0 := by decide +kernel

private theorem box17503_0_gram112_run : box17503_0_gram110_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_0_gram112_run0 :=
  box17503_0_gram112_run0_eq

def box17503_0_gram112 : Tree 11 := .close 2 0x41a88431
private theorem box17503_0_gram112_checked : box17503_0_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram112_run (by decide +kernel)

def box17503_0_gram110 : Tree 11 := .split 3 0xa94191a884a1 1 8 (169508286910362) box17503_0_gram111 box17503_0_gram112
private theorem box17503_0_gram110_checked : box17503_0_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram109_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram110_run box17503_0_gram110_left_eq box17503_0_gram110_right_eq box17503_0_gram111_checked box17503_0_gram112_checked

private def box17503_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram109_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_0_gram113_run0 : Option (Grid 11) := box17503_0_gram113_run0Rows.map Grid.ofRows
private theorem box17503_0_gram113_run0_eq : (box17503_0_gram109_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_0_gram113_run0 := by decide +kernel

private theorem box17503_0_gram113_run : box17503_0_gram109_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_0_gram113_run0 :=
  box17503_0_gram113_run0_eq

private def box17503_0_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram113_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram113_left : Option (Grid 11) := box17503_0_gram113_leftRows.map Grid.ofRows
private theorem box17503_0_gram113_left_eq : splitChild? row17503Orientation.signs box17503_0_gram113_run0 0 0 1 8 (169508286910362) false = box17503_0_gram113_left := by decide +kernel

private def box17503_0_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram113_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram113_right : Option (Grid 11) := box17503_0_gram113_rightRows.map Grid.ofRows
private theorem box17503_0_gram113_right_eq : splitChild? row17503Orientation.signs box17503_0_gram113_run0 0 0 1 8 (169508286910362) true = box17503_0_gram113_right := by decide +kernel

private def box17503_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram113_left.bind (run row17503Orientation.signs 3 0x75a8a0818031))).map Grid.toRows)
private def box17503_0_gram114_run0 : Option (Grid 11) := box17503_0_gram114_run0Rows.map Grid.ofRows
private theorem box17503_0_gram114_run0_eq : (box17503_0_gram113_left.bind (run row17503Orientation.signs 3 0x75a8a0818031)) = box17503_0_gram114_run0 := by decide +kernel

private theorem box17503_0_gram114_run : box17503_0_gram113_left.bind (run row17503Orientation.signs 3 0x75a8a0818031) = box17503_0_gram114_run0 :=
  box17503_0_gram114_run0_eq

private def box17503_0_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram114_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram114_left : Option (Grid 11) := box17503_0_gram114_leftRows.map Grid.ofRows
private theorem box17503_0_gram114_left_eq : splitChild? row17503Orientation.signs box17503_0_gram114_run0 0 0 1 10 (77590166124592) false = box17503_0_gram114_left := by decide +kernel

private def box17503_0_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram114_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram114_right : Option (Grid 11) := box17503_0_gram114_rightRows.map Grid.ofRows
private theorem box17503_0_gram114_right_eq : splitChild? row17503Orientation.signs box17503_0_gram114_run0 0 0 1 10 (77590166124592) true = box17503_0_gram114_right := by decide +kernel

private def box17503_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram114_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371))).map Grid.toRows)
private def box17503_0_gram115_run0 : Option (Grid 11) := box17503_0_gram115_run0Rows.map Grid.ofRows
private theorem box17503_0_gram115_run0_eq : (box17503_0_gram114_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371)) = box17503_0_gram115_run0 := by decide +kernel

private theorem box17503_0_gram115_run : box17503_0_gram114_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371) = box17503_0_gram115_run0 :=
  box17503_0_gram115_run0_eq

private def box17503_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram115_run0 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram115_left : Option (Grid 11) := box17503_0_gram115_leftRows.map Grid.ofRows
private theorem box17503_0_gram115_left_eq : splitChild? row17503Orientation.signs box17503_0_gram115_run0 0 0 8 10 (-155628454705763) false = box17503_0_gram115_left := by decide +kernel

private def box17503_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram115_run0 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram115_right : Option (Grid 11) := box17503_0_gram115_rightRows.map Grid.ofRows
private theorem box17503_0_gram115_right_eq : splitChild? row17503Orientation.signs box17503_0_gram115_run0 0 0 8 10 (-155628454705763) true = box17503_0_gram115_right := by decide +kernel

private def box17503_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram115_left.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a94121a0512053a891a851a850a884a1a081))).map Grid.toRows)
private def box17503_0_gram116_run0 : Option (Grid 11) := box17503_0_gram116_run0Rows.map Grid.ofRows
private theorem box17503_0_gram116_run0_eq : (box17503_0_gram115_left.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a94121a0512053a891a851a850a884a1a081)) = box17503_0_gram116_run0 := by decide +kernel

private def box17503_0_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram116_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a941))).map Grid.toRows)
private def box17503_0_gram116_run8 : Option (Grid 11) := box17503_0_gram116_run8Rows.map Grid.ofRows
private theorem box17503_0_gram116_run8_eq : (box17503_0_gram116_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a941)) = box17503_0_gram116_run8 := by decide +kernel

private def box17503_0_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram116_run8.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4))).map Grid.toRows)
private def box17503_0_gram116_run16 : Option (Grid 11) := box17503_0_gram116_run16Rows.map Grid.ofRows
private theorem box17503_0_gram116_run16_eq : (box17503_0_gram116_run8.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4)) = box17503_0_gram116_run16 := by decide +kernel

private def box17503_0_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram116_run16.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a4))).map Grid.toRows)
private def box17503_0_gram116_run24 : Option (Grid 11) := box17503_0_gram116_run24Rows.map Grid.ofRows
private theorem box17503_0_gram116_run24_eq : (box17503_0_gram116_run16.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a4)) = box17503_0_gram116_run24 := by decide +kernel

private def box17503_0_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram116_run24.bind (run row17503Orientation.signs 7 0x83212130321021a932a8927682a5))).map Grid.toRows)
private def box17503_0_gram116_run32 : Option (Grid 11) := box17503_0_gram116_run32Rows.map Grid.ofRows
private theorem box17503_0_gram116_run32_eq : (box17503_0_gram116_run24.bind (run row17503Orientation.signs 7 0x83212130321021a932a8927682a5)) = box17503_0_gram116_run32 := by decide +kernel

private theorem box17503_0_gram116_run : box17503_0_gram115_left.bind (run row17503Orientation.signs 39 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a94121a0512053a891a851a850a884a1a081) = box17503_0_gram116_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a94121a0512053a891a851a850a884a1a081 box17503_0_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a941 box17503_0_gram116_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4 box17503_0_gram116_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a4 box17503_0_gram116_run24_eq (box17503_0_gram116_run32_eq))))

def box17503_0_gram116 : Tree 11 := .close 39 0x83212130321021a932a8927682a5a28572a1a371a27121a0729682a571a474a192a1a271a341a0414031729671a4745397a175a154a192a172a14381a94121a0512053a891a851a850a884a1a081
private theorem box17503_0_gram116_checked : box17503_0_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram116_run (by decide +kernel)

private def box17503_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram115_right.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a14381512053a851a850a8918484a1a381))).map Grid.toRows)
private def box17503_0_gram117_run0 : Option (Grid 11) := box17503_0_gram117_run0Rows.map Grid.ofRows
private theorem box17503_0_gram117_run0_eq : (box17503_0_gram115_right.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a14381512053a851a850a8918484a1a381)) = box17503_0_gram117_run0 := by decide +kernel

private def box17503_0_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram117_run0.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a1))).map Grid.toRows)
private def box17503_0_gram117_run8 : Option (Grid 11) := box17503_0_gram117_run8Rows.map Grid.ofRows
private theorem box17503_0_gram117_run8_eq : (box17503_0_gram117_run0.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a1)) = box17503_0_gram117_run8 := by decide +kernel

private def box17503_0_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram117_run8.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a083))).map Grid.toRows)
private def box17503_0_gram117_run16 : Option (Grid 11) := box17503_0_gram117_run16Rows.map Grid.ofRows
private theorem box17503_0_gram117_run16_eq : (box17503_0_gram117_run8.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a083)) = box17503_0_gram117_run16 := by decide +kernel

private def box17503_0_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram117_run16.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a2517251))).map Grid.toRows)
private def box17503_0_gram117_run24 : Option (Grid 11) := box17503_0_gram117_run24Rows.map Grid.ofRows
private theorem box17503_0_gram117_run24_eq : (box17503_0_gram117_run16.bind (run row17503Orientation.signs 8 0x512021a950a851879276a9749781a2517251)) = box17503_0_gram117_run24 := by decide +kernel

private def box17503_0_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram117_run24.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_0_gram117_run32 : Option (Grid 11) := box17503_0_gram117_run32Rows.map Grid.ofRows
private theorem box17503_0_gram117_run32_eq : (box17503_0_gram117_run24.bind (run row17503Orientation.signs 1 0x5120)) = box17503_0_gram117_run32 := by decide +kernel

private theorem box17503_0_gram117_run : box17503_0_gram115_right.bind (run row17503Orientation.signs 33 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a14381512053a851a850a8918484a1a381) = box17503_0_gram117_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a14381512053a851a850a8918484a1a381 box17503_0_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a1 box17503_0_gram117_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a083 box17503_0_gram117_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a851879276a9749781a2517251 box17503_0_gram117_run24_eq (box17503_0_gram117_run32_eq))))

def box17503_0_gram117 : Tree 11 := .close 33 0x512021a950a851879276a9749781a25172518731a03121a075a851a8518787a3a08387a1a37171a474a171a4745375a154a14381512053a851a850a8918484a1a381
private theorem box17503_0_gram117_checked : box17503_0_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram117_run (by decide +kernel)

def box17503_0_gram115 : Tree 11 := .split 6 0xa341a0414031438184a1a371 8 10 (-155628454705763) box17503_0_gram116 box17503_0_gram117
private theorem box17503_0_gram115_checked : box17503_0_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram115_run box17503_0_gram115_left_eq box17503_0_gram115_right_eq box17503_0_gram116_checked box17503_0_gram117_checked

private def box17503_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram114_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1))).map Grid.toRows)
private def box17503_0_gram118_run0 : Option (Grid 11) := box17503_0_gram118_run0Rows.map Grid.ofRows
private theorem box17503_0_gram118_run0_eq : (box17503_0_gram114_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1)) = box17503_0_gram118_run0 := by decide +kernel

private theorem box17503_0_gram118_run : box17503_0_gram114_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1) = box17503_0_gram118_run0 :=
  box17503_0_gram118_run0_eq

private def box17503_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram118_run0 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram118_left : Option (Grid 11) := box17503_0_gram118_leftRows.map Grid.ofRows
private theorem box17503_0_gram118_left_eq : splitChild? row17503Orientation.signs box17503_0_gram118_run0 0 0 8 10 (-155628454705763) false = box17503_0_gram118_left := by decide +kernel

private def box17503_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram118_run0 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram118_right : Option (Grid 11) := box17503_0_gram118_rightRows.map Grid.ofRows
private theorem box17503_0_gram118_right_eq : splitChild? row17503Orientation.signs box17503_0_gram118_run0 0 0 8 10 (-155628454705763) true = box17503_0_gram118_right := by decide +kernel

private def box17503_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram118_left.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a891a8a38571a4748387a184a1a381a081))).map Grid.toRows)
private def box17503_0_gram119_run0 : Option (Grid 11) := box17503_0_gram119_run0Rows.map Grid.ofRows
private theorem box17503_0_gram119_run0_eq : (box17503_0_gram118_left.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a891a8a38571a4748387a184a1a381a081)) = box17503_0_gram119_run0 := by decide +kernel

private def box17503_0_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram119_run0.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a8))).map Grid.toRows)
private def box17503_0_gram119_run8 : Option (Grid 11) := box17503_0_gram119_run8Rows.map Grid.ofRows
private theorem box17503_0_gram119_run8_eq : (box17503_0_gram119_run0.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a8)) = box17503_0_gram119_run8 := by decide +kernel

private def box17503_0_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram119_run8.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4))).map Grid.toRows)
private def box17503_0_gram119_run16 : Option (Grid 11) := box17503_0_gram119_run16Rows.map Grid.ofRows
private theorem box17503_0_gram119_run16_eq : (box17503_0_gram119_run8.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4)) = box17503_0_gram119_run16 := by decide +kernel

private def box17503_0_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram119_run16.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a38561947183))).map Grid.toRows)
private def box17503_0_gram119_run24 : Option (Grid 11) := box17503_0_gram119_run24Rows.map Grid.ofRows
private theorem box17503_0_gram119_run24_eq : (box17503_0_gram119_run16.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a882a5a38561947183)) = box17503_0_gram119_run24 := by decide +kernel

private def box17503_0_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram119_run24.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_0_gram119_run32 : Option (Grid 11) := box17503_0_gram119_run32Rows.map Grid.ofRows
private theorem box17503_0_gram119_run32_eq : (box17503_0_gram119_run24.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_0_gram119_run32 := by decide +kernel

private theorem box17503_0_gram119_run : box17503_0_gram118_left.bind (run row17503Orientation.signs 34 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a891a8a38571a4748387a184a1a381a081) = box17503_0_gram119_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a891a8a38571a4748387a184a1a381a081 box17503_0_gram119_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a8 box17503_0_gram119_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4 box17503_0_gram119_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a27172618231213032a882a5a38561947183 box17503_0_gram119_run24_eq (box17503_0_gram119_run32_eq))))

def box17503_0_gram119 : Tree 11 := .close 34 0xa852a27172618231213032a882a5a3856194718387a1a371a2716120321064a7729671a4718397a187a174a192a1a94121a053a891a8a38571a4748387a184a1a381a081
private theorem box17503_0_gram119_checked : box17503_0_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram118_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram119_run (by decide +kernel)

private def box17503_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram118_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_0_gram120_run0 : Option (Grid 11) := box17503_0_gram120_run0Rows.map Grid.ofRows
private theorem box17503_0_gram120_run0_eq : (box17503_0_gram118_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_0_gram120_run0 := by decide +kernel

private theorem box17503_0_gram120_run : box17503_0_gram118_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_0_gram120_run0 :=
  box17503_0_gram120_run0_eq

private def box17503_0_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram120_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram120_left : Option (Grid 11) := box17503_0_gram120_leftRows.map Grid.ofRows
private theorem box17503_0_gram120_left_eq : splitChild? row17503Orientation.signs box17503_0_gram120_run0 0 0 1 8 (156938630867369) false = box17503_0_gram120_left := by decide +kernel

private def box17503_0_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram120_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram120_right : Option (Grid 11) := box17503_0_gram120_rightRows.map Grid.ofRows
private theorem box17503_0_gram120_right_eq : splitChild? row17503Orientation.signs box17503_0_gram120_run0 0 0 1 8 (156938630867369) true = box17503_0_gram120_right := by decide +kernel

private def box17503_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram120_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0512050a8a0818031))).map Grid.toRows)
private def box17503_0_gram121_run0 : Option (Grid 11) := box17503_0_gram121_run0Rows.map Grid.ofRows
private theorem box17503_0_gram121_run0_eq : (box17503_0_gram120_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0512050a8a0818031)) = box17503_0_gram121_run0 := by decide +kernel

private def box17503_0_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram121_run0.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_0_gram121_run8 : Option (Grid 11) := box17503_0_gram121_run8Rows.map Grid.ofRows
private theorem box17503_0_gram121_run8_eq : (box17503_0_gram121_run0.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_0_gram121_run8 := by decide +kernel

private theorem box17503_0_gram121_run : box17503_0_gram120_left.bind (run row17503Orientation.signs 12 0x21a77296a28597a192a1a25182a021a0512050a8a0818031) = box17503_0_gram121_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a1a25182a021a0512050a8a0818031 box17503_0_gram121_run0_eq (box17503_0_gram121_run8_eq)

def box17503_0_gram121 : Tree 11 := .close 12 0x21a77296a28597a192a1a25182a021a0512050a8a0818031
private theorem box17503_0_gram121_checked : box17503_0_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram120_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram121_run (by decide +kernel)

private def box17503_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram120_right.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_0_gram122_run0 : Option (Grid 11) := box17503_0_gram122_run0Rows.map Grid.ofRows
private theorem box17503_0_gram122_run0_eq : (box17503_0_gram120_right.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031)) = box17503_0_gram122_run0 := by decide +kernel

private def box17503_0_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram122_run0.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a4918474839543))).map Grid.toRows)
private def box17503_0_gram122_run8 : Option (Grid 11) := box17503_0_gram122_run8Rows.map Grid.ofRows
private theorem box17503_0_gram122_run8_eq : (box17503_0_gram122_run0.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a4918474839543)) = box17503_0_gram122_run8 := by decide +kernel

private def box17503_0_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram122_run8.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a0))).map Grid.toRows)
private def box17503_0_gram122_run16 : Option (Grid 11) := box17503_0_gram122_run16Rows.map Grid.ofRows
private theorem box17503_0_gram122_run16_eq : (box17503_0_gram122_run8.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a0)) = box17503_0_gram122_run16 := by decide +kernel

private def box17503_0_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram122_run16.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a1))).map Grid.toRows)
private def box17503_0_gram122_run24 : Option (Grid 11) := box17503_0_gram122_run24Rows.map Grid.ofRows
private theorem box17503_0_gram122_run24_eq : (box17503_0_gram122_run16.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a1)) = box17503_0_gram122_run24 := by decide +kernel

private def box17503_0_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram122_run24.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a85198))).map Grid.toRows)
private def box17503_0_gram122_run32 : Option (Grid 11) := box17503_0_gram122_run32Rows.map Grid.ofRows
private theorem box17503_0_gram122_run32_eq : (box17503_0_gram122_run24.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a85198)) = box17503_0_gram122_run32 := by decide +kernel

private def box17503_0_gram122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram122_run32.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a1))).map Grid.toRows)
private def box17503_0_gram122_run40 : Option (Grid 11) := box17503_0_gram122_run40Rows.map Grid.ofRows
private theorem box17503_0_gram122_run40_eq : (box17503_0_gram122_run32.bind (run row17503Orientation.signs 8 0x21a721977296927671838753976297a187a1)) = box17503_0_gram122_run40 := by decide +kernel

private def box17503_0_gram122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram122_run40.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_0_gram122_run48 : Option (Grid 11) := box17503_0_gram122_run48Rows.map Grid.ofRows
private theorem box17503_0_gram122_run48_eq : (box17503_0_gram122_run40.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_0_gram122_run48 := by decide +kernel

private theorem box17503_0_gram122_run : box17503_0_gram120_right.bind (run row17503Orientation.signs 49 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031) = box17503_0_gram122_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031 box17503_0_gram122_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a4918474839543 box17503_0_gram122_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a0 box17503_0_gram122_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a1 box17503_0_gram122_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a85198 box17503_0_gram122_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a721977296927671838753976297a187a1 box17503_0_gram122_run40_eq (box17503_0_gram122_run48_eq))))))

def box17503_0_gram122 : Tree 11 := .close 49 0x21a721977296927671838753976297a187a175a192a172a1a271a25121a051a851987296927671a47183954397a187a174a154a192a172a19381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031
private theorem box17503_0_gram122_checked : box17503_0_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram120_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram122_run (by decide +kernel)

def box17503_0_gram120 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (156938630867369) box17503_0_gram121 box17503_0_gram122
private theorem box17503_0_gram120_checked : box17503_0_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram120_run box17503_0_gram120_left_eq box17503_0_gram120_right_eq box17503_0_gram121_checked box17503_0_gram122_checked

def box17503_0_gram118 : Tree 11 := .split 6 0xa0414031438191a451a484a1 8 10 (-155628454705763) box17503_0_gram119 box17503_0_gram120
private theorem box17503_0_gram118_checked : box17503_0_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram118_run box17503_0_gram118_left_eq box17503_0_gram118_right_eq box17503_0_gram119_checked box17503_0_gram120_checked

def box17503_0_gram114 : Tree 11 := .split 3 0x75a8a0818031 1 10 (77590166124592) box17503_0_gram115 box17503_0_gram118
private theorem box17503_0_gram114_checked : box17503_0_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram113_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram114_run box17503_0_gram114_left_eq box17503_0_gram114_right_eq box17503_0_gram115_checked box17503_0_gram118_checked

private def box17503_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram113_right.bind (run row17503Orientation.signs 8 0x21a053a8a341a0414031438191a851a884a1a0818431))).map Grid.toRows)
private def box17503_0_gram123_run0 : Option (Grid 11) := box17503_0_gram123_run0Rows.map Grid.ofRows
private theorem box17503_0_gram123_run0_eq : (box17503_0_gram113_right.bind (run row17503Orientation.signs 8 0x21a053a8a341a0414031438191a851a884a1a0818431)) = box17503_0_gram123_run0 := by decide +kernel

private def box17503_0_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram123_run0.bind (run row17503Orientation.signs 3 0x21a053a8a341))).map Grid.toRows)
private def box17503_0_gram123_run8 : Option (Grid 11) := box17503_0_gram123_run8Rows.map Grid.ofRows
private theorem box17503_0_gram123_run8_eq : (box17503_0_gram123_run0.bind (run row17503Orientation.signs 3 0x21a053a8a341)) = box17503_0_gram123_run8 := by decide +kernel

private theorem box17503_0_gram123_run : box17503_0_gram113_right.bind (run row17503Orientation.signs 11 0x21a053a8a341a0414031438191a851a884a1a0818431) = box17503_0_gram123_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a053a8a341a0414031438191a851a884a1a0818431 box17503_0_gram123_run0_eq (box17503_0_gram123_run8_eq)

private def box17503_0_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram123_run8 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram123_left : Option (Grid 11) := box17503_0_gram123_leftRows.map Grid.ofRows
private theorem box17503_0_gram123_left_eq : splitChild? row17503Orientation.signs box17503_0_gram123_run8 0 0 1 10 (77590166124592) false = box17503_0_gram123_left := by decide +kernel

private def box17503_0_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram123_run8 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram123_right : Option (Grid 11) := box17503_0_gram123_rightRows.map Grid.ofRows
private theorem box17503_0_gram123_right_eq : splitChild? row17503Orientation.signs box17503_0_gram123_run8 0 0 1 10 (77590166124592) true = box17503_0_gram123_right := by decide +kernel

private def box17503_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram123_left.bind (run row17503Orientation.signs 8 0x75a1752121a05120a21021a950a872969276504397a154a192a172a1a941a04121a0))).map Grid.toRows)
private def box17503_0_gram124_run0 : Option (Grid 11) := box17503_0_gram124_run0Rows.map Grid.ofRows
private theorem box17503_0_gram124_run0_eq : (box17503_0_gram123_left.bind (run row17503Orientation.signs 8 0x75a1752121a05120a21021a950a872969276504397a154a192a172a1a941a04121a0)) = box17503_0_gram124_run0 := by decide +kernel

private def box17503_0_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram124_run0.bind (run row17503Orientation.signs 8 0x75a1752121a05120a21021a950a872969276))).map Grid.toRows)
private def box17503_0_gram124_run8 : Option (Grid 11) := box17503_0_gram124_run8Rows.map Grid.ofRows
private theorem box17503_0_gram124_run8_eq : (box17503_0_gram124_run0.bind (run row17503Orientation.signs 8 0x75a1752121a05120a21021a950a872969276)) = box17503_0_gram124_run8 := by decide +kernel

private def box17503_0_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram124_run8.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_0_gram124_run16 : Option (Grid 11) := box17503_0_gram124_run16Rows.map Grid.ofRows
private theorem box17503_0_gram124_run16_eq : (box17503_0_gram124_run8.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_0_gram124_run16 := by decide +kernel

private theorem box17503_0_gram124_run : box17503_0_gram123_left.bind (run row17503Orientation.signs 17 0x75a1752121a05120a21021a950a872969276504397a154a192a172a1a941a04121a0) = box17503_0_gram124_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x75a1752121a05120a21021a950a872969276504397a154a192a172a1a941a04121a0 box17503_0_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x75a1752121a05120a21021a950a872969276 box17503_0_gram124_run8_eq (box17503_0_gram124_run16_eq))

def box17503_0_gram124 : Tree 11 := .close 17 0x75a1752121a05120a21021a950a872969276504397a154a192a172a1a941a04121a0
private theorem box17503_0_gram124_checked : box17503_0_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram123_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram124_run (by decide +kernel)

private def box17503_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram123_right.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a8729691a471a4748397a187a192a1a081a941))).map Grid.toRows)
private def box17503_0_gram125_run0 : Option (Grid 11) := box17503_0_gram125_run0Rows.map Grid.ofRows
private theorem box17503_0_gram125_run0_eq : (box17503_0_gram123_right.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a8729691a471a4748397a187a192a1a081a941)) = box17503_0_gram125_run0 := by decide +kernel

private def box17503_0_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram125_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a87296))).map Grid.toRows)
private def box17503_0_gram125_run8 : Option (Grid 11) := box17503_0_gram125_run8Rows.map Grid.ofRows
private theorem box17503_0_gram125_run8_eq : (box17503_0_gram125_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a87296)) = box17503_0_gram125_run8 := by decide +kernel

private def box17503_0_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram125_run8.bind (run row17503Orientation.signs 7 0x83212130321021a932a8927682a5))).map Grid.toRows)
private def box17503_0_gram125_run16 : Option (Grid 11) := box17503_0_gram125_run16Rows.map Grid.ofRows
private theorem box17503_0_gram125_run16_eq : (box17503_0_gram125_run8.bind (run row17503Orientation.signs 7 0x83212130321021a932a8927682a5)) = box17503_0_gram125_run16 := by decide +kernel

private theorem box17503_0_gram125_run : box17503_0_gram123_right.bind (run row17503Orientation.signs 23 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a8729691a471a4748397a187a192a1a081a941) = box17503_0_gram125_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a8729691a471a4748397a187a192a1a081a941 box17503_0_gram125_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a87296 box17503_0_gram125_run8_eq (box17503_0_gram125_run16_eq))

def box17503_0_gram125 : Tree 11 := .close 23 0x83212130321021a932a8927682a597a172a1a271a94121a0a31091a8729691a471a4748397a187a192a1a081a941
private theorem box17503_0_gram125_checked : box17503_0_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram123_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram125_run (by decide +kernel)

def box17503_0_gram123 : Tree 11 := .split 11 0x21a053a8a341a0414031438191a851a884a1a0818431 1 10 (77590166124592) box17503_0_gram124 box17503_0_gram125
private theorem box17503_0_gram123_checked : box17503_0_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram113_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram123_run box17503_0_gram123_left_eq box17503_0_gram123_right_eq box17503_0_gram124_checked box17503_0_gram125_checked

def box17503_0_gram113 : Tree 11 := .split 1 0xa285 1 8 (169508286910362) box17503_0_gram114 box17503_0_gram123
private theorem box17503_0_gram113_checked : box17503_0_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram109_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram113_run box17503_0_gram113_left_eq box17503_0_gram113_right_eq box17503_0_gram114_checked box17503_0_gram123_checked

def box17503_0_gram109 : Tree 11 := .split 1 0x51a4 8 10 (-168634836135958) box17503_0_gram110 box17503_0_gram113
private theorem box17503_0_gram109_checked : box17503_0_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram93_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram109_run box17503_0_gram109_left_eq box17503_0_gram109_right_eq box17503_0_gram110_checked box17503_0_gram113_checked

def box17503_0_gram93 : Tree 11 := .split 1 0x8431 1 10 (64583784694397) box17503_0_gram94 box17503_0_gram109
theorem box17503_0_gram93_checked : box17503_0_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram93_run box17503_0_gram93_left_eq box17503_0_gram93_right_eq box17503_0_gram94_checked box17503_0_gram109_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
