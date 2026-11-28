module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram752_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram780_run0 : Option (Grid 11) := box17503_1_gram780_run0Rows.map Grid.ofRows
private theorem box17503_1_gram780_run0_eq : (box17503_1_gram752_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram780_run0 := by decide +kernel

private theorem box17503_1_gram780_run : box17503_1_gram752_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram780_run0 :=
  box17503_1_gram780_run0_eq

private def box17503_1_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram780_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram780_left : Option (Grid 11) := box17503_1_gram780_leftRows.map Grid.ofRows
private theorem box17503_1_gram780_left_eq : splitChild? row17503Orientation.signs box17503_1_gram780_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram780_left := by decide +kernel

private def box17503_1_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram780_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram780_right : Option (Grid 11) := box17503_1_gram780_rightRows.map Grid.ofRows
private theorem box17503_1_gram780_right_eq : splitChild? row17503Orientation.signs box17503_1_gram780_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram780_right := by decide +kernel

private theorem box17503_1_gram781_run : box17503_1_gram780_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram780_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram780_left

private def box17503_1_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram780_left 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram781_left : Option (Grid 11) := box17503_1_gram781_leftRows.map Grid.ofRows
private theorem box17503_1_gram781_left_eq : splitChild? row17503Orientation.signs box17503_1_gram780_left 0 0 1 8 (119903842321146) false = box17503_1_gram781_left := by decide +kernel

private def box17503_1_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram780_left 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram781_right : Option (Grid 11) := box17503_1_gram781_rightRows.map Grid.ofRows
private theorem box17503_1_gram781_right_eq : splitChild? row17503Orientation.signs box17503_1_gram780_left 0 0 1 8 (119903842321146) true = box17503_1_gram781_right := by decide +kernel

private def box17503_1_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram781_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram782_run0 : Option (Grid 11) := box17503_1_gram782_run0Rows.map Grid.ofRows
private theorem box17503_1_gram782_run0_eq : (box17503_1_gram781_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram782_run0 := by decide +kernel

private theorem box17503_1_gram782_run : box17503_1_gram781_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram782_run0 :=
  box17503_1_gram782_run0_eq

private def box17503_1_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram782_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram782_left : Option (Grid 11) := box17503_1_gram782_leftRows.map Grid.ofRows
private theorem box17503_1_gram782_left_eq : splitChild? row17503Orientation.signs box17503_1_gram782_run0 0 0 1 10 (182118449849976) false = box17503_1_gram782_left := by decide +kernel

private def box17503_1_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram782_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram782_right : Option (Grid 11) := box17503_1_gram782_rightRows.map Grid.ofRows
private theorem box17503_1_gram782_right_eq : splitChild? row17503Orientation.signs box17503_1_gram782_run0 0 0 1 10 (182118449849976) true = box17503_1_gram782_right := by decide +kernel

private def box17503_1_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram782_left.bind (run row17503Orientation.signs 8 0x82a0a28551a4605254a182a0a25050a851a4a081))).map Grid.toRows)
private def box17503_1_gram783_run0 : Option (Grid 11) := box17503_1_gram783_run0Rows.map Grid.ofRows
private theorem box17503_1_gram783_run0_eq : (box17503_1_gram782_left.bind (run row17503Orientation.signs 8 0x82a0a28551a4605254a182a0a25050a851a4a081)) = box17503_1_gram783_run0 := by decide +kernel

private def box17503_1_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram783_run0.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_1_gram783_run8 : Option (Grid 11) := box17503_1_gram783_run8Rows.map Grid.ofRows
private theorem box17503_1_gram783_run8_eq : (box17503_1_gram783_run0.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_1_gram783_run8 := by decide +kernel

private theorem box17503_1_gram783_run : box17503_1_gram782_left.bind (run row17503Orientation.signs 10 0x82a0a28551a4605254a182a0a25050a851a4a081) = box17503_1_gram783_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a28551a4605254a182a0a25050a851a4a081 box17503_1_gram783_run0_eq (box17503_1_gram783_run8_eq)

private def box17503_1_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram783_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram783_left : Option (Grid 11) := box17503_1_gram783_leftRows.map Grid.ofRows
private theorem box17503_1_gram783_left_eq : splitChild? row17503Orientation.signs box17503_1_gram783_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram783_left := by decide +kernel

private def box17503_1_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram783_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram783_right : Option (Grid 11) := box17503_1_gram783_rightRows.map Grid.ofRows
private theorem box17503_1_gram783_right_eq : splitChild? row17503Orientation.signs box17503_1_gram783_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram783_right := by decide +kernel

private def box17503_1_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram783_left.bind (run row17503Orientation.signs 8 0x91a4a981a285928591a4954354a1a9819381438121a053a851a882a5a28591a484a1a981a381))).map Grid.toRows)
private def box17503_1_gram784_run0 : Option (Grid 11) := box17503_1_gram784_run0Rows.map Grid.ofRows
private theorem box17503_1_gram784_run0_eq : (box17503_1_gram783_left.bind (run row17503Orientation.signs 8 0x91a4a981a285928591a4954354a1a9819381438121a053a851a882a5a28591a484a1a981a381)) = box17503_1_gram784_run0 := by decide +kernel

private def box17503_1_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram784_run0.bind (run row17503Orientation.signs 8 0x91a4a981a285928591a4954354a1a9819381438121a0))).map Grid.toRows)
private def box17503_1_gram784_run8 : Option (Grid 11) := box17503_1_gram784_run8Rows.map Grid.ofRows
private theorem box17503_1_gram784_run8_eq : (box17503_1_gram784_run0.bind (run row17503Orientation.signs 8 0x91a4a981a285928591a4954354a1a9819381438121a0)) = box17503_1_gram784_run8 := by decide +kernel

private def box17503_1_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram784_run8.bind (run row17503Orientation.signs 3 0x91a4a981a285))).map Grid.toRows)
private def box17503_1_gram784_run16 : Option (Grid 11) := box17503_1_gram784_run16Rows.map Grid.ofRows
private theorem box17503_1_gram784_run16_eq : (box17503_1_gram784_run8.bind (run row17503Orientation.signs 3 0x91a4a981a285)) = box17503_1_gram784_run16 := by decide +kernel

private theorem box17503_1_gram784_run : box17503_1_gram783_left.bind (run row17503Orientation.signs 19 0x91a4a981a285928591a4954354a1a9819381438121a053a851a882a5a28591a484a1a981a381) = box17503_1_gram784_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4a981a285928591a4954354a1a9819381438121a053a851a882a5a28591a484a1a981a381 box17503_1_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4a981a285928591a4954354a1a9819381438121a0 box17503_1_gram784_run8_eq (box17503_1_gram784_run16_eq))

private def box17503_1_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram784_run16 0 0 1 8 (107374905364280) false).map Grid.toRows)
private def box17503_1_gram784_left : Option (Grid 11) := box17503_1_gram784_leftRows.map Grid.ofRows
private theorem box17503_1_gram784_left_eq : splitChild? row17503Orientation.signs box17503_1_gram784_run16 0 0 1 8 (107374905364280) false = box17503_1_gram784_left := by decide +kernel

private def box17503_1_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram784_run16 0 0 1 8 (107374905364280) true).map Grid.toRows)
private def box17503_1_gram784_right : Option (Grid 11) := box17503_1_gram784_rightRows.map Grid.ofRows
private theorem box17503_1_gram784_right_eq : splitChild? row17503Orientation.signs box17503_1_gram784_run16 0 0 1 8 (107374905364280) true = box17503_1_gram784_right := by decide +kernel

private def box17503_1_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram784_left.bind (run row17503Orientation.signs 8 0x905292a19081a94191802180918490849083906284a140a193818031))).map Grid.toRows)
private def box17503_1_gram785_run0 : Option (Grid 11) := box17503_1_gram785_run0Rows.map Grid.ofRows
private theorem box17503_1_gram785_run0_eq : (box17503_1_gram784_left.bind (run row17503Orientation.signs 8 0x905292a19081a94191802180918490849083906284a140a193818031)) = box17503_1_gram785_run0 := by decide +kernel

private def box17503_1_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram785_run0.bind (run row17503Orientation.signs 6 0x905292a19081a94191802180))).map Grid.toRows)
private def box17503_1_gram785_run8 : Option (Grid 11) := box17503_1_gram785_run8Rows.map Grid.ofRows
private theorem box17503_1_gram785_run8_eq : (box17503_1_gram785_run0.bind (run row17503Orientation.signs 6 0x905292a19081a94191802180)) = box17503_1_gram785_run8 := by decide +kernel

private theorem box17503_1_gram785_run : box17503_1_gram784_left.bind (run row17503Orientation.signs 14 0x905292a19081a94191802180918490849083906284a140a193818031) = box17503_1_gram785_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a19081a94191802180918490849083906284a140a193818031 box17503_1_gram785_run0_eq (box17503_1_gram785_run8_eq)

def box17503_1_gram785 : Tree 11 := .close 14 0x905292a19081a94191802180918490849083906284a140a193818031
private theorem box17503_1_gram785_checked : box17503_1_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram784_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram785_run (by decide +kernel)

private def box17503_1_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram784_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891a8a98591a490849083a9439543906284a1a3819381438140818031))).map Grid.toRows)
private def box17503_1_gram786_run0 : Option (Grid 11) := box17503_1_gram786_run0Rows.map Grid.ofRows
private theorem box17503_1_gram786_run0_eq : (box17503_1_gram784_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891a8a98591a490849083a9439543906284a1a3819381438140818031)) = box17503_1_gram786_run0 := by decide +kernel

private def box17503_1_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram786_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891a8a98591a490849083a943))).map Grid.toRows)
private def box17503_1_gram786_run8 : Option (Grid 11) := box17503_1_gram786_run8Rows.map Grid.ofRows
private theorem box17503_1_gram786_run8_eq : (box17503_1_gram786_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891a8a98591a490849083a943)) = box17503_1_gram786_run8 := by decide +kernel

private def box17503_1_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram786_run8.bind (run row17503Orientation.signs 5 0xa92191802130321032a9))).map Grid.toRows)
private def box17503_1_gram786_run16 : Option (Grid 11) := box17503_1_gram786_run16Rows.map Grid.ofRows
private theorem box17503_1_gram786_run16_eq : (box17503_1_gram786_run8.bind (run row17503Orientation.signs 5 0xa92191802130321032a9)) = box17503_1_gram786_run16 := by decide +kernel

private theorem box17503_1_gram786_run : box17503_1_gram784_right.bind (run row17503Orientation.signs 21 0xa92191802130321032a921a993a891a8a98591a490849083a9439543906284a1a3819381438140818031) = box17503_1_gram786_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa92191802130321032a921a993a891a8a98591a490849083a9439543906284a1a3819381438140818031 box17503_1_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa92191802130321032a921a993a891a8a98591a490849083a943 box17503_1_gram786_run8_eq (box17503_1_gram786_run16_eq))

def box17503_1_gram786 : Tree 11 := .close 21 0xa92191802130321032a921a993a891a8a98591a490849083a9439543906284a1a3819381438140818031
private theorem box17503_1_gram786_checked : box17503_1_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram784_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram786_run (by decide +kernel)

def box17503_1_gram784 : Tree 11 := .split 19 0x91a4a981a285928591a4954354a1a9819381438121a053a851a882a5a28591a484a1a981a381 1 8 (107374905364280) box17503_1_gram785 box17503_1_gram786
private theorem box17503_1_gram784_checked : box17503_1_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram783_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram784_run box17503_1_gram784_left_eq box17503_1_gram784_right_eq box17503_1_gram785_checked box17503_1_gram786_checked

private def box17503_1_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram783_right.bind (run row17503Orientation.signs 8 0x8094905290419285954354a19381438182a0431053a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram787_run0 : Option (Grid 11) := box17503_1_gram787_run0Rows.map Grid.ofRows
private theorem box17503_1_gram787_run0_eq : (box17503_1_gram783_right.bind (run row17503Orientation.signs 8 0x8094905290419285954354a19381438182a0431053a851a8918484a140a1a381a081)) = box17503_1_gram787_run0 := by decide +kernel

private def box17503_1_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram787_run0.bind (run row17503Orientation.signs 8 0x8094905290419285954354a19381438182a0))).map Grid.toRows)
private def box17503_1_gram787_run8 : Option (Grid 11) := box17503_1_gram787_run8Rows.map Grid.ofRows
private theorem box17503_1_gram787_run8_eq : (box17503_1_gram787_run0.bind (run row17503Orientation.signs 8 0x8094905290419285954354a19381438182a0)) = box17503_1_gram787_run8 := by decide +kernel

private def box17503_1_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram787_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_1_gram787_run16 : Option (Grid 11) := box17503_1_gram787_run16Rows.map Grid.ofRows
private theorem box17503_1_gram787_run16_eq : (box17503_1_gram787_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_1_gram787_run16 := by decide +kernel

private theorem box17503_1_gram787_run : box17503_1_gram783_right.bind (run row17503Orientation.signs 17 0x8094905290419285954354a19381438182a0431053a851a8918484a140a1a381a081) = box17503_1_gram787_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905290419285954354a19381438182a0431053a851a8918484a140a1a381a081 box17503_1_gram787_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905290419285954354a19381438182a0 box17503_1_gram787_run8_eq (box17503_1_gram787_run16_eq))

def box17503_1_gram787 : Tree 11 := .close 17 0x8094905290419285954354a19381438182a0431053a851a8918484a140a1a381a081
private theorem box17503_1_gram787_checked : box17503_1_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram783_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram787_run (by decide +kernel)

def box17503_1_gram783 : Tree 11 := .split 10 0x82a0a28551a4605254a182a0a25050a851a4a081 8 10 (-78446336151048) box17503_1_gram784 box17503_1_gram787
private theorem box17503_1_gram783_checked : box17503_1_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram782_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram783_run box17503_1_gram783_left_eq box17503_1_gram783_right_eq box17503_1_gram784_checked box17503_1_gram787_checked

private def box17503_1_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram782_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4a081a041a031))).map Grid.toRows)
private def box17503_1_gram788_run0 : Option (Grid 11) := box17503_1_gram788_run0Rows.map Grid.ofRows
private theorem box17503_1_gram788_run0_eq : (box17503_1_gram782_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4a081a041a031)) = box17503_1_gram788_run0 := by decide +kernel

private def box17503_1_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram788_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_1_gram788_run8 : Option (Grid 11) := box17503_1_gram788_run8Rows.map Grid.ofRows
private theorem box17503_1_gram788_run8_eq : (box17503_1_gram788_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_1_gram788_run8 := by decide +kernel

private theorem box17503_1_gram788_run : box17503_1_gram782_right.bind (run row17503Orientation.signs 9 0x51a454a151a454a151a851a4a081a041a031) = box17503_1_gram788_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a151a851a4a081a041a031 box17503_1_gram788_run0_eq (box17503_1_gram788_run8_eq)

private def box17503_1_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram788_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram788_left : Option (Grid 11) := box17503_1_gram788_leftRows.map Grid.ofRows
private theorem box17503_1_gram788_left_eq : splitChild? row17503Orientation.signs box17503_1_gram788_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram788_left := by decide +kernel

private def box17503_1_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram788_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram788_right : Option (Grid 11) := box17503_1_gram788_rightRows.map Grid.ofRows
private theorem box17503_1_gram788_right_eq : splitChild? row17503Orientation.signs box17503_1_gram788_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram788_right := by decide +kernel

private def box17503_1_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram788_left.bind (run row17503Orientation.signs 8 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a250215053a891a851a850a891a484a150a1a381))).map Grid.toRows)
private def box17503_1_gram789_run0 : Option (Grid 11) := box17503_1_gram789_run0Rows.map Grid.ofRows
private theorem box17503_1_gram789_run0_eq : (box17503_1_gram788_left.bind (run row17503Orientation.signs 8 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a250215053a891a851a850a891a484a150a1a381)) = box17503_1_gram789_run0 := by decide +kernel

private def box17503_1_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram789_run0.bind (run row17503Orientation.signs 8 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a2502150))).map Grid.toRows)
private def box17503_1_gram789_run8 : Option (Grid 11) := box17503_1_gram789_run8Rows.map Grid.ofRows
private theorem box17503_1_gram789_run8_eq : (box17503_1_gram789_run0.bind (run row17503Orientation.signs 8 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a2502150)) = box17503_1_gram789_run8 := by decide +kernel

private def box17503_1_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram789_run8.bind (run row17503Orientation.signs 8 0x9381a28591a482a3a981a28591a482a3a981))).map Grid.toRows)
private def box17503_1_gram789_run16 : Option (Grid 11) := box17503_1_gram789_run16Rows.map Grid.ofRows
private theorem box17503_1_gram789_run16_eq : (box17503_1_gram789_run8.bind (run row17503Orientation.signs 8 0x9381a28591a482a3a981a28591a482a3a981)) = box17503_1_gram789_run16 := by decide +kernel

private def box17503_1_gram789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram789_run16.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_1_gram789_run24 : Option (Grid 11) := box17503_1_gram789_run24Rows.map Grid.ofRows
private theorem box17503_1_gram789_run24_eq : (box17503_1_gram789_run16.bind (run row17503Orientation.signs 1 0x9381)) = box17503_1_gram789_run24 := by decide +kernel

private theorem box17503_1_gram789_run : box17503_1_gram788_left.bind (run row17503Orientation.signs 25 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a250215053a891a851a850a891a484a150a1a381) = box17503_1_gram789_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a250215053a891a851a850a891a484a150a1a381 box17503_1_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a2502150 box17503_1_gram789_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9381a28591a482a3a981a28591a482a3a981 box17503_1_gram789_run16_eq (box17503_1_gram789_run24_eq)))

private def box17503_1_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram789_run24 0 0 1 8 (107374905364280) false).map Grid.toRows)
private def box17503_1_gram789_left : Option (Grid 11) := box17503_1_gram789_leftRows.map Grid.ofRows
private theorem box17503_1_gram789_left_eq : splitChild? row17503Orientation.signs box17503_1_gram789_run24 0 0 1 8 (107374905364280) false = box17503_1_gram789_left := by decide +kernel

private def box17503_1_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram789_run24 0 0 1 8 (107374905364280) true).map Grid.toRows)
private def box17503_1_gram789_right : Option (Grid 11) := box17503_1_gram789_rightRows.map Grid.ofRows
private theorem box17503_1_gram789_right_eq : splitChild? row17503Orientation.signs box17503_1_gram789_run24 0 0 1 8 (107374905364280) true = box17503_1_gram789_right := by decide +kernel

private def box17503_1_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram789_left.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a943906284a1a38193814381a081908190318031))).map Grid.toRows)
private def box17503_1_gram790_run0 : Option (Grid 11) := box17503_1_gram790_run0Rows.map Grid.ofRows
private theorem box17503_1_gram790_run0_eq : (box17503_1_gram789_left.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a943906284a1a38193814381a081908190318031)) = box17503_1_gram790_run0 := by decide +kernel

private def box17503_1_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram790_run0.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a9439062))).map Grid.toRows)
private def box17503_1_gram790_run8 : Option (Grid 11) := box17503_1_gram790_run8Rows.map Grid.ofRows
private theorem box17503_1_gram790_run8_eq : (box17503_1_gram790_run0.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a9439062)) = box17503_1_gram790_run8 := by decide +kernel

private def box17503_1_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram790_run8.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819180215095a851a8))).map Grid.toRows)
private def box17503_1_gram790_run16 : Option (Grid 11) := box17503_1_gram790_run16Rows.map Grid.ofRows
private theorem box17503_1_gram790_run16_eq : (box17503_1_gram790_run8.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819180215095a851a8)) = box17503_1_gram790_run16 := by decide +kernel

private def box17503_1_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram790_run16.bind (run row17503Orientation.signs 3 0x109891a4a943))).map Grid.toRows)
private def box17503_1_gram790_run24 : Option (Grid 11) := box17503_1_gram790_run24Rows.map Grid.ofRows
private theorem box17503_1_gram790_run24_eq : (box17503_1_gram790_run16.bind (run row17503Orientation.signs 3 0x109891a4a943)) = box17503_1_gram790_run24 := by decide +kernel

private theorem box17503_1_gram790_run : box17503_1_gram789_left.bind (run row17503Orientation.signs 27 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a943906284a1a38193814381a081908190318031) = box17503_1_gram790_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a943906284a1a38193814381a081908190318031 box17503_1_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a9439062 box17503_1_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x109891a4a943905292a1938143819180215095a851a8 box17503_1_gram790_run16_eq (box17503_1_gram790_run24_eq)))

def box17503_1_gram790 : Tree 11 := .close 27 0x109891a4a943905292a1938143819180215095a851a850a8a985a28591a495a382a3a943906284a1a38193814381a081908190318031
private theorem box17503_1_gram790_checked : box17503_1_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram789_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram790_run (by decide +kernel)

private def box17503_1_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram789_right.bind (run row17503Orientation.signs 8 0x905292a19081a9419031213032a993a891a8a985a28591a495a382a3a943a381938143818031))).map Grid.toRows)
private def box17503_1_gram791_run0 : Option (Grid 11) := box17503_1_gram791_run0Rows.map Grid.ofRows
private theorem box17503_1_gram791_run0_eq : (box17503_1_gram789_right.bind (run row17503Orientation.signs 8 0x905292a19081a9419031213032a993a891a8a985a28591a495a382a3a943a381938143818031)) = box17503_1_gram791_run0 := by decide +kernel

private def box17503_1_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram791_run0.bind (run row17503Orientation.signs 8 0x905292a19081a9419031213032a993a891a8a985a285))).map Grid.toRows)
private def box17503_1_gram791_run8 : Option (Grid 11) := box17503_1_gram791_run8Rows.map Grid.ofRows
private theorem box17503_1_gram791_run8_eq : (box17503_1_gram791_run0.bind (run row17503Orientation.signs 8 0x905292a19081a9419031213032a993a891a8a985a285)) = box17503_1_gram791_run8 := by decide +kernel

private def box17503_1_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram791_run8.bind (run row17503Orientation.signs 3 0x905292a19081))).map Grid.toRows)
private def box17503_1_gram791_run16 : Option (Grid 11) := box17503_1_gram791_run16Rows.map Grid.ofRows
private theorem box17503_1_gram791_run16_eq : (box17503_1_gram791_run8.bind (run row17503Orientation.signs 3 0x905292a19081)) = box17503_1_gram791_run16 := by decide +kernel

private theorem box17503_1_gram791_run : box17503_1_gram789_right.bind (run row17503Orientation.signs 19 0x905292a19081a9419031213032a993a891a8a985a28591a495a382a3a943a381938143818031) = box17503_1_gram791_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905292a19081a9419031213032a993a891a8a985a28591a495a382a3a943a381938143818031 box17503_1_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a19081a9419031213032a993a891a8a985a285 box17503_1_gram791_run8_eq (box17503_1_gram791_run16_eq))

def box17503_1_gram791 : Tree 11 := .close 19 0x905292a19081a9419031213032a993a891a8a985a28591a495a382a3a943a381938143818031
private theorem box17503_1_gram791_checked : box17503_1_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram789_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram791_run (by decide +kernel)

def box17503_1_gram789 : Tree 11 := .split 25 0x9381a28591a482a3a981a28591a482a3a9813210a28591a46052a98182a0a250215053a891a851a850a891a484a150a1a381 1 8 (107374905364280) box17503_1_gram790 box17503_1_gram791
private theorem box17503_1_gram789_checked : box17503_1_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram788_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram789_run box17503_1_gram789_left_eq box17503_1_gram789_right_eq box17503_1_gram790_checked box17503_1_gram791_checked

private def box17503_1_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram788_right.bind (run row17503Orientation.signs 8 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a081))).map Grid.toRows)
private def box17503_1_gram792_run0 : Option (Grid 11) := box17503_1_gram792_run0Rows.map Grid.ofRows
private theorem box17503_1_gram792_run0_eq : (box17503_1_gram788_right.bind (run row17503Orientation.signs 8 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a081)) = box17503_1_gram792_run0 := by decide +kernel

private def box17503_1_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram792_run0.bind (run row17503Orientation.signs 8 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250))).map Grid.toRows)
private def box17503_1_gram792_run8 : Option (Grid 11) := box17503_1_gram792_run8Rows.map Grid.ofRows
private theorem box17503_1_gram792_run8_eq : (box17503_1_gram792_run0.bind (run row17503Orientation.signs 8 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250)) = box17503_1_gram792_run8 := by decide +kernel

private def box17503_1_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram792_run8.bind (run row17503Orientation.signs 7 0x91a4906292859543a981938153a8))).map Grid.toRows)
private def box17503_1_gram792_run16 : Option (Grid 11) := box17503_1_gram792_run16Rows.map Grid.ofRows
private theorem box17503_1_gram792_run16_eq : (box17503_1_gram792_run8.bind (run row17503Orientation.signs 7 0x91a4906292859543a981938153a8)) = box17503_1_gram792_run16 := by decide +kernel

private theorem box17503_1_gram792_run : box17503_1_gram788_right.bind (run row17503Orientation.signs 23 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a081) = box17503_1_gram792_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a081 box17503_1_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250 box17503_1_gram792_run8_eq (box17503_1_gram792_run16_eq))

private def box17503_1_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram792_run16 0 0 1 8 (107374905364280) false).map Grid.toRows)
private def box17503_1_gram792_left : Option (Grid 11) := box17503_1_gram792_leftRows.map Grid.ofRows
private theorem box17503_1_gram792_left_eq : splitChild? row17503Orientation.signs box17503_1_gram792_run16 0 0 1 8 (107374905364280) false = box17503_1_gram792_left := by decide +kernel

private def box17503_1_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram792_run16 0 0 1 8 (107374905364280) true).map Grid.toRows)
private def box17503_1_gram792_right : Option (Grid 11) := box17503_1_gram792_rightRows.map Grid.ofRows
private theorem box17503_1_gram792_right_eq : splitChild? row17503Orientation.signs box17503_1_gram792_run16 0 0 1 8 (107374905364280) true = box17503_1_gram792_right := by decide +kernel

private def box17503_1_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram792_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920a9859285918490849083954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_1_gram793_run0 : Option (Grid 11) := box17503_1_gram793_run0Rows.map Grid.ofRows
private theorem box17503_1_gram793_run0_eq : (box17503_1_gram792_left.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920a9859285918490849083954384a140a193814381a0818031)) = box17503_1_gram793_run0 := by decide +kernel

private def box17503_1_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram793_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920a985928591849084))).map Grid.toRows)
private def box17503_1_gram793_run8 : Option (Grid 11) := box17503_1_gram793_run8Rows.map Grid.ofRows
private theorem box17503_1_gram793_run8_eq : (box17503_1_gram793_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a920a985928591849084)) = box17503_1_gram793_run8 := by decide +kernel

private def box17503_1_gram793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram793_run8.bind (run row17503Orientation.signs 3 0x905292a19081))).map Grid.toRows)
private def box17503_1_gram793_run16 : Option (Grid 11) := box17503_1_gram793_run16Rows.map Grid.ofRows
private theorem box17503_1_gram793_run16_eq : (box17503_1_gram793_run8.bind (run row17503Orientation.signs 3 0x905292a19081)) = box17503_1_gram793_run16 := by decide +kernel

private theorem box17503_1_gram793_run : box17503_1_gram792_left.bind (run row17503Orientation.signs 19 0x905292a19081a94121a09180a920a9859285918490849083954384a140a193814381a0818031) = box17503_1_gram793_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905292a19081a94121a09180a920a9859285918490849083954384a140a193814381a0818031 box17503_1_gram793_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a19081a94121a09180a920a985928591849084 box17503_1_gram793_run8_eq (box17503_1_gram793_run16_eq))

def box17503_1_gram793 : Tree 11 := .close 19 0x905292a19081a94121a09180a920a9859285918490849083954384a140a193814381a0818031
private theorem box17503_1_gram793_checked : box17503_1_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram792_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram793_run (by decide +kernel)

private def box17503_1_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram792_right.bind (run row17503Orientation.signs 8 0x8094905292a892a39083a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram794_run0 : Option (Grid 11) := box17503_1_gram794_run0Rows.map Grid.ofRows
private theorem box17503_1_gram794_run0_eq : (box17503_1_gram792_right.bind (run row17503Orientation.signs 8 0x8094905292a892a39083a94384a140a1a981a38193814381a0818031)) = box17503_1_gram794_run0 := by decide +kernel

private def box17503_1_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram794_run0.bind (run row17503Orientation.signs 6 0x8094905292a892a39083a943))).map Grid.toRows)
private def box17503_1_gram794_run8 : Option (Grid 11) := box17503_1_gram794_run8Rows.map Grid.ofRows
private theorem box17503_1_gram794_run8_eq : (box17503_1_gram794_run0.bind (run row17503Orientation.signs 6 0x8094905292a892a39083a943)) = box17503_1_gram794_run8 := by decide +kernel

private theorem box17503_1_gram794_run : box17503_1_gram792_right.bind (run row17503Orientation.signs 14 0x8094905292a892a39083a94384a140a1a981a38193814381a0818031) = box17503_1_gram794_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a892a39083a94384a140a1a981a38193814381a0818031 box17503_1_gram794_run0_eq (box17503_1_gram794_run8_eq)

def box17503_1_gram794 : Tree 11 := .close 14 0x8094905292a892a39083a94384a140a1a981a38193814381a0818031
private theorem box17503_1_gram794_checked : box17503_1_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram792_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram794_run (by decide +kernel)

def box17503_1_gram792 : Tree 11 := .split 23 0x91a4906292859543a981938153a8a28591a4605254a1a981438182a0a250a310431051a850a891a484a140a1a081 1 8 (107374905364280) box17503_1_gram793 box17503_1_gram794
private theorem box17503_1_gram792_checked : box17503_1_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram788_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram792_run box17503_1_gram792_left_eq box17503_1_gram792_right_eq box17503_1_gram793_checked box17503_1_gram794_checked

def box17503_1_gram788 : Tree 11 := .split 9 0x51a454a151a454a151a851a4a081a041a031 8 10 (-78446336151048) box17503_1_gram789 box17503_1_gram792
private theorem box17503_1_gram788_checked : box17503_1_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram782_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram788_run box17503_1_gram788_left_eq box17503_1_gram788_right_eq box17503_1_gram789_checked box17503_1_gram792_checked

def box17503_1_gram782 : Tree 11 := .split 1 0x8031 1 10 (182118449849976) box17503_1_gram783 box17503_1_gram788
private theorem box17503_1_gram782_checked : box17503_1_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram781_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram782_run box17503_1_gram782_left_eq box17503_1_gram782_right_eq box17503_1_gram783_checked box17503_1_gram788_checked

private def box17503_1_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram781_right.bind (run row17503Orientation.signs 4 0x91a451a4a9818031))).map Grid.toRows)
private def box17503_1_gram795_run0 : Option (Grid 11) := box17503_1_gram795_run0Rows.map Grid.ofRows
private theorem box17503_1_gram795_run0_eq : (box17503_1_gram781_right.bind (run row17503Orientation.signs 4 0x91a451a4a9818031)) = box17503_1_gram795_run0 := by decide +kernel

private theorem box17503_1_gram795_run : box17503_1_gram781_right.bind (run row17503Orientation.signs 4 0x91a451a4a9818031) = box17503_1_gram795_run0 :=
  box17503_1_gram795_run0_eq

private def box17503_1_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram795_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram795_left : Option (Grid 11) := box17503_1_gram795_leftRows.map Grid.ofRows
private theorem box17503_1_gram795_left_eq : splitChild? row17503Orientation.signs box17503_1_gram795_run0 0 0 1 10 (182118449849976) false = box17503_1_gram795_left := by decide +kernel

private def box17503_1_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram795_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram795_right : Option (Grid 11) := box17503_1_gram795_rightRows.map Grid.ofRows
private theorem box17503_1_gram795_right_eq : splitChild? row17503Orientation.signs box17503_1_gram795_run0 0 0 1 10 (182118449849976) true = box17503_1_gram795_right := by decide +kernel

private def box17503_1_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram795_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a98191a451a454a1a981438153a851a891a484a140a1a981a371))).map Grid.toRows)
private def box17503_1_gram796_run0 : Option (Grid 11) := box17503_1_gram796_run0Rows.map Grid.ofRows
private theorem box17503_1_gram796_run0_eq : (box17503_1_gram795_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a98191a451a454a1a981438153a851a891a484a140a1a981a371)) = box17503_1_gram796_run0 := by decide +kernel

private def box17503_1_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram796_run0.bind (run row17503Orientation.signs 8 0x91a4504354a1a98191a451a454a1a981))).map Grid.toRows)
private def box17503_1_gram796_run8 : Option (Grid 11) := box17503_1_gram796_run8Rows.map Grid.ofRows
private theorem box17503_1_gram796_run8_eq : (box17503_1_gram796_run0.bind (run row17503Orientation.signs 8 0x91a4504354a1a98191a451a454a1a981)) = box17503_1_gram796_run8 := by decide +kernel

private theorem box17503_1_gram796_run : box17503_1_gram795_left.bind (run row17503Orientation.signs 16 0x91a4504354a1a98191a451a454a1a981438153a851a891a484a140a1a981a371) = box17503_1_gram796_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x91a4504354a1a98191a451a454a1a981438153a851a891a484a140a1a981a371 box17503_1_gram796_run0_eq (box17503_1_gram796_run8_eq)

private def box17503_1_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram796_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram796_left : Option (Grid 11) := box17503_1_gram796_leftRows.map Grid.ofRows
private theorem box17503_1_gram796_left_eq : splitChild? row17503Orientation.signs box17503_1_gram796_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram796_left := by decide +kernel

private def box17503_1_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram796_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram796_right : Option (Grid 11) := box17503_1_gram796_rightRows.map Grid.ofRows
private theorem box17503_1_gram796_right_eq : splitChild? row17503Orientation.signs box17503_1_gram796_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram796_right := by decide +kernel

private def box17503_1_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram796_left.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_1_gram797_run0 : Option (Grid 11) := box17503_1_gram797_run0Rows.map Grid.ofRows
private theorem box17503_1_gram797_run0_eq : (box17503_1_gram796_left.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081)) = box17503_1_gram797_run0 := by decide +kernel

private def box17503_1_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram797_run0.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a8))).map Grid.toRows)
private def box17503_1_gram797_run8 : Option (Grid 11) := box17503_1_gram797_run8Rows.map Grid.ofRows
private theorem box17503_1_gram797_run8_eq : (box17503_1_gram797_run0.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a8)) = box17503_1_gram797_run8 := by decide +kernel

private def box17503_1_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram797_run8.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943))).map Grid.toRows)
private def box17503_1_gram797_run16 : Option (Grid 11) := box17503_1_gram797_run16Rows.map Grid.ofRows
private theorem box17503_1_gram797_run16_eq : (box17503_1_gram797_run8.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943)) = box17503_1_gram797_run16 := by decide +kernel

private def box17503_1_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram797_run16.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a1))).map Grid.toRows)
private def box17503_1_gram797_run24 : Option (Grid 11) := box17503_1_gram797_run24Rows.map Grid.ofRows
private theorem box17503_1_gram797_run24_eq : (box17503_1_gram797_run16.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a1)) = box17503_1_gram797_run24 := by decide +kernel

private def box17503_1_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram797_run24.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a9419231))).map Grid.toRows)
private def box17503_1_gram797_run32 : Option (Grid 11) := box17503_1_gram797_run32Rows.map Grid.ofRows
private theorem box17503_1_gram797_run32_eq : (box17503_1_gram797_run24.bind (run row17503Orientation.signs 8 0x905292319031918095a891a490529381a9419231)) = box17503_1_gram797_run32 := by decide +kernel

private def box17503_1_gram797_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram797_run32.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_1_gram797_run40 : Option (Grid 11) := box17503_1_gram797_run40Rows.map Grid.ofRows
private theorem box17503_1_gram797_run40_eq : (box17503_1_gram797_run32.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_1_gram797_run40 := by decide +kernel

private theorem box17503_1_gram797_run : box17503_1_gram796_left.bind (run row17503Orientation.signs 42 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081) = box17503_1_gram797_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081 box17503_1_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a8 box17503_1_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943 box17503_1_gram797_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a1 box17503_1_gram797_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x905292319031918095a891a490529381a9419231 box17503_1_gram797_run32_eq (box17503_1_gram797_run40_eq)))))

def box17503_1_gram797 : Tree 11 := .close 42 0x905292319031918095a891a490529381a94192319031215095a891a8a98591a4954354a19381a94153a891a8a98591a451a4a943954354a193814381a37153a891a851a850a891a4718387a184a1a981a381a081
private theorem box17503_1_gram797_checked : box17503_1_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram796_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram797_run (by decide +kernel)

private def box17503_1_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram796_right.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a5504354a1938153a891a851a891a4a981a381))).map Grid.toRows)
private def box17503_1_gram798_run0 : Option (Grid 11) := box17503_1_gram798_run0Rows.map Grid.ofRows
private theorem box17503_1_gram798_run0_eq : (box17503_1_gram796_right.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a5504354a1938153a891a851a891a4a981a381)) = box17503_1_gram798_run0 := by decide +kernel

private def box17503_1_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram798_run0.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a55043))).map Grid.toRows)
private def box17503_1_gram798_run8 : Option (Grid 11) := box17503_1_gram798_run8Rows.map Grid.ofRows
private theorem box17503_1_gram798_run8_eq : (box17503_1_gram798_run0.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a55043)) = box17503_1_gram798_run8 := by decide +kernel

private def box17503_1_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram798_run8.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543))).map Grid.toRows)
private def box17503_1_gram798_run16 : Option (Grid 11) := box17503_1_gram798_run16Rows.map Grid.ofRows
private theorem box17503_1_gram798_run16_eq : (box17503_1_gram798_run8.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543)) = box17503_1_gram798_run16 := by decide +kernel

private def box17503_1_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram798_run16.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8))).map Grid.toRows)
private def box17503_1_gram798_run24 : Option (Grid 11) := box17503_1_gram798_run24Rows.map Grid.ofRows
private theorem box17503_1_gram798_run24_eq : (box17503_1_gram798_run16.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8)) = box17503_1_gram798_run24 := by decide +kernel

private def box17503_1_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram798_run24.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a98192319031))).map Grid.toRows)
private def box17503_1_gram798_run32 : Option (Grid 11) := box17503_1_gram798_run32Rows.map Grid.ofRows
private theorem box17503_1_gram798_run32_eq : (box17503_1_gram798_run24.bind (run row17503Orientation.signs 8 0x321032a521a5a293a3919381a941918053a891a49052a391a98192319031)) = box17503_1_gram798_run32 := by decide +kernel

private def box17503_1_gram798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram798_run32.bind (run row17503Orientation.signs 7 0x321032a521a5a293a3919381a941))).map Grid.toRows)
private def box17503_1_gram798_run40 : Option (Grid 11) := box17503_1_gram798_run40Rows.map Grid.ofRows
private theorem box17503_1_gram798_run40_eq : (box17503_1_gram798_run32.bind (run row17503Orientation.signs 7 0x321032a521a5a293a3919381a941)) = box17503_1_gram798_run40 := by decide +kernel

private theorem box17503_1_gram798_run : box17503_1_gram796_right.bind (run row17503Orientation.signs 47 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a5504354a1938153a891a851a891a4a981a381) = box17503_1_gram798_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a5504354a1938153a891a851a891a4a981a381 box17503_1_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a55043 box17503_1_gram798_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543 box17503_1_gram798_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8 box17503_1_gram798_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a521a5a293a3919381a941918053a891a49052a391a98192319031 box17503_1_gram798_run32_eq (box17503_1_gram798_run40_eq)))))

def box17503_1_gram798 : Tree 11 := .close 47 0x321032a521a5a293a3919381a941918053a891a49052a391a9819231903195a891a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a9859543438150a884a5504354a1938153a891a851a891a4a981a381
private theorem box17503_1_gram798_checked : box17503_1_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram796_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram798_run (by decide +kernel)

def box17503_1_gram796 : Tree 11 := .split 16 0x91a4504354a1a98191a451a454a1a981438153a851a891a484a140a1a981a371 8 10 (-78446336151048) box17503_1_gram797 box17503_1_gram798
private theorem box17503_1_gram796_checked : box17503_1_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram795_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram796_run box17503_1_gram796_left_eq box17503_1_gram796_right_eq box17503_1_gram797_checked box17503_1_gram798_checked

private def box17503_1_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram795_right.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031))).map Grid.toRows)
private def box17503_1_gram799_run0 : Option (Grid 11) := box17503_1_gram799_run0Rows.map Grid.ofRows
private theorem box17503_1_gram799_run0_eq : (box17503_1_gram795_right.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031)) = box17503_1_gram799_run0 := by decide +kernel

private def box17503_1_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram799_run0.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a47183))).map Grid.toRows)
private def box17503_1_gram799_run8 : Option (Grid 11) := box17503_1_gram799_run8Rows.map Grid.ofRows
private theorem box17503_1_gram799_run8_eq : (box17503_1_gram799_run0.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a47183)) = box17503_1_gram799_run8 := by decide +kernel

private def box17503_1_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram799_run8.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a19381))).map Grid.toRows)
private def box17503_1_gram799_run16 : Option (Grid 11) := box17503_1_gram799_run16Rows.map Grid.ofRows
private theorem box17503_1_gram799_run16_eq : (box17503_1_gram799_run8.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a19381)) = box17503_1_gram799_run16 := by decide +kernel

private def box17503_1_gram799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram799_run16.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a4))).map Grid.toRows)
private def box17503_1_gram799_run24 : Option (Grid 11) := box17503_1_gram799_run24Rows.map Grid.ofRows
private theorem box17503_1_gram799_run24_eq : (box17503_1_gram799_run16.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a4)) = box17503_1_gram799_run24 := by decide +kernel

private def box17503_1_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram799_run24.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a94397819381))).map Grid.toRows)
private def box17503_1_gram799_run32 : Option (Grid 11) := box17503_1_gram799_run32Rows.map Grid.ofRows
private theorem box17503_1_gram799_run32_eq : (box17503_1_gram799_run24.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a94397819381)) = box17503_1_gram799_run32 := by decide +kernel

private def box17503_1_gram799_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram799_run32.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a8))).map Grid.toRows)
private def box17503_1_gram799_run40 : Option (Grid 11) := box17503_1_gram799_run40Rows.map Grid.ofRows
private theorem box17503_1_gram799_run40_eq : (box17503_1_gram799_run32.bind (run row17503Orientation.signs 8 0x931091a4905293819271a941923190312150321095a893a891a8)) = box17503_1_gram799_run40 := by decide +kernel

private def box17503_1_gram799_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram799_run40.bind (run row17503Orientation.signs 5 0x931091a4905293819271))).map Grid.toRows)
private def box17503_1_gram799_run48 : Option (Grid 11) := box17503_1_gram799_run48Rows.map Grid.ofRows
private theorem box17503_1_gram799_run48_eq : (box17503_1_gram799_run40.bind (run row17503Orientation.signs 5 0x931091a4905293819271)) = box17503_1_gram799_run48 := by decide +kernel

private theorem box17503_1_gram799_run : box17503_1_gram795_right.bind (run row17503Orientation.signs 53 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031) = box17503_1_gram799_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031 box17503_1_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a47183 box17503_1_gram799_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a19381 box17503_1_gram799_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a4 box17503_1_gram799_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a94397819381 box17503_1_gram799_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x931091a4905293819271a941923190312150321095a893a891a8 box17503_1_gram799_run40_eq (box17503_1_gram799_run48_eq))))))

def box17503_1_gram799 : Tree 11 := .close 53 0x931091a4905293819271a941923190312150321095a893a891a85198a98591a451a454a3a943978193814381215095a853a891a850a8a98591a451a495a384a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a154a140a1a981a381a081a031
private theorem box17503_1_gram799_checked : box17503_1_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram795_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram799_run (by decide +kernel)

def box17503_1_gram795 : Tree 11 := .split 4 0x91a451a4a9818031 1 10 (182118449849976) box17503_1_gram796 box17503_1_gram799
private theorem box17503_1_gram795_checked : box17503_1_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram781_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram795_run box17503_1_gram795_left_eq box17503_1_gram795_right_eq box17503_1_gram796_checked box17503_1_gram799_checked

def box17503_1_gram781 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram782 box17503_1_gram795
private theorem box17503_1_gram781_checked : box17503_1_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram780_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram781_run box17503_1_gram781_left_eq box17503_1_gram781_right_eq box17503_1_gram782_checked box17503_1_gram795_checked

private def box17503_1_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram780_right.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a451a8))).map Grid.toRows)
private def box17503_1_gram800_run0 : Option (Grid 11) := box17503_1_gram800_run0Rows.map Grid.ofRows
private theorem box17503_1_gram800_run0_eq : (box17503_1_gram780_right.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a451a8)) = box17503_1_gram800_run0 := by decide +kernel

private theorem box17503_1_gram800_run : box17503_1_gram780_right.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a451a8) = box17503_1_gram800_run0 :=
  box17503_1_gram800_run0_eq

private def box17503_1_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram800_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram800_left : Option (Grid 11) := box17503_1_gram800_leftRows.map Grid.ofRows
private theorem box17503_1_gram800_left_eq : splitChild? row17503Orientation.signs box17503_1_gram800_run0 0 0 1 8 (119903842321146) false = box17503_1_gram800_left := by decide +kernel

private def box17503_1_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram800_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram800_right : Option (Grid 11) := box17503_1_gram800_rightRows.map Grid.ofRows
private theorem box17503_1_gram800_right_eq : splitChild? row17503Orientation.signs box17503_1_gram800_run0 0 0 1 8 (119903842321146) true = box17503_1_gram800_right := by decide +kernel

private def box17503_1_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram800_left.bind (run row17503Orientation.signs 8 0xa28582a0a25053a850a850a454a1408184a0a31051a840a1a0818031))).map Grid.toRows)
private def box17503_1_gram801_run0 : Option (Grid 11) := box17503_1_gram801_run0Rows.map Grid.ofRows
private theorem box17503_1_gram801_run0_eq : (box17503_1_gram800_left.bind (run row17503Orientation.signs 8 0xa28582a0a25053a850a850a454a1408184a0a31051a840a1a0818031)) = box17503_1_gram801_run0 := by decide +kernel

private def box17503_1_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram801_run0.bind (run row17503Orientation.signs 6 0xa28582a0a25053a850a850a4))).map Grid.toRows)
private def box17503_1_gram801_run8 : Option (Grid 11) := box17503_1_gram801_run8Rows.map Grid.ofRows
private theorem box17503_1_gram801_run8_eq : (box17503_1_gram801_run0.bind (run row17503Orientation.signs 6 0xa28582a0a25053a850a850a4)) = box17503_1_gram801_run8 := by decide +kernel

private theorem box17503_1_gram801_run : box17503_1_gram800_left.bind (run row17503Orientation.signs 14 0xa28582a0a25053a850a850a454a1408184a0a31051a840a1a0818031) = box17503_1_gram801_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a25053a850a850a454a1408184a0a31051a840a1a0818031 box17503_1_gram801_run0_eq (box17503_1_gram801_run8_eq)

private def box17503_1_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram801_run8 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram801_left : Option (Grid 11) := box17503_1_gram801_leftRows.map Grid.ofRows
private theorem box17503_1_gram801_left_eq : splitChild? row17503Orientation.signs box17503_1_gram801_run8 0 0 1 10 (182118449849976) false = box17503_1_gram801_left := by decide +kernel

private def box17503_1_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram801_run8 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram801_right : Option (Grid 11) := box17503_1_gram801_rightRows.map Grid.ofRows
private theorem box17503_1_gram801_right_eq : splitChild? row17503Orientation.signs box17503_1_gram801_run8 0 0 1 10 (182118449849976) true = box17503_1_gram801_right := by decide +kernel

private def box17503_1_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram801_left.bind (run row17503Orientation.signs 8 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0431051a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_1_gram802_run0 : Option (Grid 11) := box17503_1_gram802_run0Rows.map Grid.ofRows
private theorem box17503_1_gram802_run0_eq : (box17503_1_gram801_left.bind (run row17503Orientation.signs 8 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0431051a851a4918484a154a140a1a081)) = box17503_1_gram802_run0 := by decide +kernel

private def box17503_1_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram802_run0.bind (run row17503Orientation.signs 8 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0))).map Grid.toRows)
private def box17503_1_gram802_run8 : Option (Grid 11) := box17503_1_gram802_run8Rows.map Grid.ofRows
private theorem box17503_1_gram802_run8_eq : (box17503_1_gram802_run0.bind (run row17503Orientation.signs 8 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0)) = box17503_1_gram802_run8 := by decide +kernel

private def box17503_1_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram802_run8.bind (run row17503Orientation.signs 8 0x90529042504242a1908142a021a0a24042982198a2859285))).map Grid.toRows)
private def box17503_1_gram802_run16 : Option (Grid 11) := box17503_1_gram802_run16Rows.map Grid.ofRows
private theorem box17503_1_gram802_run16_eq : (box17503_1_gram802_run8.bind (run row17503Orientation.signs 8 0x90529042504242a1908142a021a0a24042982198a2859285)) = box17503_1_gram802_run16 := by decide +kernel

private def box17503_1_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram802_run16.bind (run row17503Orientation.signs 4 0x90529042504242a1))).map Grid.toRows)
private def box17503_1_gram802_run24 : Option (Grid 11) := box17503_1_gram802_run24Rows.map Grid.ofRows
private theorem box17503_1_gram802_run24_eq : (box17503_1_gram802_run16.bind (run row17503Orientation.signs 4 0x90529042504242a1)) = box17503_1_gram802_run24 := by decide +kernel

private theorem box17503_1_gram802_run : box17503_1_gram801_left.bind (run row17503Orientation.signs 28 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0431051a851a4918484a154a140a1a081) = box17503_1_gram802_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0431051a851a4918484a154a140a1a081 box17503_1_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0 box17503_1_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90529042504242a1908142a021a0a24042982198a2859285 box17503_1_gram802_run16_eq (box17503_1_gram802_run24_eq)))

def box17503_1_gram802 : Tree 11 := .close 28 0x90529042504242a1908142a021a0a24042982198a28592859184954354a193814381904184a082a0431051a851a4918484a154a140a1a081
private theorem box17503_1_gram802_checked : box17503_1_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram801_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram802_run (by decide +kernel)

private def box17503_1_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram801_right.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a98193814381904154a082a0a3104310918484a140a1a041))).map Grid.toRows)
private def box17503_1_gram803_run0 : Option (Grid 11) := box17503_1_gram803_run0Rows.map Grid.ofRows
private theorem box17503_1_gram803_run0_eq : (box17503_1_gram801_right.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a98193814381904154a082a0a3104310918484a140a1a041)) = box17503_1_gram803_run0 := by decide +kernel

private def box17503_1_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram803_run0.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a981938143819041))).map Grid.toRows)
private def box17503_1_gram803_run8 : Option (Grid 11) := box17503_1_gram803_run8Rows.map Grid.ofRows
private theorem box17503_1_gram803_run8_eq : (box17503_1_gram803_run0.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a981938143819041)) = box17503_1_gram803_run8 := by decide +kernel

private def box17503_1_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram803_run8.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a8))).map Grid.toRows)
private def box17503_1_gram803_run16 : Option (Grid 11) := box17503_1_gram803_run16Rows.map Grid.ofRows
private theorem box17503_1_gram803_run16_eq : (box17503_1_gram803_run8.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a8)) = box17503_1_gram803_run16 := by decide +kernel

private def box17503_1_gram803_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram803_run16.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a9419041))).map Grid.toRows)
private def box17503_1_gram803_run24 : Option (Grid 11) := box17503_1_gram803_run24Rows.map Grid.ofRows
private theorem box17503_1_gram803_run24_eq : (box17503_1_gram803_run16.bind (run row17503Orientation.signs 8 0x905295a192a19081a9419180a92091a49081a9419041)) = box17503_1_gram803_run24 := by decide +kernel

private def box17503_1_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram803_run24.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_1_gram803_run32 : Option (Grid 11) := box17503_1_gram803_run32Rows.map Grid.ofRows
private theorem box17503_1_gram803_run32_eq : (box17503_1_gram803_run24.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_1_gram803_run32 := by decide +kernel

private theorem box17503_1_gram803_run : box17503_1_gram801_right.bind (run row17503Orientation.signs 35 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a98193814381904154a082a0a3104310918484a140a1a041) = box17503_1_gram803_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a98193814381904154a082a0a3104310918484a140a1a041 box17503_1_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a981938143819041 box17503_1_gram803_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a8 box17503_1_gram803_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a19081a9419180a92091a49081a9419041 box17503_1_gram803_run24_eq (box17503_1_gram803_run32_eq))))

def box17503_1_gram803 : Tree 11 := .close 35 0x905295a192a19081a9419180a92091a49081a941904191a4a98090529285954354a121a053a851a8a28551a454a3a98193814381904154a082a0a3104310918484a140a1a041
private theorem box17503_1_gram803_checked : box17503_1_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram801_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram803_run (by decide +kernel)

def box17503_1_gram801 : Tree 11 := .split 14 0xa28582a0a25053a850a850a454a1408184a0a31051a840a1a0818031 1 10 (182118449849976) box17503_1_gram802 box17503_1_gram803
private theorem box17503_1_gram801_checked : box17503_1_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram800_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram801_run box17503_1_gram801_left_eq box17503_1_gram801_right_eq box17503_1_gram802_checked box17503_1_gram803_checked

private def box17503_1_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram800_right.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_1_gram804_run0 : Option (Grid 11) := box17503_1_gram804_run0Rows.map Grid.ofRows
private theorem box17503_1_gram804_run0_eq : (box17503_1_gram800_right.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_1_gram804_run0 := by decide +kernel

private theorem box17503_1_gram804_run : box17503_1_gram800_right.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_1_gram804_run0 :=
  box17503_1_gram804_run0_eq

private def box17503_1_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram804_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram804_left : Option (Grid 11) := box17503_1_gram804_leftRows.map Grid.ofRows
private theorem box17503_1_gram804_left_eq : splitChild? row17503Orientation.signs box17503_1_gram804_run0 0 0 1 10 (182118449849976) false = box17503_1_gram804_left := by decide +kernel

private def box17503_1_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram804_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram804_right : Option (Grid 11) := box17503_1_gram804_rightRows.map Grid.ofRows
private theorem box17503_1_gram804_right_eq : splitChild? row17503Orientation.signs box17503_1_gram804_run0 0 0 1 10 (182118449849976) true = box17503_1_gram804_right := by decide +kernel

private def box17503_1_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram804_left.bind (run row17503Orientation.signs 5 0x50a151a851a454a1a081))).map Grid.toRows)
private def box17503_1_gram805_run0 : Option (Grid 11) := box17503_1_gram805_run0Rows.map Grid.ofRows
private theorem box17503_1_gram805_run0_eq : (box17503_1_gram804_left.bind (run row17503Orientation.signs 5 0x50a151a851a454a1a081)) = box17503_1_gram805_run0 := by decide +kernel

private theorem box17503_1_gram805_run : box17503_1_gram804_left.bind (run row17503Orientation.signs 5 0x50a151a851a454a1a081) = box17503_1_gram805_run0 :=
  box17503_1_gram805_run0_eq

private def box17503_1_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram805_run0 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram805_left : Option (Grid 11) := box17503_1_gram805_leftRows.map Grid.ofRows
private theorem box17503_1_gram805_left_eq : splitChild? row17503Orientation.signs box17503_1_gram805_run0 0 0 8 10 (-52528307726316) false = box17503_1_gram805_left := by decide +kernel

private def box17503_1_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram805_run0 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram805_right : Option (Grid 11) := box17503_1_gram805_rightRows.map Grid.ofRows
private theorem box17503_1_gram805_right_eq : splitChild? row17503Orientation.signs box17503_1_gram805_run0 0 0 8 10 (-52528307726316) true = box17503_1_gram805_right := by decide +kernel

private def box17503_1_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram805_left.bind (run row17503Orientation.signs 8 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981a251215053a851a850a891a484a1a381))).map Grid.toRows)
private def box17503_1_gram806_run0 : Option (Grid 11) := box17503_1_gram806_run0Rows.map Grid.ofRows
private theorem box17503_1_gram806_run0_eq : (box17503_1_gram805_left.bind (run row17503Orientation.signs 8 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981a251215053a851a850a891a484a1a381)) = box17503_1_gram806_run0 := by decide +kernel

private def box17503_1_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram806_run0.bind (run row17503Orientation.signs 8 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981))).map Grid.toRows)
private def box17503_1_gram806_run8 : Option (Grid 11) := box17503_1_gram806_run8Rows.map Grid.ofRows
private theorem box17503_1_gram806_run8_eq : (box17503_1_gram806_run0.bind (run row17503Orientation.signs 8 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981)) = box17503_1_gram806_run8 := by decide +kernel

private def box17503_1_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram806_run8.bind (run row17503Orientation.signs 4 0x91a4a981a28591a4))).map Grid.toRows)
private def box17503_1_gram806_run16 : Option (Grid 11) := box17503_1_gram806_run16Rows.map Grid.ofRows
private theorem box17503_1_gram806_run16_eq : (box17503_1_gram806_run8.bind (run row17503Orientation.signs 4 0x91a4a981a28591a4)) = box17503_1_gram806_run16 := by decide +kernel

private theorem box17503_1_gram806_run : box17503_1_gram805_left.bind (run row17503Orientation.signs 20 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981a251215053a851a850a891a484a1a381) = box17503_1_gram806_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981a251215053a851a850a891a484a1a381 box17503_1_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981 box17503_1_gram806_run8_eq (box17503_1_gram806_run16_eq))

private def box17503_1_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram806_run16 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram806_left : Option (Grid 11) := box17503_1_gram806_leftRows.map Grid.ofRows
private theorem box17503_1_gram806_left_eq : splitChild? row17503Orientation.signs box17503_1_gram806_run16 0 0 1 8 (132432779278012) false = box17503_1_gram806_left := by decide +kernel

private def box17503_1_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram806_run16 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram806_right : Option (Grid 11) := box17503_1_gram806_rightRows.map Grid.ofRows
private theorem box17503_1_gram806_right_eq : splitChild? row17503Orientation.signs box17503_1_gram806_run16 0 0 1 8 (132432779278012) true = box17503_1_gram806_right := by decide +kernel

private def box17503_1_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram806_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a94395439381438182a0918484a1a381a081))).map Grid.toRows)
private def box17503_1_gram807_run0 : Option (Grid 11) := box17503_1_gram807_run0Rows.map Grid.ofRows
private theorem box17503_1_gram807_run0_eq : (box17503_1_gram806_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a985a2859285a94395439381438182a0918484a1a381a081)) = box17503_1_gram807_run0 := by decide +kernel

private def box17503_1_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram807_run0.bind (run row17503Orientation.signs 7 0x82a992a8a298a985a2859285a943))).map Grid.toRows)
private def box17503_1_gram807_run8 : Option (Grid 11) := box17503_1_gram807_run8Rows.map Grid.ofRows
private theorem box17503_1_gram807_run8_eq : (box17503_1_gram807_run0.bind (run row17503Orientation.signs 7 0x82a992a8a298a985a2859285a943)) = box17503_1_gram807_run8 := by decide +kernel

private theorem box17503_1_gram807_run : box17503_1_gram806_left.bind (run row17503Orientation.signs 15 0x82a992a8a298a985a2859285a94395439381438182a0918484a1a381a081) = box17503_1_gram807_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a992a8a298a985a2859285a94395439381438182a0918484a1a381a081 box17503_1_gram807_run0_eq (box17503_1_gram807_run8_eq)

def box17503_1_gram807 : Tree 11 := .close 15 0x82a992a8a298a985a2859285a94395439381438182a0918484a1a381a081
private theorem box17503_1_gram807_checked : box17503_1_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram806_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram807_run (by decide +kernel)

private def box17503_1_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram806_right.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram808_run0 : Option (Grid 11) := box17503_1_gram808_run0Rows.map Grid.ofRows
private theorem box17503_1_gram808_run0_eq : (box17503_1_gram806_right.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943954384a1a981a38193814381a0818031)) = box17503_1_gram808_run0 := by decide +kernel

private def box17503_1_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram808_run0.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943))).map Grid.toRows)
private def box17503_1_gram808_run8 : Option (Grid 11) := box17503_1_gram808_run8Rows.map Grid.ofRows
private theorem box17503_1_gram808_run8_eq : (box17503_1_gram808_run0.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943)) = box17503_1_gram808_run8 := by decide +kernel

private def box17503_1_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram808_run8.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943954354a14381))).map Grid.toRows)
private def box17503_1_gram808_run16 : Option (Grid 11) := box17503_1_gram808_run16Rows.map Grid.ofRows
private theorem box17503_1_gram808_run16_eq : (box17503_1_gram808_run8.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943954354a14381)) = box17503_1_gram808_run16 := by decide +kernel

private def box17503_1_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram808_run16.bind (run row17503Orientation.signs 3 0x21a9a2988295))).map Grid.toRows)
private def box17503_1_gram808_run24 : Option (Grid 11) := box17503_1_gram808_run24Rows.map Grid.ofRows
private theorem box17503_1_gram808_run24_eq : (box17503_1_gram808_run16.bind (run row17503Orientation.signs 3 0x21a9a2988295)) = box17503_1_gram808_run24 := by decide +kernel

private theorem box17503_1_gram808_run : box17503_1_gram806_right.bind (run row17503Orientation.signs 27 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943954384a1a981a38193814381a0818031) = box17503_1_gram808_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943954384a1a981a38193814381a0818031 box17503_1_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943 box17503_1_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a9a2988295a985a285928591a4a943954354a14381 box17503_1_gram808_run16_eq (box17503_1_gram808_run24_eq)))

def box17503_1_gram808 : Tree 11 := .close 27 0x21a9a2988295a985a285928591a4a943954354a1438182a0213032a993a853a851a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_1_gram808_checked : box17503_1_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram806_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram808_run (by decide +kernel)

def box17503_1_gram806 : Tree 11 := .split 20 0x91a4a981a28591a4a98182a0a28582a0321091a454a1a981a251215053a851a850a891a484a1a381 1 8 (132432779278012) box17503_1_gram807 box17503_1_gram808
private theorem box17503_1_gram806_checked : box17503_1_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram805_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram806_run box17503_1_gram806_left_eq box17503_1_gram806_right_eq box17503_1_gram807_checked box17503_1_gram808_checked

private def box17503_1_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram805_right.bind (run row17503Orientation.signs 8 0xa285903182a053a8a2859062605254a1938182a0a250a31051a850a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram809_run0 : Option (Grid 11) := box17503_1_gram809_run0Rows.map Grid.ofRows
private theorem box17503_1_gram809_run0_eq : (box17503_1_gram805_right.bind (run row17503Orientation.signs 8 0xa285903182a053a8a2859062605254a1938182a0a250a31051a850a8918484a1a081)) = box17503_1_gram809_run0 := by decide +kernel

private def box17503_1_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram809_run0.bind (run row17503Orientation.signs 8 0xa285903182a053a8a2859062605254a19381))).map Grid.toRows)
private def box17503_1_gram809_run8 : Option (Grid 11) := box17503_1_gram809_run8Rows.map Grid.ofRows
private theorem box17503_1_gram809_run8_eq : (box17503_1_gram809_run0.bind (run row17503Orientation.signs 8 0xa285903182a053a8a2859062605254a19381)) = box17503_1_gram809_run8 := by decide +kernel

private def box17503_1_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram809_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_1_gram809_run16 : Option (Grid 11) := box17503_1_gram809_run16Rows.map Grid.ofRows
private theorem box17503_1_gram809_run16_eq : (box17503_1_gram809_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_1_gram809_run16 := by decide +kernel

private theorem box17503_1_gram809_run : box17503_1_gram805_right.bind (run row17503Orientation.signs 17 0xa285903182a053a8a2859062605254a1938182a0a250a31051a850a8918484a1a081) = box17503_1_gram809_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285903182a053a8a2859062605254a1938182a0a250a31051a850a8918484a1a081 box17503_1_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285903182a053a8a2859062605254a19381 box17503_1_gram809_run8_eq (box17503_1_gram809_run16_eq))

private def box17503_1_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram809_run16 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram809_left : Option (Grid 11) := box17503_1_gram809_leftRows.map Grid.ofRows
private theorem box17503_1_gram809_left_eq : splitChild? row17503Orientation.signs box17503_1_gram809_run16 0 0 1 8 (132432779278012) false = box17503_1_gram809_left := by decide +kernel

private def box17503_1_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram809_run16 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram809_right : Option (Grid 11) := box17503_1_gram809_rightRows.map Grid.ofRows
private theorem box17503_1_gram809_right_eq : splitChild? row17503Orientation.signs box17503_1_gram809_run16 0 0 1 8 (132432779278012) true = box17503_1_gram809_right := by decide +kernel

private def box17503_1_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram809_left.bind (run row17503Orientation.signs 8 0x809490529285954384a140a193814381a081))).map Grid.toRows)
private def box17503_1_gram810_run0 : Option (Grid 11) := box17503_1_gram810_run0Rows.map Grid.ofRows
private theorem box17503_1_gram810_run0_eq : (box17503_1_gram809_left.bind (run row17503Orientation.signs 8 0x809490529285954384a140a193814381a081)) = box17503_1_gram810_run0 := by decide +kernel

private def box17503_1_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram810_run0.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_1_gram810_run8 : Option (Grid 11) := box17503_1_gram810_run8Rows.map Grid.ofRows
private theorem box17503_1_gram810_run8_eq : (box17503_1_gram810_run0.bind (run row17503Orientation.signs 1 0x8094)) = box17503_1_gram810_run8 := by decide +kernel

private theorem box17503_1_gram810_run : box17503_1_gram809_left.bind (run row17503Orientation.signs 9 0x809490529285954384a140a193814381a081) = box17503_1_gram810_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x809490529285954384a140a193814381a081 box17503_1_gram810_run0_eq (box17503_1_gram810_run8_eq)

def box17503_1_gram810 : Tree 11 := .close 9 0x809490529285954384a140a193814381a081
private theorem box17503_1_gram810_checked : box17503_1_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram809_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram810_run (by decide +kernel)

private def box17503_1_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram809_right.bind (run row17503Orientation.signs 8 0x90a29052a92092a890a892a3a9439543a981a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram811_run0 : Option (Grid 11) := box17503_1_gram811_run0Rows.map Grid.ofRows
private theorem box17503_1_gram811_run0_eq : (box17503_1_gram809_right.bind (run row17503Orientation.signs 8 0x90a29052a92092a890a892a3a9439543a981a38193814381a0818031)) = box17503_1_gram811_run0 := by decide +kernel

private def box17503_1_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram811_run0.bind (run row17503Orientation.signs 6 0x90a29052a92092a890a892a3))).map Grid.toRows)
private def box17503_1_gram811_run8 : Option (Grid 11) := box17503_1_gram811_run8Rows.map Grid.ofRows
private theorem box17503_1_gram811_run8_eq : (box17503_1_gram811_run0.bind (run row17503Orientation.signs 6 0x90a29052a92092a890a892a3)) = box17503_1_gram811_run8 := by decide +kernel

private theorem box17503_1_gram811_run : box17503_1_gram809_right.bind (run row17503Orientation.signs 14 0x90a29052a92092a890a892a3a9439543a981a38193814381a0818031) = box17503_1_gram811_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90a29052a92092a890a892a3a9439543a981a38193814381a0818031 box17503_1_gram811_run0_eq (box17503_1_gram811_run8_eq)

def box17503_1_gram811 : Tree 11 := .close 14 0x90a29052a92092a890a892a3a9439543a981a38193814381a0818031
private theorem box17503_1_gram811_checked : box17503_1_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram811_run (by decide +kernel)

def box17503_1_gram809 : Tree 11 := .split 17 0xa285903182a053a8a2859062605254a1938182a0a250a31051a850a8918484a1a081 1 8 (132432779278012) box17503_1_gram810 box17503_1_gram811
private theorem box17503_1_gram809_checked : box17503_1_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram805_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram809_run box17503_1_gram809_left_eq box17503_1_gram809_right_eq box17503_1_gram810_checked box17503_1_gram811_checked

def box17503_1_gram805 : Tree 11 := .split 5 0x50a151a851a454a1a081 8 10 (-52528307726316) box17503_1_gram806 box17503_1_gram809
private theorem box17503_1_gram805_checked : box17503_1_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram804_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram805_run box17503_1_gram805_left_eq box17503_1_gram805_right_eq box17503_1_gram806_checked box17503_1_gram809_checked

private def box17503_1_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram804_right.bind (run row17503Orientation.signs 8 0x50a184a551a454a151a851a454a1a041))).map Grid.toRows)
private def box17503_1_gram812_run0 : Option (Grid 11) := box17503_1_gram812_run0Rows.map Grid.ofRows
private theorem box17503_1_gram812_run0_eq : (box17503_1_gram804_right.bind (run row17503Orientation.signs 8 0x50a184a551a454a151a851a454a1a041)) = box17503_1_gram812_run0 := by decide +kernel

private theorem box17503_1_gram812_run : box17503_1_gram804_right.bind (run row17503Orientation.signs 8 0x50a184a551a454a151a851a454a1a041) = box17503_1_gram812_run0 :=
  box17503_1_gram812_run0_eq

private def box17503_1_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram812_run0 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram812_left : Option (Grid 11) := box17503_1_gram812_leftRows.map Grid.ofRows
private theorem box17503_1_gram812_left_eq : splitChild? row17503Orientation.signs box17503_1_gram812_run0 0 0 8 10 (-52528307726316) false = box17503_1_gram812_left := by decide +kernel

private def box17503_1_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram812_run0 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram812_right : Option (Grid 11) := box17503_1_gram812_rightRows.map Grid.ofRows
private theorem box17503_1_gram812_right_eq : splitChild? row17503Orientation.signs box17503_1_gram812_run0 0 0 8 10 (-52528307726316) true = box17503_1_gram812_right := by decide +kernel

private def box17503_1_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram812_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98184a591a454a1a981503153a891a851a891a484a1a381))).map Grid.toRows)
private def box17503_1_gram813_run0 : Option (Grid 11) := box17503_1_gram813_run0Rows.map Grid.ofRows
private theorem box17503_1_gram813_run0_eq : (box17503_1_gram812_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98184a591a454a1a981503153a891a851a891a484a1a381)) = box17503_1_gram813_run0 := by decide +kernel

private def box17503_1_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram813_run0.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98184a591a454a1))).map Grid.toRows)
private def box17503_1_gram813_run8 : Option (Grid 11) := box17503_1_gram813_run8Rows.map Grid.ofRows
private theorem box17503_1_gram813_run8_eq : (box17503_1_gram813_run0.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98184a591a454a1)) = box17503_1_gram813_run8 := by decide +kernel

private theorem box17503_1_gram813_run : box17503_1_gram812_left.bind (run row17503Orientation.signs 15 0x91a4a98191a4a98184a591a454a1a981503153a891a851a891a484a1a381) = box17503_1_gram813_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a98191a4a98184a591a454a1a981503153a891a851a891a484a1a381 box17503_1_gram813_run0_eq (box17503_1_gram813_run8_eq)

private def box17503_1_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram813_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram813_left : Option (Grid 11) := box17503_1_gram813_leftRows.map Grid.ofRows
private theorem box17503_1_gram813_left_eq : splitChild? row17503Orientation.signs box17503_1_gram813_run8 0 0 1 8 (132432779278012) false = box17503_1_gram813_left := by decide +kernel

private def box17503_1_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram813_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram813_right : Option (Grid 11) := box17503_1_gram813_rightRows.map Grid.ofRows
private theorem box17503_1_gram813_right_eq : splitChild? row17503Orientation.signs box17503_1_gram813_run8 0 0 1 8 (132432779278012) true = box17503_1_gram813_right := by decide +kernel

private def box17503_1_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram813_left.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a98595a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram814_run0 : Option (Grid 11) := box17503_1_gram814_run0Rows.map Grid.ofRows
private theorem box17503_1_gram814_run0_eq : (box17503_1_gram813_left.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a98595a3a94384a1a38193814381a0818031)) = box17503_1_gram814_run0 := by decide +kernel

private def box17503_1_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram814_run0.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a985))).map Grid.toRows)
private def box17503_1_gram814_run8 : Option (Grid 11) := box17503_1_gram814_run8Rows.map Grid.ofRows
private theorem box17503_1_gram814_run8_eq : (box17503_1_gram814_run0.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a985)) = box17503_1_gram814_run8 := by decide +kernel

private def box17503_1_gram814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram814_run8.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a9434381))).map Grid.toRows)
private def box17503_1_gram814_run16 : Option (Grid 11) := box17503_1_gram814_run16Rows.map Grid.ofRows
private theorem box17503_1_gram814_run16_eq : (box17503_1_gram814_run8.bind (run row17503Orientation.signs 8 0x21a9a2988295a985a285928591a4a9434381)) = box17503_1_gram814_run16 := by decide +kernel

private def box17503_1_gram814_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram814_run16.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_1_gram814_run24 : Option (Grid 11) := box17503_1_gram814_run24Rows.map Grid.ofRows
private theorem box17503_1_gram814_run24_eq : (box17503_1_gram814_run16.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_1_gram814_run24 := by decide +kernel

private theorem box17503_1_gram814_run : box17503_1_gram813_left.bind (run row17503Orientation.signs 25 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a98595a3a94384a1a38193814381a0818031) = box17503_1_gram814_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a98595a3a94384a1a38193814381a0818031 box17503_1_gram814_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a985 box17503_1_gram814_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a9a2988295a985a285928591a4a9434381 box17503_1_gram814_run16_eq (box17503_1_gram814_run24_eq)))

def box17503_1_gram814 : Tree 11 := .close 25 0x21a9a2988295a985a285928591a4a943438182a0a250215095a893a851a850a8a98595a3a94384a1a38193814381a0818031
private theorem box17503_1_gram814_checked : box17503_1_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram813_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram814_run (by decide +kernel)

private def box17503_1_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram813_right.bind (run row17503Orientation.signs 8 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a354a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram815_run0 : Option (Grid 11) := box17503_1_gram815_run0Rows.map Grid.ofRows
private theorem box17503_1_gram815_run0_eq : (box17503_1_gram813_right.bind (run row17503Orientation.signs 8 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a354a3a94384a1a38193814381a0818031)) = box17503_1_gram815_run0 := by decide +kernel

private def box17503_1_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram815_run0.bind (run row17503Orientation.signs 8 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a3))).map Grid.toRows)
private def box17503_1_gram815_run8 : Option (Grid 11) := box17503_1_gram815_run8Rows.map Grid.ofRows
private theorem box17503_1_gram815_run8_eq : (box17503_1_gram815_run0.bind (run row17503Orientation.signs 8 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a3)) = box17503_1_gram815_run8 := by decide +kernel

private def box17503_1_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram815_run8.bind (run row17503Orientation.signs 8 0x109891a4a194a94390524381908192319031215095a8))).map Grid.toRows)
private def box17503_1_gram815_run16 : Option (Grid 11) := box17503_1_gram815_run16Rows.map Grid.ofRows
private theorem box17503_1_gram815_run16_eq : (box17503_1_gram815_run8.bind (run row17503Orientation.signs 8 0x109891a4a194a94390524381908192319031215095a8)) = box17503_1_gram815_run16 := by decide +kernel

private def box17503_1_gram815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram815_run16.bind (run row17503Orientation.signs 3 0x109891a4a194))).map Grid.toRows)
private def box17503_1_gram815_run24 : Option (Grid 11) := box17503_1_gram815_run24Rows.map Grid.ofRows
private theorem box17503_1_gram815_run24_eq : (box17503_1_gram815_run16.bind (run row17503Orientation.signs 3 0x109891a4a194)) = box17503_1_gram815_run24 := by decide +kernel

private theorem box17503_1_gram815_run : box17503_1_gram813_right.bind (run row17503Orientation.signs 27 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a354a3a94384a1a38193814381a0818031) = box17503_1_gram815_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a354a3a94384a1a38193814381a0818031 box17503_1_gram815_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a3 box17503_1_gram815_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x109891a4a194a94390524381908192319031215095a8 box17503_1_gram815_run16_eq (box17503_1_gram815_run24_eq)))

def box17503_1_gram815 : Tree 11 := .close 27 0x109891a4a194a94390524381908192319031215095a893a891a851a850a8a98591a451a495a354a3a94384a1a38193814381a0818031
private theorem box17503_1_gram815_checked : box17503_1_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram813_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram815_run (by decide +kernel)

def box17503_1_gram813 : Tree 11 := .split 15 0x91a4a98191a4a98184a591a454a1a981503153a891a851a891a484a1a381 1 8 (132432779278012) box17503_1_gram814 box17503_1_gram815
private theorem box17503_1_gram813_checked : box17503_1_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram812_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram813_run box17503_1_gram813_left_eq box17503_1_gram813_right_eq box17503_1_gram814_checked box17503_1_gram815_checked

private def box17503_1_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram812_right.bind (run row17503Orientation.signs 5 0xa28582a0a25151a8a081))).map Grid.toRows)
private def box17503_1_gram816_run0 : Option (Grid 11) := box17503_1_gram816_run0Rows.map Grid.ofRows
private theorem box17503_1_gram816_run0_eq : (box17503_1_gram812_right.bind (run row17503Orientation.signs 5 0xa28582a0a25151a8a081)) = box17503_1_gram816_run0 := by decide +kernel

private theorem box17503_1_gram816_run : box17503_1_gram812_right.bind (run row17503Orientation.signs 5 0xa28582a0a25151a8a081) = box17503_1_gram816_run0 :=
  box17503_1_gram816_run0_eq

private def box17503_1_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram816_run0 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram816_left : Option (Grid 11) := box17503_1_gram816_leftRows.map Grid.ofRows
private theorem box17503_1_gram816_left_eq : splitChild? row17503Orientation.signs box17503_1_gram816_run0 0 0 1 8 (132432779278012) false = box17503_1_gram816_left := by decide +kernel

private def box17503_1_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram816_run0 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram816_right : Option (Grid 11) := box17503_1_gram816_rightRows.map Grid.ofRows
private theorem box17503_1_gram816_right_eq : splitChild? row17503Orientation.signs box17503_1_gram816_run0 0 0 1 8 (132432779278012) true = box17503_1_gram816_right := by decide +kernel

private def box17503_1_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram816_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram817_run0 : Option (Grid 11) := box17503_1_gram817_run0Rows.map Grid.ofRows
private theorem box17503_1_gram817_run0_eq : (box17503_1_gram816_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_1_gram817_run0 := by decide +kernel

private def box17503_1_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram817_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_1_gram817_run8 : Option (Grid 11) := box17503_1_gram817_run8Rows.map Grid.ofRows
private theorem box17503_1_gram817_run8_eq : (box17503_1_gram817_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381)) = box17503_1_gram817_run8 := by decide +kernel

private def box17503_1_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram817_run8.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_1_gram817_run16 : Option (Grid 11) := box17503_1_gram817_run16Rows.map Grid.ofRows
private theorem box17503_1_gram817_run16_eq : (box17503_1_gram817_run8.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_1_gram817_run16 := by decide +kernel

private theorem box17503_1_gram817_run : box17503_1_gram816_left.bind (run row17503Orientation.signs 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_1_gram817_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_1_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a992a8a298a2859285a943954354a1a9819381 box17503_1_gram817_run8_eq (box17503_1_gram817_run16_eq))

def box17503_1_gram817 : Tree 11 := .close 18 0x82a992a8a298a2859285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_1_gram817_checked : box17503_1_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram816_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram817_run (by decide +kernel)

private def box17503_1_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram816_right.bind (run row17503Orientation.signs 8 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a891a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_1_gram818_run0 : Option (Grid 11) := box17503_1_gram818_run0Rows.map Grid.ofRows
private theorem box17503_1_gram818_run0_eq : (box17503_1_gram816_right.bind (run row17503Orientation.signs 8 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a891a850a8918484a1a3819381a0818031)) = box17503_1_gram818_run0 := by decide +kernel

private def box17503_1_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram818_run0.bind (run row17503Orientation.signs 8 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a8))).map Grid.toRows)
private def box17503_1_gram818_run8 : Option (Grid 11) := box17503_1_gram818_run8Rows.map Grid.ofRows
private theorem box17503_1_gram818_run8_eq : (box17503_1_gram818_run0.bind (run row17503Orientation.signs 8 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a8)) = box17503_1_gram818_run8 := by decide +kernel

private def box17503_1_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram818_run8.bind (run row17503Orientation.signs 8 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943))).map Grid.toRows)
private def box17503_1_gram818_run16 : Option (Grid 11) := box17503_1_gram818_run16Rows.map Grid.ofRows
private theorem box17503_1_gram818_run16_eq : (box17503_1_gram818_run8.bind (run row17503Orientation.signs 8 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943)) = box17503_1_gram818_run16 := by decide +kernel

private def box17503_1_gram818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram818_run16.bind (run row17503Orientation.signs 5 0x905292a1a921a2808230))).map Grid.toRows)
private def box17503_1_gram818_run24 : Option (Grid 11) := box17503_1_gram818_run24Rows.map Grid.ofRows
private theorem box17503_1_gram818_run24_eq : (box17503_1_gram818_run16.bind (run row17503Orientation.signs 5 0x905292a1a921a2808230)) = box17503_1_gram818_run24 := by decide +kernel

private theorem box17503_1_gram818_run : box17503_1_gram816_right.bind (run row17503Orientation.signs 29 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a891a850a8918484a1a3819381a0818031) = box17503_1_gram818_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a891a850a8918484a1a3819381a0818031 box17503_1_gram818_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a8 box17503_1_gram818_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943 box17503_1_gram818_run16_eq (box17503_1_gram818_run24_eq)))

def box17503_1_gram818 : Tree 11 := .close 29 0x905292a1a921a2808230213032a993a890a8a985a28591a4a943954354a193814381a941903182a053a891a850a8918484a1a3819381a0818031
private theorem box17503_1_gram818_checked : box17503_1_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram816_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram818_run (by decide +kernel)

def box17503_1_gram816 : Tree 11 := .split 5 0xa28582a0a25151a8a081 1 8 (132432779278012) box17503_1_gram817 box17503_1_gram818
private theorem box17503_1_gram816_checked : box17503_1_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram812_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram816_run box17503_1_gram816_left_eq box17503_1_gram816_right_eq box17503_1_gram817_checked box17503_1_gram818_checked

def box17503_1_gram812 : Tree 11 := .split 8 0x50a184a551a454a151a851a454a1a041 8 10 (-52528307726316) box17503_1_gram813 box17503_1_gram816
private theorem box17503_1_gram812_checked : box17503_1_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram804_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram812_run box17503_1_gram812_left_eq box17503_1_gram812_right_eq box17503_1_gram813_checked box17503_1_gram816_checked

def box17503_1_gram804 : Tree 11 := .split 2 0x51a88031 1 10 (182118449849976) box17503_1_gram805 box17503_1_gram812
private theorem box17503_1_gram804_checked : box17503_1_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram800_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram804_run box17503_1_gram804_left_eq box17503_1_gram804_right_eq box17503_1_gram805_checked box17503_1_gram812_checked

def box17503_1_gram800 : Tree 11 := .split 6 0x51a454a151a454a151a451a8 1 8 (119903842321146) box17503_1_gram801 box17503_1_gram804
private theorem box17503_1_gram800_checked : box17503_1_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram780_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram800_run box17503_1_gram800_left_eq box17503_1_gram800_right_eq box17503_1_gram801_checked box17503_1_gram804_checked

def box17503_1_gram780 : Tree 11 := .split 1 0xa041 8 10 (-65487321938682) box17503_1_gram781 box17503_1_gram800
theorem box17503_1_gram780_checked : box17503_1_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram752_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram780_run box17503_1_gram780_left_eq box17503_1_gram780_right_eq box17503_1_gram781_checked box17503_1_gram800_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
