module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram641_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_8_gram642_run0 : Option (Grid 11) := box17503_8_gram642_run0Rows.map Grid.ofRows
private theorem box17503_8_gram642_run0_eq : (box17503_8_gram641_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_8_gram642_run0 := by decide +kernel

private theorem box17503_8_gram642_run : box17503_8_gram641_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_8_gram642_run0 :=
  box17503_8_gram642_run0_eq

private def box17503_8_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram642_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram642_left : Option (Grid 11) := box17503_8_gram642_leftRows.map Grid.ofRows
private theorem box17503_8_gram642_left_eq : splitChild? row17503Orientation.signs box17503_8_gram642_run0 0 0 1 8 (124662301298082) false = box17503_8_gram642_left := by decide +kernel

private def box17503_8_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram642_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram642_right : Option (Grid 11) := box17503_8_gram642_rightRows.map Grid.ofRows
private theorem box17503_8_gram642_right_eq : splitChild? row17503Orientation.signs box17503_8_gram642_run0 0 0 1 8 (124662301298082) true = box17503_8_gram642_right := by decide +kernel

private def box17503_8_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram642_left.bind (run row17503Orientation.signs 3 0x938140818031))).map Grid.toRows)
private def box17503_8_gram643_run0 : Option (Grid 11) := box17503_8_gram643_run0Rows.map Grid.ofRows
private theorem box17503_8_gram643_run0_eq : (box17503_8_gram642_left.bind (run row17503Orientation.signs 3 0x938140818031)) = box17503_8_gram643_run0 := by decide +kernel

private theorem box17503_8_gram643_run : box17503_8_gram642_left.bind (run row17503Orientation.signs 3 0x938140818031) = box17503_8_gram643_run0 :=
  box17503_8_gram643_run0_eq

private def box17503_8_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram643_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram643_left : Option (Grid 11) := box17503_8_gram643_leftRows.map Grid.ofRows
private theorem box17503_8_gram643_left_eq : splitChild? row17503Orientation.signs box17503_8_gram643_run0 0 0 1 10 (134972278045933) false = box17503_8_gram643_left := by decide +kernel

private def box17503_8_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram643_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram643_right : Option (Grid 11) := box17503_8_gram643_rightRows.map Grid.ofRows
private theorem box17503_8_gram643_right_eq : splitChild? row17503Orientation.signs box17503_8_gram643_run0 0 0 1 10 (134972278045933) true = box17503_8_gram643_right := by decide +kernel

private def box17503_8_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram643_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram644_run0 : Option (Grid 11) := box17503_8_gram644_run0Rows.map Grid.ofRows
private theorem box17503_8_gram644_run0_eq : (box17503_8_gram643_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram644_run0 := by decide +kernel

private theorem box17503_8_gram644_run : box17503_8_gram643_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram644_run0 :=
  box17503_8_gram644_run0_eq

private def box17503_8_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram644_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram644_left : Option (Grid 11) := box17503_8_gram644_leftRows.map Grid.ofRows
private theorem box17503_8_gram644_left_eq : splitChild? row17503Orientation.signs box17503_8_gram644_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram644_left := by decide +kernel

private def box17503_8_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram644_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram644_right : Option (Grid 11) := box17503_8_gram644_rightRows.map Grid.ofRows
private theorem box17503_8_gram644_right_eq : splitChild? row17503Orientation.signs box17503_8_gram644_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram644_right := by decide +kernel

private def box17503_8_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram644_left.bind (run row17503Orientation.signs 6 0x605250a882a5a285a981a081))).map Grid.toRows)
private def box17503_8_gram645_run0 : Option (Grid 11) := box17503_8_gram645_run0Rows.map Grid.ofRows
private theorem box17503_8_gram645_run0_eq : (box17503_8_gram644_left.bind (run row17503Orientation.signs 6 0x605250a882a5a285a981a081)) = box17503_8_gram645_run0 := by decide +kernel

private theorem box17503_8_gram645_run : box17503_8_gram644_left.bind (run row17503Orientation.signs 6 0x605250a882a5a285a981a081) = box17503_8_gram645_run0 :=
  box17503_8_gram645_run0_eq

private def box17503_8_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram645_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram645_left : Option (Grid 11) := box17503_8_gram645_leftRows.map Grid.ofRows
private theorem box17503_8_gram645_left_eq : splitChild? row17503Orientation.signs box17503_8_gram645_run0 0 0 1 8 (112424931593711) false = box17503_8_gram645_left := by decide +kernel

private def box17503_8_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram645_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram645_right : Option (Grid 11) := box17503_8_gram645_rightRows.map Grid.ofRows
private theorem box17503_8_gram645_right_eq : splitChild? row17503Orientation.signs box17503_8_gram645_run0 0 0 1 8 (112424931593711) true = box17503_8_gram645_right := by decide +kernel

private def box17503_8_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram645_left.bind (run row17503Orientation.signs 8 0x84204296408164804280421084a192a1408180312180))).map Grid.toRows)
private def box17503_8_gram646_run0 : Option (Grid 11) := box17503_8_gram646_run0Rows.map Grid.ofRows
private theorem box17503_8_gram646_run0_eq : (box17503_8_gram645_left.bind (run row17503Orientation.signs 8 0x84204296408164804280421084a192a1408180312180)) = box17503_8_gram646_run0 := by decide +kernel

private def box17503_8_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram646_run0.bind (run row17503Orientation.signs 3 0x842042964081))).map Grid.toRows)
private def box17503_8_gram646_run8 : Option (Grid 11) := box17503_8_gram646_run8Rows.map Grid.ofRows
private theorem box17503_8_gram646_run8_eq : (box17503_8_gram646_run0.bind (run row17503Orientation.signs 3 0x842042964081)) = box17503_8_gram646_run8 := by decide +kernel

private theorem box17503_8_gram646_run : box17503_8_gram645_left.bind (run row17503Orientation.signs 11 0x84204296408164804280421084a192a1408180312180) = box17503_8_gram646_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x84204296408164804280421084a192a1408180312180 box17503_8_gram646_run0_eq (box17503_8_gram646_run8_eq)

def box17503_8_gram646 : Tree 11 := .close 11 0x84204296408164804280421084a192a1408180312180
private theorem box17503_8_gram646_checked : box17503_8_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram645_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram646_run (by decide +kernel)

private def box17503_8_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram645_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a1a25182a042a06480218051a884a1a08140818031))).map Grid.toRows)
private def box17503_8_gram647_run0 : Option (Grid 11) := box17503_8_gram647_run0Rows.map Grid.ofRows
private theorem box17503_8_gram647_run0_eq : (box17503_8_gram645_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a1a25182a042a06480218051a884a1a08140818031)) = box17503_8_gram647_run0 := by decide +kernel

private def box17503_8_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram647_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a1a25182a0))).map Grid.toRows)
private def box17503_8_gram647_run8 : Option (Grid 11) := box17503_8_gram647_run8Rows.map Grid.ofRows
private theorem box17503_8_gram647_run8_eq : (box17503_8_gram647_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a1a25182a0)) = box17503_8_gram647_run8 := by decide +kernel

private def box17503_8_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram647_run8.bind (run row17503Orientation.signs 2 0xa2412180))).map Grid.toRows)
private def box17503_8_gram647_run16 : Option (Grid 11) := box17503_8_gram647_run16Rows.map Grid.ofRows
private theorem box17503_8_gram647_run16_eq : (box17503_8_gram647_run8.bind (run row17503Orientation.signs 2 0xa2412180)) = box17503_8_gram647_run16 := by decide +kernel

private theorem box17503_8_gram647_run : box17503_8_gram645_right.bind (run row17503Orientation.signs 18 0xa2412180824084204296a28592a142a1a25182a042a06480218051a884a1a08140818031) = box17503_8_gram647_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa2412180824084204296a28592a142a1a25182a042a06480218051a884a1a08140818031 box17503_8_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa2412180824084204296a28592a142a1a25182a0 box17503_8_gram647_run8_eq (box17503_8_gram647_run16_eq))

def box17503_8_gram647 : Tree 11 := .close 18 0xa2412180824084204296a28592a142a1a25182a042a06480218051a884a1a08140818031
private theorem box17503_8_gram647_checked : box17503_8_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram645_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram647_run (by decide +kernel)

def box17503_8_gram645 : Tree 11 := .split 6 0x605250a882a5a285a981a081 1 8 (112424931593711) box17503_8_gram646 box17503_8_gram647
private theorem box17503_8_gram645_checked : box17503_8_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram644_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram645_run box17503_8_gram645_left_eq box17503_8_gram645_right_eq box17503_8_gram646_checked box17503_8_gram647_checked

private def box17503_8_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram644_right.bind (run row17503Orientation.signs 6 0x90416052408150a884a1a081))).map Grid.toRows)
private def box17503_8_gram648_run0 : Option (Grid 11) := box17503_8_gram648_run0Rows.map Grid.ofRows
private theorem box17503_8_gram648_run0_eq : (box17503_8_gram644_right.bind (run row17503Orientation.signs 6 0x90416052408150a884a1a081)) = box17503_8_gram648_run0 := by decide +kernel

private theorem box17503_8_gram648_run : box17503_8_gram644_right.bind (run row17503Orientation.signs 6 0x90416052408150a884a1a081) = box17503_8_gram648_run0 :=
  box17503_8_gram648_run0_eq

private def box17503_8_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram648_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram648_left : Option (Grid 11) := box17503_8_gram648_leftRows.map Grid.ofRows
private theorem box17503_8_gram648_left_eq : splitChild? row17503Orientation.signs box17503_8_gram648_run0 0 0 1 8 (112424931593711) false = box17503_8_gram648_left := by decide +kernel

private def box17503_8_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram648_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram648_right : Option (Grid 11) := box17503_8_gram648_rightRows.map Grid.ofRows
private theorem box17503_8_gram648_right_eq : splitChild? row17503Orientation.signs box17503_8_gram648_run0 0 0 1 8 (112424931593711) true = box17503_8_gram648_right := by decide +kernel

private def box17503_8_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram648_left.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a14081a25184a082a0a980958064802180215051a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_8_gram649_run0 : Option (Grid 11) := box17503_8_gram649_run0Rows.map Grid.ofRows
private theorem box17503_8_gram649_run0_eq : (box17503_8_gram648_left.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a14081a25184a082a0a980958064802180215051a89184908484a1a08140818031)) = box17503_8_gram649_run0 := by decide +kernel

private def box17503_8_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram649_run0.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a14081a25184a082a0a980958064802180))).map Grid.toRows)
private def box17503_8_gram649_run8 : Option (Grid 11) := box17503_8_gram649_run8Rows.map Grid.ofRows
private theorem box17503_8_gram649_run8_eq : (box17503_8_gram649_run0.bind (run row17503Orientation.signs 8 0x20966094908460848692905292a14081a25184a082a0a980958064802180)) = box17503_8_gram649_run8 := by decide +kernel

private def box17503_8_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram649_run8.bind (run row17503Orientation.signs 7 0x20966094908460848692905292a1))).map Grid.toRows)
private def box17503_8_gram649_run16 : Option (Grid 11) := box17503_8_gram649_run16Rows.map Grid.ofRows
private theorem box17503_8_gram649_run16_eq : (box17503_8_gram649_run8.bind (run row17503Orientation.signs 7 0x20966094908460848692905292a1)) = box17503_8_gram649_run16 := by decide +kernel

private theorem box17503_8_gram649_run : box17503_8_gram648_left.bind (run row17503Orientation.signs 23 0x20966094908460848692905292a14081a25184a082a0a980958064802180215051a89184908484a1a08140818031) = box17503_8_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x20966094908460848692905292a14081a25184a082a0a980958064802180215051a89184908484a1a08140818031 box17503_8_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x20966094908460848692905292a14081a25184a082a0a980958064802180 box17503_8_gram649_run8_eq (box17503_8_gram649_run16_eq))

def box17503_8_gram649 : Tree 11 := .close 23 0x20966094908460848692905292a14081a25184a082a0a980958064802180215051a89184908484a1a08140818031
private theorem box17503_8_gram649_checked : box17503_8_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram648_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram649_run (by decide +kernel)

private def box17503_8_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram648_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a182a0a9802180215053a851a850a8908490a1a9814381a08140818031))).map Grid.toRows)
private def box17503_8_gram650_run0 : Option (Grid 11) := box17503_8_gram650_run0Rows.map Grid.ofRows
private theorem box17503_8_gram650_run0_eq : (box17503_8_gram648_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a182a0a9802180215053a851a850a8908490a1a9814381a08140818031)) = box17503_8_gram650_run0 := by decide +kernel

private def box17503_8_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram650_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a182a0a9802180215053a851a8))).map Grid.toRows)
private def box17503_8_gram650_run8 : Option (Grid 11) := box17503_8_gram650_run8Rows.map Grid.ofRows
private theorem box17503_8_gram650_run8_eq : (box17503_8_gram650_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a182a0a9802180215053a851a8)) = box17503_8_gram650_run8 := by decide +kernel

private def box17503_8_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram650_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a285))).map Grid.toRows)
private def box17503_8_gram650_run16 : Option (Grid 11) := box17503_8_gram650_run16Rows.map Grid.ofRows
private theorem box17503_8_gram650_run16_eq : (box17503_8_gram650_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a285)) = box17503_8_gram650_run16 := by decide +kernel

private theorem box17503_8_gram650_run : box17503_8_gram648_right.bind (run row17503Orientation.signs 21 0x809490a2905292a1a285954354a182a0a9802180215053a851a850a8908490a1a9814381a08140818031) = box17503_8_gram650_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a285954354a182a0a9802180215053a851a850a8908490a1a9814381a08140818031 box17503_8_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a285954354a182a0a9802180215053a851a8 box17503_8_gram650_run8_eq (box17503_8_gram650_run16_eq))

def box17503_8_gram650 : Tree 11 := .close 21 0x809490a2905292a1a285954354a182a0a9802180215053a851a850a8908490a1a9814381a08140818031
private theorem box17503_8_gram650_checked : box17503_8_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram648_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram650_run (by decide +kernel)

def box17503_8_gram648 : Tree 11 := .split 6 0x90416052408150a884a1a081 1 8 (112424931593711) box17503_8_gram649 box17503_8_gram650
private theorem box17503_8_gram648_checked : box17503_8_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram644_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram648_run box17503_8_gram648_left_eq box17503_8_gram648_right_eq box17503_8_gram649_checked box17503_8_gram650_checked

def box17503_8_gram644 : Tree 11 := .split 3 0xa041408184a1 8 10 (-134972278045934) box17503_8_gram645 box17503_8_gram648
private theorem box17503_8_gram644_checked : box17503_8_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram643_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram644_run box17503_8_gram644_left_eq box17503_8_gram644_right_eq box17503_8_gram645_checked box17503_8_gram648_checked

private def box17503_8_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram643_right.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_8_gram651_run0 : Option (Grid 11) := box17503_8_gram651_run0Rows.map Grid.ofRows
private theorem box17503_8_gram651_run0_eq : (box17503_8_gram643_right.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a891a451a484a1a381)) = box17503_8_gram651_run0 := by decide +kernel

private def box17503_8_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram651_run0.bind (run row17503Orientation.signs 3 0x504354a14381))).map Grid.toRows)
private def box17503_8_gram651_run8 : Option (Grid 11) := box17503_8_gram651_run8Rows.map Grid.ofRows
private theorem box17503_8_gram651_run8_eq : (box17503_8_gram651_run0.bind (run row17503Orientation.signs 3 0x504354a14381)) = box17503_8_gram651_run8 := by decide +kernel

private theorem box17503_8_gram651_run : box17503_8_gram643_right.bind (run row17503Orientation.signs 11 0x504354a14381903153a891a851a891a451a484a1a381) = box17503_8_gram651_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a14381903153a891a851a891a451a484a1a381 box17503_8_gram651_run0_eq (box17503_8_gram651_run8_eq)

private def box17503_8_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram651_run8 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram651_left : Option (Grid 11) := box17503_8_gram651_leftRows.map Grid.ofRows
private theorem box17503_8_gram651_left_eq : splitChild? row17503Orientation.signs box17503_8_gram651_run8 0 0 8 10 (-134972278045934) false = box17503_8_gram651_left := by decide +kernel

private def box17503_8_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram651_run8 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram651_right : Option (Grid 11) := box17503_8_gram651_rightRows.map Grid.ofRows
private theorem box17503_8_gram651_right_eq : splitChild? row17503Orientation.signs box17503_8_gram651_run8 0 0 8 10 (-134972278045934) true = box17503_8_gram651_right := by decide +kernel

private def box17503_8_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram651_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_8_gram652_run0 : Option (Grid 11) := box17503_8_gram652_run0Rows.map Grid.ofRows
private theorem box17503_8_gram652_run0_eq : (box17503_8_gram651_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_8_gram652_run0 := by decide +kernel

private theorem box17503_8_gram652_run : box17503_8_gram651_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_8_gram652_run0 :=
  box17503_8_gram652_run0_eq

private def box17503_8_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram652_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram652_left : Option (Grid 11) := box17503_8_gram652_leftRows.map Grid.ofRows
private theorem box17503_8_gram652_left_eq : splitChild? row17503Orientation.signs box17503_8_gram652_run0 0 0 1 8 (112424931593711) false = box17503_8_gram652_left := by decide +kernel

private def box17503_8_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram652_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram652_right : Option (Grid 11) := box17503_8_gram652_rightRows.map Grid.ofRows
private theorem box17503_8_gram652_right_eq : splitChild? row17503Orientation.signs box17503_8_gram652_run0 0 0 1 8 (112424931593711) true = box17503_8_gram652_right := by decide +kernel

private def box17503_8_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram652_left.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a09895a384a1a981a381a081908180312180))).map Grid.toRows)
private def box17503_8_gram653_run0 : Option (Grid 11) := box17503_8_gram653_run0Rows.map Grid.ofRows
private theorem box17503_8_gram653_run0_eq : (box17503_8_gram652_left.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a09895a384a1a981a381a081908180312180)) = box17503_8_gram653_run0 := by decide +kernel

private def box17503_8_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram653_run0.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a098))).map Grid.toRows)
private def box17503_8_gram653_run8 : Option (Grid 11) := box17503_8_gram653_run8Rows.map Grid.ofRows
private theorem box17503_8_gram653_run8_eq : (box17503_8_gram653_run0.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a098)) = box17503_8_gram653_run8 := by decide +kernel

private def box17503_8_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram653_run8.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a251))).map Grid.toRows)
private def box17503_8_gram653_run16 : Option (Grid 11) := box17503_8_gram653_run16Rows.map Grid.ofRows
private theorem box17503_8_gram653_run16_eq : (box17503_8_gram653_run8.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a251)) = box17503_8_gram653_run16 := by decide +kernel

private def box17503_8_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram653_run16.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9))).map Grid.toRows)
private def box17503_8_gram653_run24 : Option (Grid 11) := box17503_8_gram653_run24Rows.map Grid.ofRows
private theorem box17503_8_gram653_run24_eq : (box17503_8_gram653_run16.bind (run row17503Orientation.signs 8 0x8092905292a1a941823191802180a920321021a9)) = box17503_8_gram653_run24 := by decide +kernel

private def box17503_8_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram653_run24.bind (run row17503Orientation.signs 2 0x80929052))).map Grid.toRows)
private def box17503_8_gram653_run32 : Option (Grid 11) := box17503_8_gram653_run32Rows.map Grid.ofRows
private theorem box17503_8_gram653_run32_eq : (box17503_8_gram653_run24.bind (run row17503Orientation.signs 2 0x80929052)) = box17503_8_gram653_run32 := by decide +kernel

private theorem box17503_8_gram653_run : box17503_8_gram652_left.bind (run row17503Orientation.signs 34 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a09895a384a1a981a381a081908180312180) = box17503_8_gram653_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a09895a384a1a981a381a081908180312180 box17503_8_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a098 box17503_8_gram653_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a251 box17503_8_gram653_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8092905292a1a941823191802180a920321021a9 box17503_8_gram653_run24_eq (box17503_8_gram653_run32_eq))))

def box17503_8_gram653 : Tree 11 := .close 34 0x8092905292a1a941823191802180a920321021a9a2859543905254a192a14381a081a2518231a9802180321053a851a850a8a09895a384a1a981a381a081908180312180
private theorem box17503_8_gram653_checked : box17503_8_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram652_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram653_run (by decide +kernel)

private def box17503_8_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram652_right.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_8_gram654_run0 : Option (Grid 11) := box17503_8_gram654_run0Rows.map Grid.ofRows
private theorem box17503_8_gram654_run0_eq : (box17503_8_gram652_right.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1a981a38193814381a081908140818031)) = box17503_8_gram654_run0 := by decide +kernel

private def box17503_8_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram654_run0.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1))).map Grid.toRows)
private def box17503_8_gram654_run8 : Option (Grid 11) := box17503_8_gram654_run8Rows.map Grid.ofRows
private theorem box17503_8_gram654_run8_eq : (box17503_8_gram654_run0.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1)) = box17503_8_gram654_run8 := by decide +kernel

private def box17503_8_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram654_run8.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a8))).map Grid.toRows)
private def box17503_8_gram654_run16 : Option (Grid 11) := box17503_8_gram654_run16Rows.map Grid.ofRows
private theorem box17503_8_gram654_run16_eq : (box17503_8_gram654_run8.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a8)) = box17503_8_gram654_run16 := by decide +kernel

private def box17503_8_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram654_run16.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781))).map Grid.toRows)
private def box17503_8_gram654_run24 : Option (Grid 11) := box17503_8_gram654_run24Rows.map Grid.ofRows
private theorem box17503_8_gram654_run24_eq : (box17503_8_gram654_run16.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781)) = box17503_8_gram654_run24 := by decide +kernel

private def box17503_8_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram654_run24.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198))).map Grid.toRows)
private def box17503_8_gram654_run32 : Option (Grid 11) := box17503_8_gram654_run32Rows.map Grid.ofRows
private theorem box17503_8_gram654_run32_eq : (box17503_8_gram654_run24.bind (run row17503Orientation.signs 8 0x217672a5a2856194718375a1a27182318721752164809180612032105198)) = box17503_8_gram654_run32 := by decide +kernel

private def box17503_8_gram654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram654_run32.bind (run row17503Orientation.signs 7 0x217672a5a2856194718375a1a271))).map Grid.toRows)
private def box17503_8_gram654_run40 : Option (Grid 11) := box17503_8_gram654_run40Rows.map Grid.ofRows
private theorem box17503_8_gram654_run40_eq : (box17503_8_gram654_run32.bind (run row17503Orientation.signs 7 0x217672a5a2856194718375a1a271)) = box17503_8_gram654_run40 := by decide +kernel

private theorem box17503_8_gram654_run : box17503_8_gram652_right.bind (run row17503Orientation.signs 47 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1a981a38193814381a081908140818031) = box17503_8_gram654_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1a981a38193814381a081908140818031 box17503_8_gram654_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1 box17503_8_gram654_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a8 box17503_8_gram654_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781 box17503_8_gram654_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x217672a5a2856194718375a1a27182318721752164809180612032105198 box17503_8_gram654_run32_eq (box17503_8_gram654_run40_eq)))))

def box17503_8_gram654 : Tree 11 := .close 47 0x217672a5a2856194718375a1a27182318721752164809180612032105198729695439052605297a154a192a19781a251a9418490218075a853a891a851a890a850a85198a09895a3718387a184a1a981a38193814381a081908140818031
private theorem box17503_8_gram654_checked : box17503_8_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram652_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram654_run (by decide +kernel)

def box17503_8_gram652 : Tree 11 := .split 1 0x82a5 1 8 (112424931593711) box17503_8_gram653 box17503_8_gram654
private theorem box17503_8_gram652_checked : box17503_8_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram651_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram652_run box17503_8_gram652_left_eq box17503_8_gram652_right_eq box17503_8_gram653_checked box17503_8_gram654_checked

private def box17503_8_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram651_right.bind (run row17503Orientation.signs 7 0x605250a8a081a041408153a884a1))).map Grid.toRows)
private def box17503_8_gram655_run0 : Option (Grid 11) := box17503_8_gram655_run0Rows.map Grid.ofRows
private theorem box17503_8_gram655_run0_eq : (box17503_8_gram651_right.bind (run row17503Orientation.signs 7 0x605250a8a081a041408153a884a1)) = box17503_8_gram655_run0 := by decide +kernel

private theorem box17503_8_gram655_run : box17503_8_gram651_right.bind (run row17503Orientation.signs 7 0x605250a8a081a041408153a884a1) = box17503_8_gram655_run0 :=
  box17503_8_gram655_run0_eq

private def box17503_8_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram655_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram655_left : Option (Grid 11) := box17503_8_gram655_leftRows.map Grid.ofRows
private theorem box17503_8_gram655_left_eq : splitChild? row17503Orientation.signs box17503_8_gram655_run0 0 0 1 8 (112424931593711) false = box17503_8_gram655_left := by decide +kernel

private def box17503_8_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram655_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram655_right : Option (Grid 11) := box17503_8_gram655_rightRows.map Grid.ofRows
private theorem box17503_8_gram655_right_eq : splitChild? row17503Orientation.signs box17503_8_gram655_run0 0 0 1 8 (112424931593711) true = box17503_8_gram655_right := by decide +kernel

private def box17503_8_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram655_left.bind (run row17503Orientation.signs 8 0x8420429692a14281408142a0a98064802180215051a884a1a081908140818031))).map Grid.toRows)
private def box17503_8_gram656_run0 : Option (Grid 11) := box17503_8_gram656_run0Rows.map Grid.ofRows
private theorem box17503_8_gram656_run0_eq : (box17503_8_gram655_left.bind (run row17503Orientation.signs 8 0x8420429692a14281408142a0a98064802180215051a884a1a081908140818031)) = box17503_8_gram656_run0 := by decide +kernel

private def box17503_8_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram656_run0.bind (run row17503Orientation.signs 8 0x8420429692a14281408142a0a9806480))).map Grid.toRows)
private def box17503_8_gram656_run8 : Option (Grid 11) := box17503_8_gram656_run8Rows.map Grid.ofRows
private theorem box17503_8_gram656_run8_eq : (box17503_8_gram656_run0.bind (run row17503Orientation.signs 8 0x8420429692a14281408142a0a9806480)) = box17503_8_gram656_run8 := by decide +kernel

private theorem box17503_8_gram656_run : box17503_8_gram655_left.bind (run row17503Orientation.signs 16 0x8420429692a14281408142a0a98064802180215051a884a1a081908140818031) = box17503_8_gram656_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8420429692a14281408142a0a98064802180215051a884a1a081908140818031 box17503_8_gram656_run0_eq (box17503_8_gram656_run8_eq)

def box17503_8_gram656 : Tree 11 := .close 16 0x8420429692a14281408142a0a98064802180215051a884a1a081908140818031
private theorem box17503_8_gram656_checked : box17503_8_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram656_run (by decide +kernel)

private def box17503_8_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram655_right.bind (run row17503Orientation.signs 8 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a851a850a8954393814381a08190818031))).map Grid.toRows)
private def box17503_8_gram657_run0 : Option (Grid 11) := box17503_8_gram657_run0Rows.map Grid.ofRows
private theorem box17503_8_gram657_run0_eq : (box17503_8_gram655_right.bind (run row17503Orientation.signs 8 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a851a850a8954393814381a08190818031)) = box17503_8_gram657_run0 := by decide +kernel

private def box17503_8_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram657_run0.bind (run row17503Orientation.signs 8 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a8))).map Grid.toRows)
private def box17503_8_gram657_run8 : Option (Grid 11) := box17503_8_gram657_run8Rows.map Grid.ofRows
private theorem box17503_8_gram657_run8_eq : (box17503_8_gram657_run0.bind (run row17503Orientation.signs 8 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a8)) = box17503_8_gram657_run8 := by decide +kernel

private def box17503_8_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram657_run8.bind (run row17503Orientation.signs 6 0xa19491a22180a920a2859052))).map Grid.toRows)
private def box17503_8_gram657_run16 : Option (Grid 11) := box17503_8_gram657_run16Rows.map Grid.ofRows
private theorem box17503_8_gram657_run16_eq : (box17503_8_gram657_run8.bind (run row17503Orientation.signs 6 0xa19491a22180a920a2859052)) = box17503_8_gram657_run16 := by decide +kernel

private theorem box17503_8_gram657_run : box17503_8_gram655_right.bind (run row17503Orientation.signs 22 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a851a850a8954393814381a08190818031) = box17503_8_gram657_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a851a850a8954393814381a08190818031 box17503_8_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a8 box17503_8_gram657_run8_eq (box17503_8_gram657_run16_eq))

def box17503_8_gram657 : Tree 11 := .close 22 0xa19491a22180a920a285905292a19081a25182a0a9802180215091a851a850a8954393814381a08190818031
private theorem box17503_8_gram657_checked : box17503_8_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram657_run (by decide +kernel)

def box17503_8_gram655 : Tree 11 := .split 7 0x605250a8a081a041408153a884a1 1 8 (112424931593711) box17503_8_gram656 box17503_8_gram657
private theorem box17503_8_gram655_checked : box17503_8_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram651_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram655_run box17503_8_gram655_left_eq box17503_8_gram655_right_eq box17503_8_gram656_checked box17503_8_gram657_checked

def box17503_8_gram651 : Tree 11 := .split 11 0x504354a14381903153a891a851a891a451a484a1a381 8 10 (-134972278045934) box17503_8_gram652 box17503_8_gram655
private theorem box17503_8_gram651_checked : box17503_8_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram643_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram651_run box17503_8_gram651_left_eq box17503_8_gram651_right_eq box17503_8_gram652_checked box17503_8_gram655_checked

def box17503_8_gram643 : Tree 11 := .split 3 0x938140818031 1 10 (134972278045933) box17503_8_gram644 box17503_8_gram651
private theorem box17503_8_gram643_checked : box17503_8_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram642_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram643_run box17503_8_gram643_left_eq box17503_8_gram643_right_eq box17503_8_gram644_checked box17503_8_gram651_checked

private def box17503_8_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram642_right.bind (run row17503Orientation.signs 5 0x903191a89381a0818031))).map Grid.toRows)
private def box17503_8_gram658_run0 : Option (Grid 11) := box17503_8_gram658_run0Rows.map Grid.ofRows
private theorem box17503_8_gram658_run0_eq : (box17503_8_gram642_right.bind (run row17503Orientation.signs 5 0x903191a89381a0818031)) = box17503_8_gram658_run0 := by decide +kernel

private theorem box17503_8_gram658_run : box17503_8_gram642_right.bind (run row17503Orientation.signs 5 0x903191a89381a0818031) = box17503_8_gram658_run0 :=
  box17503_8_gram658_run0_eq

private def box17503_8_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram658_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram658_left : Option (Grid 11) := box17503_8_gram658_leftRows.map Grid.ofRows
private theorem box17503_8_gram658_left_eq : splitChild? row17503Orientation.signs box17503_8_gram658_run0 0 0 1 10 (134972278045933) false = box17503_8_gram658_left := by decide +kernel

private def box17503_8_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram658_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram658_right : Option (Grid 11) := box17503_8_gram658_rightRows.map Grid.ofRows
private theorem box17503_8_gram658_right_eq : splitChild? row17503Orientation.signs box17503_8_gram658_run0 0 0 1 10 (134972278045933) true = box17503_8_gram658_right := by decide +kernel

private def box17503_8_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram658_left.bind (run row17503Orientation.signs 4 0x4381a37184a140a1))).map Grid.toRows)
private def box17503_8_gram659_run0 : Option (Grid 11) := box17503_8_gram659_run0Rows.map Grid.ofRows
private theorem box17503_8_gram659_run0_eq : (box17503_8_gram658_left.bind (run row17503Orientation.signs 4 0x4381a37184a140a1)) = box17503_8_gram659_run0 := by decide +kernel

private theorem box17503_8_gram659_run : box17503_8_gram658_left.bind (run row17503Orientation.signs 4 0x4381a37184a140a1) = box17503_8_gram659_run0 :=
  box17503_8_gram659_run0_eq

private def box17503_8_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram659_run0 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram659_left : Option (Grid 11) := box17503_8_gram659_leftRows.map Grid.ofRows
private theorem box17503_8_gram659_left_eq : splitChild? row17503Orientation.signs box17503_8_gram659_run0 0 0 8 10 (-134972278045934) false = box17503_8_gram659_left := by decide +kernel

private def box17503_8_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram659_run0 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram659_right : Option (Grid 11) := box17503_8_gram659_rightRows.map Grid.ofRows
private theorem box17503_8_gram659_right_eq : splitChild? row17503Orientation.signs box17503_8_gram659_run0 0 0 8 10 (-134972278045934) true = box17503_8_gram659_right := by decide +kernel

private def box17503_8_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram659_left.bind (run row17503Orientation.signs 8 0x51986194954354a153a8519864a795a374a193814381a371a94175a853a891a851a87483718387a184a1))).map Grid.toRows)
private def box17503_8_gram660_run0 : Option (Grid 11) := box17503_8_gram660_run0Rows.map Grid.ofRows
private theorem box17503_8_gram660_run0_eq : (box17503_8_gram659_left.bind (run row17503Orientation.signs 8 0x51986194954354a153a8519864a795a374a193814381a371a94175a853a891a851a87483718387a184a1)) = box17503_8_gram660_run0 := by decide +kernel

private def box17503_8_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram660_run0.bind (run row17503Orientation.signs 8 0x51986194954354a153a8519864a795a374a193814381a371a941))).map Grid.toRows)
private def box17503_8_gram660_run8 : Option (Grid 11) := box17503_8_gram660_run8Rows.map Grid.ofRows
private theorem box17503_8_gram660_run8_eq : (box17503_8_gram660_run0.bind (run row17503Orientation.signs 8 0x51986194954354a153a8519864a795a374a193814381a371a941)) = box17503_8_gram660_run8 := by decide +kernel

private def box17503_8_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram660_run8.bind (run row17503Orientation.signs 5 0x51986194954354a153a8))).map Grid.toRows)
private def box17503_8_gram660_run16 : Option (Grid 11) := box17503_8_gram660_run16Rows.map Grid.ofRows
private theorem box17503_8_gram660_run16_eq : (box17503_8_gram660_run8.bind (run row17503Orientation.signs 5 0x51986194954354a153a8)) = box17503_8_gram660_run16 := by decide +kernel

private theorem box17503_8_gram660_run : box17503_8_gram659_left.bind (run row17503Orientation.signs 21 0x51986194954354a153a8519864a795a374a193814381a371a94175a853a891a851a87483718387a184a1) = box17503_8_gram660_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x51986194954354a153a8519864a795a374a193814381a371a94175a853a891a851a87483718387a184a1 box17503_8_gram660_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x51986194954354a153a8519864a795a374a193814381a371a941 box17503_8_gram660_run8_eq (box17503_8_gram660_run16_eq))

private def box17503_8_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram660_run16 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram660_left : Option (Grid 11) := box17503_8_gram660_leftRows.map Grid.ofRows
private theorem box17503_8_gram660_left_eq : splitChild? row17503Orientation.signs box17503_8_gram660_run16 0 0 1 8 (136899671002453) false = box17503_8_gram660_left := by decide +kernel

private def box17503_8_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram660_run16 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram660_right : Option (Grid 11) := box17503_8_gram660_rightRows.map Grid.ofRows
private theorem box17503_8_gram660_right_eq : splitChild? row17503Orientation.signs box17503_8_gram660_run16 0 0 1 8 (136899671002453) true = box17503_8_gram660_right := by decide +kernel

private def box17503_8_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram660_left.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198a0989543504393814381a08190818031))).map Grid.toRows)
private def box17503_8_gram661_run0 : Option (Grid 11) := box17503_8_gram661_run0Rows.map Grid.ofRows
private theorem box17503_8_gram661_run0_eq : (box17503_8_gram660_left.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198a0989543504393814381a08190818031)) = box17503_8_gram661_run0 := by decide +kernel

private def box17503_8_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram661_run0.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198))).map Grid.toRows)
private def box17503_8_gram661_run8 : Option (Grid 11) := box17503_8_gram661_run8Rows.map Grid.ofRows
private theorem box17503_8_gram661_run8_eq : (box17503_8_gram661_run0.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198)) = box17503_8_gram661_run8 := by decide +kernel

private def box17503_8_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram661_run8.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a1))).map Grid.toRows)
private def box17503_8_gram661_run16 : Option (Grid 11) := box17503_8_gram661_run16Rows.map Grid.ofRows
private theorem box17503_8_gram661_run16_eq : (box17503_8_gram661_run8.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a1)) = box17503_8_gram661_run16 := by decide +kernel

private def box17503_8_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram661_run16.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a1))).map Grid.toRows)
private def box17503_8_gram661_run24 : Option (Grid 11) := box17503_8_gram661_run24Rows.map Grid.ofRows
private theorem box17503_8_gram661_run24_eq : (box17503_8_gram661_run16.bind (run row17503Orientation.signs 8 0x51205098217690766194954360526571725164806120605275a1)) = box17503_8_gram661_run24 := by decide +kernel

private def box17503_8_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram661_run24.bind (run row17503Orientation.signs 5 0x51205098217690766194))).map Grid.toRows)
private def box17503_8_gram661_run32 : Option (Grid 11) := box17503_8_gram661_run32Rows.map Grid.ofRows
private theorem box17503_8_gram661_run32_eq : (box17503_8_gram661_run24.bind (run row17503Orientation.signs 5 0x51205098217690766194)) = box17503_8_gram661_run32 := by decide +kernel

private theorem box17503_8_gram661_run : box17503_8_gram660_left.bind (run row17503Orientation.signs 37 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198a0989543504393814381a08190818031) = box17503_8_gram661_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198a0989543504393814381a08190818031 box17503_8_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198 box17503_8_gram661_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a1 box17503_8_gram661_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x51205098217690766194954360526571725164806120605275a1 box17503_8_gram661_run24_eq (box17503_8_gram661_run32_eq))))

def box17503_8_gram661 : Tree 11 := .close 37 0x51205098217690766194954360526571725164806120605275a154a186716571612051989543605297a175a154a197814081703151a850a85198a0989543504393814381a08190818031
private theorem box17503_8_gram661_checked : box17503_8_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram660_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram661_run (by decide +kernel)

private def box17503_8_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram660_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a37183504387a175a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_8_gram662_run0 : Option (Grid 11) := box17503_8_gram662_run0Rows.map Grid.ofRows
private theorem box17503_8_gram662_run0_eq : (box17503_8_gram660_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a37183504387a175a1a981a3819381a08190818031)) = box17503_8_gram662_run0 := by decide +kernel

private def box17503_8_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram662_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a371835043))).map Grid.toRows)
private def box17503_8_gram662_run8 : Option (Grid 11) := box17503_8_gram662_run8Rows.map Grid.ofRows
private theorem box17503_8_gram662_run8_eq : (box17503_8_gram662_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a371835043)) = box17503_8_gram662_run8 := by decide +kernel

private def box17503_8_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram662_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150))).map Grid.toRows)
private def box17503_8_gram662_run16 : Option (Grid 11) := box17503_8_gram662_run16Rows.map Grid.ofRows
private theorem box17503_8_gram662_run16_eq : (box17503_8_gram662_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150)) = box17503_8_gram662_run16 := by decide +kernel

private def box17503_8_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram662_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_8_gram662_run24 : Option (Grid 11) := box17503_8_gram662_run24Rows.map Grid.ofRows
private theorem box17503_8_gram662_run24_eq : (box17503_8_gram662_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_8_gram662_run24 := by decide +kernel

private theorem box17503_8_gram662_run : box17503_8_gram660_right.bind (run row17503Orientation.signs 26 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a37183504387a175a1a981a3819381a08190818031) = box17503_8_gram662_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a37183504387a175a1a981a3819381a08190818031 box17503_8_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a371835043 box17503_8_gram662_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a19381a2517251a9412150 box17503_8_gram662_run16_eq (box17503_8_gram662_run24_eq)))

def box17503_8_gram662 : Tree 11 := .close 26 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a09895a37183504387a175a1a981a3819381a08190818031
private theorem box17503_8_gram662_checked : box17503_8_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram660_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram662_run (by decide +kernel)

def box17503_8_gram660 : Tree 11 := .split 21 0x51986194954354a153a8519864a795a374a193814381a371a94175a853a891a851a87483718387a184a1 1 8 (136899671002453) box17503_8_gram661 box17503_8_gram662
private theorem box17503_8_gram660_checked : box17503_8_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram659_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram660_run box17503_8_gram660_left_eq box17503_8_gram660_right_eq box17503_8_gram661_checked box17503_8_gram662_checked

private def box17503_8_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram659_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8))).map Grid.toRows)
private def box17503_8_gram663_run0 : Option (Grid 11) := box17503_8_gram663_run0Rows.map Grid.ofRows
private theorem box17503_8_gram663_run0_eq : (box17503_8_gram659_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8)) = box17503_8_gram663_run0 := by decide +kernel

private theorem box17503_8_gram663_run : box17503_8_gram659_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8) = box17503_8_gram663_run0 :=
  box17503_8_gram663_run0_eq

private def box17503_8_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram663_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram663_left : Option (Grid 11) := box17503_8_gram663_leftRows.map Grid.ofRows
private theorem box17503_8_gram663_left_eq : splitChild? row17503Orientation.signs box17503_8_gram663_run0 0 0 1 8 (136899671002453) false = box17503_8_gram663_left := by decide +kernel

private def box17503_8_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram663_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram663_right : Option (Grid 11) := box17503_8_gram663_rightRows.map Grid.ofRows
private theorem box17503_8_gram663_right_eq : splitChild? row17503Orientation.signs box17503_8_gram663_run0 0 0 1 8 (136899671002453) true = box17503_8_gram663_right := by decide +kernel

private def box17503_8_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram663_left.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a03151a850a8954384a1a381938190818031))).map Grid.toRows)
private def box17503_8_gram664_run0 : Option (Grid 11) := box17503_8_gram664_run0Rows.map Grid.ofRows
private theorem box17503_8_gram664_run0_eq : (box17503_8_gram663_left.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a03151a850a8954384a1a381938190818031)) = box17503_8_gram664_run0 := by decide +kernel

private def box17503_8_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram664_run0.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a031))).map Grid.toRows)
private def box17503_8_gram664_run8 : Option (Grid 11) := box17503_8_gram664_run8Rows.map Grid.ofRows
private theorem box17503_8_gram664_run8_eq : (box17503_8_gram664_run0.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a031)) = box17503_8_gram664_run8 := by decide +kernel

private def box17503_8_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram664_run8.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180))).map Grid.toRows)
private def box17503_8_gram664_run16 : Option (Grid 11) := box17503_8_gram664_run16Rows.map Grid.ofRows
private theorem box17503_8_gram664_run16_eq : (box17503_8_gram664_run8.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180)) = box17503_8_gram664_run16 := by decide +kernel

private def box17503_8_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram664_run16.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a940321040987296))).map Grid.toRows)
private def box17503_8_gram664_run24 : Option (Grid 11) := box17503_8_gram664_run24Rows.map Grid.ofRows
private theorem box17503_8_gram664_run24_eq : (box17503_8_gram664_run16.bind (run row17503Orientation.signs 8 0xa97397a2a39297629381a94192a0a290a9809180a940321040987296)) = box17503_8_gram664_run24 := by decide +kernel

private def box17503_8_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram664_run24.bind (run row17503Orientation.signs 6 0xa97397a2a39297629381a941))).map Grid.toRows)
private def box17503_8_gram664_run32 : Option (Grid 11) := box17503_8_gram664_run32Rows.map Grid.ofRows
private theorem box17503_8_gram664_run32_eq : (box17503_8_gram664_run24.bind (run row17503Orientation.signs 6 0xa97397a2a39297629381a941)) = box17503_8_gram664_run32 := by decide +kernel

private theorem box17503_8_gram664_run : box17503_8_gram663_left.bind (run row17503Orientation.signs 38 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a03151a850a8954384a1a381938190818031) = box17503_8_gram664_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a03151a850a8954384a1a381938190818031 box17503_8_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a031 box17503_8_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180 box17503_8_gram664_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa97397a2a39297629381a94192a0a290a9809180a940321040987296 box17503_8_gram664_run24_eq (box17503_8_gram664_run32_eq))))

def box17503_8_gram664 : Tree 11 := .close 38 0xa97397a2a39297629381a94192a0a290a9809180a94032104098729690a2a0929762905292a172a1a9802180213032a8a28582a0a0814081a251a03151a850a8954384a1a381938190818031
private theorem box17503_8_gram664_checked : box17503_8_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram663_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram664_run (by decide +kernel)

private def box17503_8_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram663_right.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a87483718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_8_gram665_run0 : Option (Grid 11) := box17503_8_gram665_run0Rows.map Grid.ofRows
private theorem box17503_8_gram665_run0_eq : (box17503_8_gram663_right.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a87483718387a184a1a381a08190818031)) = box17503_8_gram665_run0 := by decide +kernel

private def box17503_8_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run0.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a8))).map Grid.toRows)
private def box17503_8_gram665_run8 : Option (Grid 11) := box17503_8_gram665_run8Rows.map Grid.ofRows
private theorem box17503_8_gram665_run8_eq : (box17503_8_gram665_run0.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a8)) = box17503_8_gram665_run8 := by decide +kernel

private def box17503_8_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run8.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a1978193814381))).map Grid.toRows)
private def box17503_8_gram665_run16 : Option (Grid 11) := box17503_8_gram665_run16Rows.map Grid.ofRows
private theorem box17503_8_gram665_run16_eq : (box17503_8_gram665_run8.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a1978193814381)) = box17503_8_gram665_run16 := by decide +kernel

private def box17503_8_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run16.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a7))).map Grid.toRows)
private def box17503_8_gram665_run24 : Option (Grid 11) := box17503_8_gram665_run24Rows.map Grid.ofRows
private theorem box17503_8_gram665_run24_eq : (box17503_8_gram665_run16.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a7)) = box17503_8_gram665_run24 := by decide +kernel

private def box17503_8_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run24.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198))).map Grid.toRows)
private def box17503_8_gram665_run32 : Option (Grid 11) := box17503_8_gram665_run32Rows.map Grid.ofRows
private theorem box17503_8_gram665_run32_eq : (box17503_8_gram665_run24.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198)) = box17503_8_gram665_run32 := by decide +kernel

private def box17503_8_gram665_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run32.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120))).map Grid.toRows)
private def box17503_8_gram665_run40 : Option (Grid 11) := box17503_8_gram665_run40Rows.map Grid.ofRows
private theorem box17503_8_gram665_run40_eq : (box17503_8_gram665_run32.bind (run row17503Orientation.signs 8 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120)) = box17503_8_gram665_run40 := by decide +kernel

private def box17503_8_gram665_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run40.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571425184906480918042969276))).map Grid.toRows)
private def box17503_8_gram665_run48 : Option (Grid 11) := box17503_8_gram665_run48Rows.map Grid.ofRows
private theorem box17503_8_gram665_run48_eq : (box17503_8_gram665_run40.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571425184906480918042969276)) = box17503_8_gram665_run48 := by decide +kernel

private def box17503_8_gram665_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram665_run48.bind (run row17503Orientation.signs 5 0x32102176619432546152))).map Grid.toRows)
private def box17503_8_gram665_run56 : Option (Grid 11) := box17503_8_gram665_run56Rows.map Grid.ofRows
private theorem box17503_8_gram665_run56_eq : (box17503_8_gram665_run48.bind (run row17503Orientation.signs 5 0x32102176619432546152)) = box17503_8_gram665_run56 := by decide +kernel

private theorem box17503_8_gram665_run : box17503_8_gram663_right.bind (run row17503Orientation.signs 61 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a87483718387a184a1a381a08190818031) = box17503_8_gram665_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a87483718387a184a1a381a08190818031 box17503_8_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a8 box17503_8_gram665_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a1978193814381 box17503_8_gram665_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a7 box17503_8_gram665_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198 box17503_8_gram665_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120 box17503_8_gram665_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x3210217661943254615243816571425184906480918042969276 box17503_8_gram665_run48_eq (box17503_8_gram665_run56_eq)))))))

def box17503_8_gram665 : Tree 11 := .close 61 0x321021766194325461524381657142518490648091804296927690766194605286716571725164806120605275a154a192a186716571a2515198619475a140818490612095a8519864a79543605297a174a154a19781938143814081a941703153a891a851a890a850a87483718387a184a1a381a08190818031
private theorem box17503_8_gram665_checked : box17503_8_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram665_run (by decide +kernel)

def box17503_8_gram663 : Tree 11 := .split 4 0x504354a153a851a8 1 8 (136899671002453) box17503_8_gram664 box17503_8_gram665
private theorem box17503_8_gram663_checked : box17503_8_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram659_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram663_run box17503_8_gram663_left_eq box17503_8_gram663_right_eq box17503_8_gram664_checked box17503_8_gram665_checked

def box17503_8_gram659 : Tree 11 := .split 4 0x4381a37184a140a1 8 10 (-134972278045934) box17503_8_gram660 box17503_8_gram663
private theorem box17503_8_gram659_checked : box17503_8_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram658_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram659_run box17503_8_gram659_left_eq box17503_8_gram659_right_eq box17503_8_gram660_checked box17503_8_gram663_checked

private def box17503_8_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram658_right.bind (run row17503Orientation.signs 8 0x53a895a39381a371a94175a853a891a891a4718387a140a1a371))).map Grid.toRows)
private def box17503_8_gram666_run0 : Option (Grid 11) := box17503_8_gram666_run0Rows.map Grid.ofRows
private theorem box17503_8_gram666_run0_eq : (box17503_8_gram658_right.bind (run row17503Orientation.signs 8 0x53a895a39381a371a94175a853a891a891a4718387a140a1a371)) = box17503_8_gram666_run0 := by decide +kernel

private def box17503_8_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram666_run0.bind (run row17503Orientation.signs 5 0x53a895a39381a371a941))).map Grid.toRows)
private def box17503_8_gram666_run8 : Option (Grid 11) := box17503_8_gram666_run8Rows.map Grid.ofRows
private theorem box17503_8_gram666_run8_eq : (box17503_8_gram666_run0.bind (run row17503Orientation.signs 5 0x53a895a39381a371a941)) = box17503_8_gram666_run8 := by decide +kernel

private theorem box17503_8_gram666_run : box17503_8_gram658_right.bind (run row17503Orientation.signs 13 0x53a895a39381a371a94175a853a891a891a4718387a140a1a371) = box17503_8_gram666_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a895a39381a371a94175a853a891a891a4718387a140a1a371 box17503_8_gram666_run0_eq (box17503_8_gram666_run8_eq)

private def box17503_8_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram666_run8 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram666_left : Option (Grid 11) := box17503_8_gram666_leftRows.map Grid.ofRows
private theorem box17503_8_gram666_left_eq : splitChild? row17503Orientation.signs box17503_8_gram666_run8 0 0 8 10 (-134972278045934) false = box17503_8_gram666_left := by decide +kernel

private def box17503_8_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram666_run8 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram666_right : Option (Grid 11) := box17503_8_gram666_rightRows.map Grid.ofRows
private theorem box17503_8_gram666_right_eq : splitChild? row17503Orientation.signs box17503_8_gram666_run8 0 0 8 10 (-134972278045934) true = box17503_8_gram666_right := by decide +kernel

private def box17503_8_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram666_left.bind (run row17503Orientation.signs 8 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a991a851a8519895a3718387a184a1a981))).map Grid.toRows)
private def box17503_8_gram667_run0 : Option (Grid 11) := box17503_8_gram667_run0Rows.map Grid.ofRows
private theorem box17503_8_gram667_run0_eq : (box17503_8_gram666_left.bind (run row17503Orientation.signs 8 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a991a851a8519895a3718387a184a1a981)) = box17503_8_gram667_run0 := by decide +kernel

private def box17503_8_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram667_run0.bind (run row17503Orientation.signs 8 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a9))).map Grid.toRows)
private def box17503_8_gram667_run8 : Option (Grid 11) := box17503_8_gram667_run8Rows.map Grid.ofRows
private theorem box17503_8_gram667_run8_eq : (box17503_8_gram667_run0.bind (run row17503Orientation.signs 8 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a9)) = box17503_8_gram667_run8 := by decide +kernel

private def box17503_8_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram667_run8.bind (run row17503Orientation.signs 8 0x319093109076608460528671657161a993a86194))).map Grid.toRows)
private def box17503_8_gram667_run16 : Option (Grid 11) := box17503_8_gram667_run16Rows.map Grid.ofRows
private theorem box17503_8_gram667_run16_eq : (box17503_8_gram667_run8.bind (run row17503Orientation.signs 8 0x319093109076608460528671657161a993a86194)) = box17503_8_gram667_run16 := by decide +kernel

private def box17503_8_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram667_run16.bind (run row17503Orientation.signs 2 0x31909310))).map Grid.toRows)
private def box17503_8_gram667_run24 : Option (Grid 11) := box17503_8_gram667_run24Rows.map Grid.ofRows
private theorem box17503_8_gram667_run24_eq : (box17503_8_gram667_run16.bind (run row17503Orientation.signs 2 0x31909310)) = box17503_8_gram667_run24 := by decide +kernel

private theorem box17503_8_gram667_run : box17503_8_gram666_left.bind (run row17503Orientation.signs 26 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a991a851a8519895a3718387a184a1a981) = box17503_8_gram667_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a991a851a8519895a3718387a184a1a981 box17503_8_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a9 box17503_8_gram667_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x319093109076608460528671657161a993a86194 box17503_8_gram667_run16_eq (box17503_8_gram667_run24_eq)))

def box17503_8_gram667 : Tree 11 := .close 26 0x319093109076608460528671657161a993a86194508497a175a154a1a9419031703164a991a851a8519895a3718387a184a1a981
private theorem box17503_8_gram667_checked : box17503_8_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram666_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram667_run (by decide +kernel)

private def box17503_8_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram666_right.bind (run row17503Orientation.signs 8 0x619475a154a164a995a85198a94191a8))).map Grid.toRows)
private def box17503_8_gram668_run0 : Option (Grid 11) := box17503_8_gram668_run0Rows.map Grid.ofRows
private theorem box17503_8_gram668_run0_eq : (box17503_8_gram666_right.bind (run row17503Orientation.signs 8 0x619475a154a164a995a85198a94191a8)) = box17503_8_gram668_run0 := by decide +kernel

private theorem box17503_8_gram668_run : box17503_8_gram666_right.bind (run row17503Orientation.signs 8 0x619475a154a164a995a85198a94191a8) = box17503_8_gram668_run0 :=
  box17503_8_gram668_run0_eq

private def box17503_8_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram668_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram668_left : Option (Grid 11) := box17503_8_gram668_leftRows.map Grid.ofRows
private theorem box17503_8_gram668_left_eq : splitChild? row17503Orientation.signs box17503_8_gram668_run0 0 0 1 8 (136899671002453) false = box17503_8_gram668_left := by decide +kernel

private def box17503_8_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram668_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram668_right : Option (Grid 11) := box17503_8_gram668_rightRows.map Grid.ofRows
private theorem box17503_8_gram668_right_eq : splitChild? row17503Orientation.signs box17503_8_gram668_run0 0 0 1 8 (136899671002453) true = box17503_8_gram668_right := by decide +kernel

private def box17503_8_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram668_left.bind (run row17503Orientation.signs 8 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083504387a184a197814381a08190818031))).map Grid.toRows)
private def box17503_8_gram669_run0 : Option (Grid 11) := box17503_8_gram669_run0Rows.map Grid.ofRows
private theorem box17503_8_gram669_run0_eq : (box17503_8_gram668_left.bind (run row17503Orientation.signs 8 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083504387a184a197814381a08190818031)) = box17503_8_gram669_run0 := by decide +kernel

private def box17503_8_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram669_run0.bind (run row17503Orientation.signs 8 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083))).map Grid.toRows)
private def box17503_8_gram669_run8 : Option (Grid 11) := box17503_8_gram669_run8Rows.map Grid.ofRows
private theorem box17503_8_gram669_run8_eq : (box17503_8_gram669_run0.bind (run row17503Orientation.signs 8 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083)) = box17503_8_gram669_run8 := by decide +kernel

private def box17503_8_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram669_run8.bind (run row17503Orientation.signs 8 0x907660846052867165716480612061946052657164806120605297a175a184a140818671))).map Grid.toRows)
private def box17503_8_gram669_run16 : Option (Grid 11) := box17503_8_gram669_run16Rows.map Grid.ofRows
private theorem box17503_8_gram669_run16_eq : (box17503_8_gram669_run8.bind (run row17503Orientation.signs 8 0x907660846052867165716480612061946052657164806120605297a175a184a140818671)) = box17503_8_gram669_run16 := by decide +kernel

private def box17503_8_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram669_run16.bind (run row17503Orientation.signs 8 0x9076608460528671657164806120619460526571))).map Grid.toRows)
private def box17503_8_gram669_run24 : Option (Grid 11) := box17503_8_gram669_run24Rows.map Grid.ofRows
private theorem box17503_8_gram669_run24_eq : (box17503_8_gram669_run16.bind (run row17503Orientation.signs 8 0x9076608460528671657164806120619460526571)) = box17503_8_gram669_run24 := by decide +kernel

private def box17503_8_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram669_run24.bind (run row17503Orientation.signs 2 0x90766084))).map Grid.toRows)
private def box17503_8_gram669_run32 : Option (Grid 11) := box17503_8_gram669_run32Rows.map Grid.ofRows
private theorem box17503_8_gram669_run32_eq : (box17503_8_gram669_run24.bind (run row17503Orientation.signs 2 0x90766084)) = box17503_8_gram669_run32 := by decide +kernel

private theorem box17503_8_gram669_run : box17503_8_gram668_left.bind (run row17503Orientation.signs 34 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083504387a184a197814381a08190818031) = box17503_8_gram669_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083504387a184a197814381a08190818031 box17503_8_gram669_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083 box17503_8_gram669_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x907660846052867165716480612061946052657164806120605297a175a184a140818671 box17503_8_gram669_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9076608460528671657164806120619460526571 box17503_8_gram669_run24_eq (box17503_8_gram669_run32_eq))))

def box17503_8_gram669 : Tree 11 := .close 34 0x907660846052867165716480612061946052657164806120605297a175a184a14081867170318490215050a85198a09871837083504387a184a197814381a08190818031
private theorem box17503_8_gram669_checked : box17503_8_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram669_run (by decide +kernel)

private def box17503_8_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram668_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a098718387a150a1a381a08190818031))).map Grid.toRows)
private def box17503_8_gram670_run0 : Option (Grid 11) := box17503_8_gram670_run0Rows.map Grid.ofRows
private theorem box17503_8_gram670_run0_eq : (box17503_8_gram668_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a098718387a150a1a381a08190818031)) = box17503_8_gram670_run0 := by decide +kernel

private def box17503_8_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram670_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198))).map Grid.toRows)
private def box17503_8_gram670_run8 : Option (Grid 11) := box17503_8_gram670_run8Rows.map Grid.ofRows
private theorem box17503_8_gram670_run8_eq : (box17503_8_gram670_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a85198)) = box17503_8_gram670_run8 := by decide +kernel

private def box17503_8_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram670_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381))).map Grid.toRows)
private def box17503_8_gram670_run16 : Option (Grid 11) := box17503_8_gram670_run16Rows.map Grid.ofRows
private theorem box17503_8_gram670_run16_eq : (box17503_8_gram670_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381)) = box17503_8_gram670_run16 := by decide +kernel

private theorem box17503_8_gram670_run : box17503_8_gram668_right.bind (run row17503Orientation.signs 22 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a098718387a150a1a381a08190818031) = box17503_8_gram670_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a098718387a150a1a381a08190818031 box17503_8_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a19381a2517251a941215091a851a850a85198 box17503_8_gram670_run8_eq (box17503_8_gram670_run16_eq))

def box17503_8_gram670 : Tree 11 := .close 22 0x321032a921a9927697a19381a2517251a941215091a851a850a85198a098718387a150a1a381a08190818031
private theorem box17503_8_gram670_checked : box17503_8_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram668_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram670_run (by decide +kernel)

def box17503_8_gram668 : Tree 11 := .split 8 0x619475a154a164a995a85198a94191a8 1 8 (136899671002453) box17503_8_gram669 box17503_8_gram670
private theorem box17503_8_gram668_checked : box17503_8_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram666_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram668_run box17503_8_gram668_left_eq box17503_8_gram668_right_eq box17503_8_gram669_checked box17503_8_gram670_checked

def box17503_8_gram666 : Tree 11 := .split 13 0x53a895a39381a371a94175a853a891a891a4718387a140a1a371 8 10 (-134972278045934) box17503_8_gram667 box17503_8_gram668
private theorem box17503_8_gram666_checked : box17503_8_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram666_run box17503_8_gram666_left_eq box17503_8_gram666_right_eq box17503_8_gram667_checked box17503_8_gram668_checked

def box17503_8_gram658 : Tree 11 := .split 5 0x903191a89381a0818031 1 10 (134972278045933) box17503_8_gram659 box17503_8_gram666
private theorem box17503_8_gram658_checked : box17503_8_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram642_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram658_run box17503_8_gram658_left_eq box17503_8_gram658_right_eq box17503_8_gram659_checked box17503_8_gram666_checked

def box17503_8_gram642 : Tree 11 := .split 2 0x82a5a285 1 8 (124662301298082) box17503_8_gram643 box17503_8_gram658
theorem box17503_8_gram642_checked : box17503_8_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram641_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram642_run box17503_8_gram642_left_eq box17503_8_gram642_right_eq box17503_8_gram643_checked box17503_8_gram658_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
