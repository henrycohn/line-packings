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
private def box17503_10_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram640_left.bind (run row17503Orientation.signs 8 0x90414031431091a44031a9804310904191a4a983a071a3414031438170818731))).map Grid.toRows)
private def box17503_10_gram641_run0 : Option (Grid 11) := box17503_10_gram641_run0Rows.map Grid.ofRows
private theorem box17503_10_gram641_run0_eq : (box17503_10_gram640_left.bind (run row17503Orientation.signs 8 0x90414031431091a44031a9804310904191a4a983a071a3414031438170818731)) = box17503_10_gram641_run0 := by decide +kernel

private def box17503_10_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram641_run0.bind (run row17503Orientation.signs 8 0x90414031431091a44031a98043109041))).map Grid.toRows)
private def box17503_10_gram641_run8 : Option (Grid 11) := box17503_10_gram641_run8Rows.map Grid.ofRows
private theorem box17503_10_gram641_run8_eq : (box17503_10_gram641_run0.bind (run row17503Orientation.signs 8 0x90414031431091a44031a98043109041)) = box17503_10_gram641_run8 := by decide +kernel

private theorem box17503_10_gram641_run : box17503_10_gram640_left.bind (run row17503Orientation.signs 16 0x90414031431091a44031a9804310904191a4a983a071a3414031438170818731) = box17503_10_gram641_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90414031431091a44031a9804310904191a4a983a071a3414031438170818731 box17503_10_gram641_run0_eq (box17503_10_gram641_run8_eq)

private def box17503_10_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram641_run8 0 0 1 10 (173895602054986) false).map Grid.toRows)
private def box17503_10_gram641_left : Option (Grid 11) := box17503_10_gram641_leftRows.map Grid.ofRows
private theorem box17503_10_gram641_left_eq : splitChild? row17503Orientation.signs box17503_10_gram641_run8 0 0 1 10 (173895602054986) false = box17503_10_gram641_left := by decide +kernel

private def box17503_10_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram641_run8 0 0 1 10 (173895602054986) true).map Grid.toRows)
private def box17503_10_gram641_right : Option (Grid 11) := box17503_10_gram641_rightRows.map Grid.ofRows
private theorem box17503_10_gram641_right_eq : splitChild? row17503Orientation.signs box17503_10_gram641_run8 0 0 1 10 (173895602054986) true = box17503_10_gram641_right := by decide +kernel

private def box17503_10_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram641_left.bind (run row17503Orientation.signs 1 0xa071))).map Grid.toRows)
private def box17503_10_gram642_run0 : Option (Grid 11) := box17503_10_gram642_run0Rows.map Grid.ofRows
private theorem box17503_10_gram642_run0_eq : (box17503_10_gram641_left.bind (run row17503Orientation.signs 1 0xa071)) = box17503_10_gram642_run0 := by decide +kernel

private theorem box17503_10_gram642_run : box17503_10_gram641_left.bind (run row17503Orientation.signs 1 0xa071) = box17503_10_gram642_run0 :=
  box17503_10_gram642_run0_eq

private def box17503_10_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram642_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram642_left : Option (Grid 11) := box17503_10_gram642_leftRows.map Grid.ofRows
private theorem box17503_10_gram642_left_eq : splitChild? row17503Orientation.signs box17503_10_gram642_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram642_left := by decide +kernel

private def box17503_10_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram642_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram642_right : Option (Grid 11) := box17503_10_gram642_rightRows.map Grid.ofRows
private theorem box17503_10_gram642_right_eq : splitChild? row17503Orientation.signs box17503_10_gram642_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram642_right := by decide +kernel

private def box17503_10_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram642_left.bind (run row17503Orientation.signs 7 0x91a4a980908182a5a28591a4a980))).map Grid.toRows)
private def box17503_10_gram643_run0 : Option (Grid 11) := box17503_10_gram643_run0Rows.map Grid.ofRows
private theorem box17503_10_gram643_run0_eq : (box17503_10_gram642_left.bind (run row17503Orientation.signs 7 0x91a4a980908182a5a28591a4a980)) = box17503_10_gram643_run0 := by decide +kernel

private theorem box17503_10_gram643_run : box17503_10_gram642_left.bind (run row17503Orientation.signs 7 0x91a4a980908182a5a28591a4a980) = box17503_10_gram643_run0 :=
  box17503_10_gram643_run0_eq

private def box17503_10_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram643_run0 0 0 1 8 (28818570191337) false).map Grid.toRows)
private def box17503_10_gram643_left : Option (Grid 11) := box17503_10_gram643_leftRows.map Grid.ofRows
private theorem box17503_10_gram643_left_eq : splitChild? row17503Orientation.signs box17503_10_gram643_run0 0 0 1 8 (28818570191337) false = box17503_10_gram643_left := by decide +kernel

private def box17503_10_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram643_run0 0 0 1 8 (28818570191337) true).map Grid.toRows)
private def box17503_10_gram643_right : Option (Grid 11) := box17503_10_gram643_rightRows.map Grid.ofRows
private theorem box17503_10_gram643_right_eq : splitChild? row17503Orientation.signs box17503_10_gram643_run0 0 0 1 8 (28818570191337) true = box17503_10_gram643_right := by decide +kernel

private def box17503_10_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram643_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818431))).map Grid.toRows)
private def box17503_10_gram644_run0 : Option (Grid 11) := box17503_10_gram644_run0Rows.map Grid.ofRows
private theorem box17503_10_gram644_run0_eq : (box17503_10_gram643_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818431)) = box17503_10_gram644_run0 := by decide +kernel

private theorem box17503_10_gram644_run : box17503_10_gram643_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818431) = box17503_10_gram644_run0 :=
  box17503_10_gram644_run0_eq

def box17503_10_gram644 : Tree 11 := .close 8 0x8041403184a043104381a08140818431
private theorem box17503_10_gram644_checked : box17503_10_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram643_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram644_run (by decide +kernel)

private def box17503_10_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram643_right.bind (run row17503Orientation.signs 8 0x809490a29052408184a092a0a940a285905292814081927184a082a09580218050a89781a08190818031))).map Grid.toRows)
private def box17503_10_gram645_run0 : Option (Grid 11) := box17503_10_gram645_run0Rows.map Grid.ofRows
private theorem box17503_10_gram645_run0_eq : (box17503_10_gram643_right.bind (run row17503Orientation.signs 8 0x809490a29052408184a092a0a940a285905292814081927184a082a09580218050a89781a08190818031)) = box17503_10_gram645_run0 := by decide +kernel

private def box17503_10_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram645_run0.bind (run row17503Orientation.signs 8 0x809490a29052408184a092a0a940a285905292814081927184a0))).map Grid.toRows)
private def box17503_10_gram645_run8 : Option (Grid 11) := box17503_10_gram645_run8Rows.map Grid.ofRows
private theorem box17503_10_gram645_run8_eq : (box17503_10_gram645_run0.bind (run row17503Orientation.signs 8 0x809490a29052408184a092a0a940a285905292814081927184a0)) = box17503_10_gram645_run8 := by decide +kernel

private def box17503_10_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram645_run8.bind (run row17503Orientation.signs 5 0x809490a29052408184a0))).map Grid.toRows)
private def box17503_10_gram645_run16 : Option (Grid 11) := box17503_10_gram645_run16Rows.map Grid.ofRows
private theorem box17503_10_gram645_run16_eq : (box17503_10_gram645_run8.bind (run row17503Orientation.signs 5 0x809490a29052408184a0)) = box17503_10_gram645_run16 := by decide +kernel

private theorem box17503_10_gram645_run : box17503_10_gram643_right.bind (run row17503Orientation.signs 21 0x809490a29052408184a092a0a940a285905292814081927184a082a09580218050a89781a08190818031) = box17503_10_gram645_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a29052408184a092a0a940a285905292814081927184a082a09580218050a89781a08190818031 box17503_10_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052408184a092a0a940a285905292814081927184a0 box17503_10_gram645_run8_eq (box17503_10_gram645_run16_eq))

def box17503_10_gram645 : Tree 11 := .close 21 0x809490a29052408184a092a0a940a285905292814081927184a082a09580218050a89781a08190818031
private theorem box17503_10_gram645_checked : box17503_10_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram643_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram645_run (by decide +kernel)

def box17503_10_gram643 : Tree 11 := .split 7 0x91a4a980908182a5a28591a4a980 1 8 (28818570191337) box17503_10_gram644 box17503_10_gram645
private theorem box17503_10_gram643_checked : box17503_10_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram642_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram643_run box17503_10_gram643_left_eq box17503_10_gram643_right_eq box17503_10_gram644_checked box17503_10_gram645_checked

private def box17503_10_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram642_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818041843184a081a0431080a140a1a081))).map Grid.toRows)
private def box17503_10_gram646_run0 : Option (Grid 11) := box17503_10_gram646_run0Rows.map Grid.ofRows
private theorem box17503_10_gram646_run0_eq : (box17503_10_gram642_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818041843184a081a0431080a140a1a081)) = box17503_10_gram646_run0 := by decide +kernel

private def box17503_10_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram646_run0.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0814081))).map Grid.toRows)
private def box17503_10_gram646_run8 : Option (Grid 11) := box17503_10_gram646_run8Rows.map Grid.ofRows
private theorem box17503_10_gram646_run8_eq : (box17503_10_gram646_run0.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0814081)) = box17503_10_gram646_run8 := by decide +kernel

private theorem box17503_10_gram646_run : box17503_10_gram642_right.bind (run row17503Orientation.signs 15 0x8041403184a043104381a08140818041843184a081a0431080a140a1a081) = box17503_10_gram646_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8041403184a043104381a08140818041843184a081a0431080a140a1a081 box17503_10_gram646_run0_eq (box17503_10_gram646_run8_eq)

def box17503_10_gram646 : Tree 11 := .close 15 0x8041403184a043104381a08140818041843184a081a0431080a140a1a081
private theorem box17503_10_gram646_checked : box17503_10_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram646_run (by decide +kernel)

def box17503_10_gram642 : Tree 11 := .split 1 0xa071 8 10 (-123794306852361) box17503_10_gram643 box17503_10_gram646
private theorem box17503_10_gram642_checked : box17503_10_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram641_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram642_run box17503_10_gram642_left_eq box17503_10_gram642_right_eq box17503_10_gram643_checked box17503_10_gram646_checked

private def box17503_10_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram641_right.bind (run row17503Orientation.signs 3 0xa071a0418431))).map Grid.toRows)
private def box17503_10_gram647_run0 : Option (Grid 11) := box17503_10_gram647_run0Rows.map Grid.ofRows
private theorem box17503_10_gram647_run0_eq : (box17503_10_gram641_right.bind (run row17503Orientation.signs 3 0xa071a0418431)) = box17503_10_gram647_run0 := by decide +kernel

private theorem box17503_10_gram647_run : box17503_10_gram641_right.bind (run row17503Orientation.signs 3 0xa071a0418431) = box17503_10_gram647_run0 :=
  box17503_10_gram647_run0_eq

private def box17503_10_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram647_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram647_left : Option (Grid 11) := box17503_10_gram647_leftRows.map Grid.ofRows
private theorem box17503_10_gram647_left_eq : splitChild? row17503Orientation.signs box17503_10_gram647_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram647_left := by decide +kernel

private def box17503_10_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram647_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram647_right : Option (Grid 11) := box17503_10_gram647_rightRows.map Grid.ofRows
private theorem box17503_10_gram647_right_eq : splitChild? row17503Orientation.signs box17503_10_gram647_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram647_right := by decide +kernel

private def box17503_10_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram647_left.bind (run row17503Orientation.signs 8 0x6194908191a4a9805073908175a853a882a5a28591a4a980))).map Grid.toRows)
private def box17503_10_gram648_run0 : Option (Grid 11) := box17503_10_gram648_run0Rows.map Grid.ofRows
private theorem box17503_10_gram648_run0_eq : (box17503_10_gram647_left.bind (run row17503Orientation.signs 8 0x6194908191a4a9805073908175a853a882a5a28591a4a980)) = box17503_10_gram648_run0 := by decide +kernel

private def box17503_10_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram648_run0.bind (run row17503Orientation.signs 4 0x6194908191a4a980))).map Grid.toRows)
private def box17503_10_gram648_run8 : Option (Grid 11) := box17503_10_gram648_run8Rows.map Grid.ofRows
private theorem box17503_10_gram648_run8_eq : (box17503_10_gram648_run0.bind (run row17503Orientation.signs 4 0x6194908191a4a980)) = box17503_10_gram648_run8 := by decide +kernel

private theorem box17503_10_gram648_run : box17503_10_gram647_left.bind (run row17503Orientation.signs 12 0x6194908191a4a9805073908175a853a882a5a28591a4a980) = box17503_10_gram648_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x6194908191a4a9805073908175a853a882a5a28591a4a980 box17503_10_gram648_run0_eq (box17503_10_gram648_run8_eq)

private def box17503_10_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram648_run8 0 0 1 8 (28818570191337) false).map Grid.toRows)
private def box17503_10_gram648_left : Option (Grid 11) := box17503_10_gram648_leftRows.map Grid.ofRows
private theorem box17503_10_gram648_left_eq : splitChild? row17503Orientation.signs box17503_10_gram648_run8 0 0 1 8 (28818570191337) false = box17503_10_gram648_left := by decide +kernel

private def box17503_10_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram648_run8 0 0 1 8 (28818570191337) true).map Grid.toRows)
private def box17503_10_gram648_right : Option (Grid 11) := box17503_10_gram648_rightRows.map Grid.ofRows
private theorem box17503_10_gram648_right_eq : splitChild? row17503Orientation.signs box17503_10_gram648_run8 0 0 1 8 (28818570191337) true = box17503_10_gram648_right := by decide +kernel

private def box17503_10_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram648_left.bind (run row17503Orientation.signs 8 0x60949084906260529281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980))).map Grid.toRows)
private def box17503_10_gram649_run0 : Option (Grid 11) := box17503_10_gram649_run0Rows.map Grid.ofRows
private theorem box17503_10_gram649_run0_eq : (box17503_10_gram648_left.bind (run row17503Orientation.signs 8 0x60949084906260529281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980)) = box17503_10_gram649_run0 := by decide +kernel

private def box17503_10_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram649_run0.bind (run row17503Orientation.signs 8 0x60949084906260529281408192718041843184a082a064802180431050a891a46084))).map Grid.toRows)
private def box17503_10_gram649_run8 : Option (Grid 11) := box17503_10_gram649_run8Rows.map Grid.ofRows
private theorem box17503_10_gram649_run8_eq : (box17503_10_gram649_run0.bind (run row17503Orientation.signs 8 0x60949084906260529281408192718041843184a082a064802180431050a891a46084)) = box17503_10_gram649_run8 := by decide +kernel

private def box17503_10_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram649_run8.bind (run row17503Orientation.signs 8 0x609490849062605292814081927180418431))).map Grid.toRows)
private def box17503_10_gram649_run16 : Option (Grid 11) := box17503_10_gram649_run16Rows.map Grid.ofRows
private theorem box17503_10_gram649_run16_eq : (box17503_10_gram649_run8.bind (run row17503Orientation.signs 8 0x609490849062605292814081927180418431)) = box17503_10_gram649_run16 := by decide +kernel

private def box17503_10_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram649_run16.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_10_gram649_run24 : Option (Grid 11) := box17503_10_gram649_run24Rows.map Grid.ofRows
private theorem box17503_10_gram649_run24_eq : (box17503_10_gram649_run16.bind (run row17503Orientation.signs 1 0x6094)) = box17503_10_gram649_run24 := by decide +kernel

private theorem box17503_10_gram649_run : box17503_10_gram648_left.bind (run row17503Orientation.signs 25 0x60949084906260529281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980) = box17503_10_gram649_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x60949084906260529281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980 box17503_10_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x60949084906260529281408192718041843184a082a064802180431050a891a46084 box17503_10_gram649_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x609490849062605292814081927180418431 box17503_10_gram649_run16_eq (box17503_10_gram649_run24_eq)))

def box17503_10_gram649 : Tree 11 := .close 25 0x60949084906260529281408192718041843184a082a064802180431050a891a460849781a08140818671804187318431a980
private theorem box17503_10_gram649_checked : box17503_10_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram648_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram649_run (by decide +kernel)

private def box17503_10_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram648_right.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a07184312180431053a89781a381708140818031))).map Grid.toRows)
private def box17503_10_gram650_run0 : Option (Grid 11) := box17503_10_gram650_run0Rows.map Grid.ofRows
private theorem box17503_10_gram650_run0_eq : (box17503_10_gram648_right.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a07184312180431053a89781a381708140818031)) = box17503_10_gram650_run0 := by decide +kernel

private def box17503_10_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram650_run0.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a0718431))).map Grid.toRows)
private def box17503_10_gram650_run8 : Option (Grid 11) := box17503_10_gram650_run8Rows.map Grid.ofRows
private theorem box17503_10_gram650_run8_eq : (box17503_10_gram650_run0.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a0718431)) = box17503_10_gram650_run8 := by decide +kernel

private def box17503_10_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram650_run8.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a9806120))).map Grid.toRows)
private def box17503_10_gram650_run16 : Option (Grid 11) := box17503_10_gram650_run16Rows.map Grid.ofRows
private theorem box17503_10_gram650_run16_eq : (box17503_10_gram650_run8.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a9806120)) = box17503_10_gram650_run16 := by decide +kernel

private def box17503_10_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram650_run16.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3))).map Grid.toRows)
private def box17503_10_gram650_run24 : Option (Grid 11) := box17503_10_gram650_run24Rows.map Grid.ofRows
private theorem box17503_10_gram650_run24_eq : (box17503_10_gram650_run16.bind (run row17503Orientation.signs 8 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3)) = box17503_10_gram650_run24 := by decide +kernel

private def box17503_10_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram650_run24.bind (run row17503Orientation.signs 8 0xa08550825062a042604240818490428082406520429660949062))).map Grid.toRows)
private def box17503_10_gram650_run32 : Option (Grid 11) := box17503_10_gram650_run32Rows.map Grid.ofRows
private theorem box17503_10_gram650_run32_eq : (box17503_10_gram650_run24.bind (run row17503Orientation.signs 8 0xa08550825062a042604240818490428082406520429660949062)) = box17503_10_gram650_run32 := by decide +kernel

private def box17503_10_gram650_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram650_run32.bind (run row17503Orientation.signs 5 0xa08550825062a0426042))).map Grid.toRows)
private def box17503_10_gram650_run40 : Option (Grid 11) := box17503_10_gram650_run40Rows.map Grid.ofRows
private theorem box17503_10_gram650_run40_eq : (box17503_10_gram650_run32.bind (run row17503Orientation.signs 5 0xa08550825062a0426042)) = box17503_10_gram650_run40 := by decide +kernel

private theorem box17503_10_gram650_run : box17503_10_gram648_right.bind (run row17503Orientation.signs 45 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a07184312180431053a89781a381708140818031) = box17503_10_gram650_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a07184312180431053a89781a381708140818031 box17503_10_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a0718431 box17503_10_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a9806120 box17503_10_gram650_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3 box17503_10_gram650_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa08550825062a042604240818490428082406520429660949062 box17503_10_gram650_run32_eq (box17503_10_gram650_run40_eq)))))

def box17503_10_gram650 : Tree 11 := .close 45 0xa08550825062a0426042408184904280824065204296609490629281408184316480431091a4608482a3a25342814081867192718431a980612043104210321050a890814081a07184312180431053a89781a381708140818031
private theorem box17503_10_gram650_checked : box17503_10_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram648_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram650_run (by decide +kernel)

def box17503_10_gram648 : Tree 11 := .split 12 0x6194908191a4a9805073908175a853a882a5a28591a4a980 1 8 (28818570191337) box17503_10_gram649 box17503_10_gram650
private theorem box17503_10_gram648_checked : box17503_10_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram647_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram648_run box17503_10_gram648_left_eq box17503_10_gram648_right_eq box17503_10_gram649_checked box17503_10_gram650_checked

private def box17503_10_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram647_right.bind (run row17503Orientation.signs 8 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a980431050a8a28591844381804184a082a0a081))).map Grid.toRows)
private def box17503_10_gram651_run0 : Option (Grid 11) := box17503_10_gram651_run0Rows.map Grid.ofRows
private theorem box17503_10_gram651_run0_eq : (box17503_10_gram647_right.bind (run row17503Orientation.signs 8 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a980431050a8a28591844381804184a082a0a081)) = box17503_10_gram651_run0 := by decide +kernel

private def box17503_10_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram651_run0.bind (run row17503Orientation.signs 8 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a9804310))).map Grid.toRows)
private def box17503_10_gram651_run8 : Option (Grid 11) := box17503_10_gram651_run8Rows.map Grid.ofRows
private theorem box17503_10_gram651_run8_eq : (box17503_10_gram651_run0.bind (run row17503Orientation.signs 8 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a9804310)) = box17503_10_gram651_run8 := by decide +kernel

private def box17503_10_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram651_run8.bind (run row17503Orientation.signs 8 0x908490a28431403192a0a94043109076a28592a460529781))).map Grid.toRows)
private def box17503_10_gram651_run16 : Option (Grid 11) := box17503_10_gram651_run16Rows.map Grid.ofRows
private theorem box17503_10_gram651_run16_eq : (box17503_10_gram651_run8.bind (run row17503Orientation.signs 8 0x908490a28431403192a0a94043109076a28592a460529781)) = box17503_10_gram651_run16 := by decide +kernel

private def box17503_10_gram651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram651_run16.bind (run row17503Orientation.signs 4 0x908490a284314031))).map Grid.toRows)
private def box17503_10_gram651_run24 : Option (Grid 11) := box17503_10_gram651_run24Rows.map Grid.ofRows
private theorem box17503_10_gram651_run24_eq : (box17503_10_gram651_run16.bind (run row17503Orientation.signs 4 0x908490a284314031)) = box17503_10_gram651_run24 := by decide +kernel

private theorem box17503_10_gram651_run : box17503_10_gram647_right.bind (run row17503Orientation.signs 28 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a980431050a8a28591844381804184a082a0a081) = box17503_10_gram651_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a980431050a8a28591844381804184a082a0a081 box17503_10_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a9804310 box17503_10_gram651_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a28431403192a0a94043109076a28592a460529781 box17503_10_gram651_run16_eq (box17503_10_gram651_run24_eq)))

def box17503_10_gram651 : Tree 11 := .close 28 0x908490a28431403192a0a94043109076a28592a46052978190818041403184a082a042a0a980431050a8a28591844381804184a082a0a081
private theorem box17503_10_gram651_checked : box17503_10_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram647_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram651_run (by decide +kernel)

def box17503_10_gram647 : Tree 11 := .split 3 0xa071a0418431 8 10 (-123794306852361) box17503_10_gram648 box17503_10_gram651
private theorem box17503_10_gram647_checked : box17503_10_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram641_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram647_run box17503_10_gram647_left_eq box17503_10_gram647_right_eq box17503_10_gram648_checked box17503_10_gram651_checked

def box17503_10_gram641 : Tree 11 := .split 16 0x90414031431091a44031a9804310904191a4a983a071a3414031438170818731 1 10 (173895602054986) box17503_10_gram642 box17503_10_gram647
theorem box17503_10_gram641_checked : box17503_10_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram640_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram641_run box17503_10_gram641_left_eq box17503_10_gram641_right_eq box17503_10_gram642_checked box17503_10_gram647_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
