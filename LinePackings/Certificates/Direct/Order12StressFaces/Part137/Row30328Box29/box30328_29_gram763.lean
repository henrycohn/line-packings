module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram763_run : box30328_29_gram711_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram711_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram711_right

private def box30328_29_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram711_right 0 0 5 7 (-169387751724013) false).map Grid.toRows)
private def box30328_29_gram763_left : Option (Grid 12) := box30328_29_gram763_leftRows.map Grid.ofRows
private theorem box30328_29_gram763_left_eq : splitChild? row30328Orientation.signs box30328_29_gram711_right 0 0 5 7 (-169387751724013) false = box30328_29_gram763_left := by decide +kernel

private def box30328_29_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram711_right 0 0 5 7 (-169387751724013) true).map Grid.toRows)
private def box30328_29_gram763_right : Option (Grid 12) := box30328_29_gram763_rightRows.map Grid.ofRows
private theorem box30328_29_gram763_right_eq : splitChild? row30328Orientation.signs box30328_29_gram711_right 0 0 5 7 (-169387751724013) true = box30328_29_gram763_right := by decide +kernel

private def box30328_29_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram763_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram764_run0 : Option (Grid 12) := box30328_29_gram764_run0Rows.map Grid.ofRows
private theorem box30328_29_gram764_run0_eq : (box30328_29_gram763_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram764_run0 := by decide +kernel

private theorem box30328_29_gram764_run : box30328_29_gram763_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram764_run0 :=
  box30328_29_gram764_run0_eq

def box30328_29_gram764 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram764_checked : box30328_29_gram764.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram763_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram764_run (by decide +kernel)

private theorem box30328_29_gram765_run : box30328_29_gram763_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram763_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram763_right

private def box30328_29_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram763_right 0 0 0 7 (154391794556326) false).map Grid.toRows)
private def box30328_29_gram765_left : Option (Grid 12) := box30328_29_gram765_leftRows.map Grid.ofRows
private theorem box30328_29_gram765_left_eq : splitChild? row30328Orientation.signs box30328_29_gram763_right 0 0 0 7 (154391794556326) false = box30328_29_gram765_left := by decide +kernel

private def box30328_29_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram763_right 0 0 0 7 (154391794556326) true).map Grid.toRows)
private def box30328_29_gram765_right : Option (Grid 12) := box30328_29_gram765_rightRows.map Grid.ofRows
private theorem box30328_29_gram765_right_eq : splitChild? row30328Orientation.signs box30328_29_gram763_right 0 0 0 7 (154391794556326) true = box30328_29_gram765_right := by decide +kernel

private def box30328_29_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram765_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_29_gram766_run0 : Option (Grid 12) := box30328_29_gram766_run0Rows.map Grid.ofRows
private theorem box30328_29_gram766_run0_eq : (box30328_29_gram765_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_29_gram766_run0 := by decide +kernel

private theorem box30328_29_gram766_run : box30328_29_gram765_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_29_gram766_run0 :=
  box30328_29_gram766_run0_eq

private def box30328_29_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram766_run0 0 0 0 5 (186829134607672) false).map Grid.toRows)
private def box30328_29_gram766_left : Option (Grid 12) := box30328_29_gram766_leftRows.map Grid.ofRows
private theorem box30328_29_gram766_left_eq : splitChild? row30328Orientation.signs box30328_29_gram766_run0 0 0 0 5 (186829134607672) false = box30328_29_gram766_left := by decide +kernel

private def box30328_29_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram766_run0 0 0 0 5 (186829134607672) true).map Grid.toRows)
private def box30328_29_gram766_right : Option (Grid 12) := box30328_29_gram766_rightRows.map Grid.ofRows
private theorem box30328_29_gram766_right_eq : splitChild? row30328Orientation.signs box30328_29_gram766_run0 0 0 0 5 (186829134607672) true = box30328_29_gram766_right := by decide +kernel

private def box30328_29_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram766_left.bind (run row30328Orientation.signs 8 0xa0b5b0a58073a120a0b5b0a571502150))).map Grid.toRows)
private def box30328_29_gram767_run0 : Option (Grid 12) := box30328_29_gram767_run0Rows.map Grid.ofRows
private theorem box30328_29_gram767_run0_eq : (box30328_29_gram766_left.bind (run row30328Orientation.signs 8 0xa0b5b0a58073a120a0b5b0a571502150)) = box30328_29_gram767_run0 := by decide +kernel

private theorem box30328_29_gram767_run : box30328_29_gram766_left.bind (run row30328Orientation.signs 8 0xa0b5b0a58073a120a0b5b0a571502150) = box30328_29_gram767_run0 :=
  box30328_29_gram767_run0_eq

private def box30328_29_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram767_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram767_left : Option (Grid 12) := box30328_29_gram767_leftRows.map Grid.ofRows
private theorem box30328_29_gram767_left_eq : splitChild? row30328Orientation.signs box30328_29_gram767_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram767_left := by decide +kernel

private def box30328_29_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram767_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram767_right : Option (Grid 12) := box30328_29_gram767_rightRows.map Grid.ofRows
private theorem box30328_29_gram767_right_eq : splitChild? row30328Orientation.signs box30328_29_gram767_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram767_right := by decide +kernel

private def box30328_29_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram767_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram768_run0 : Option (Grid 12) := box30328_29_gram768_run0Rows.map Grid.ofRows
private theorem box30328_29_gram768_run0_eq : (box30328_29_gram767_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram768_run0 := by decide +kernel

private theorem box30328_29_gram768_run : box30328_29_gram767_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram768_run0 :=
  box30328_29_gram768_run0_eq

def box30328_29_gram768 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram768_checked : box30328_29_gram768.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram767_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram768_run (by decide +kernel)

private def box30328_29_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram767_right.bind (run row30328Orientation.signs 32 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b572b5a0b571a5b0a58073a372a8b087b0a1b086a0b2a032a0a8b7b0a7a2b572b5a0b5b0a58073a3726052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075a372))).map Grid.toRows)
private def box30328_29_gram769_run0 : Option (Grid 12) := box30328_29_gram769_run0Rows.map Grid.ofRows
private theorem box30328_29_gram769_run0_eq : (box30328_29_gram767_right.bind (run row30328Orientation.signs 32 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b572b5a0b571a5b0a58073a372a8b087b0a1b086a0b2a032a0a8b7b0a7a2b572b5a0b5b0a58073a3726052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075a372)) = box30328_29_gram769_run0 := by decide +kernel

private def box30328_29_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram769_run0.bind (run row30328Orientation.signs 19 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b5))).map Grid.toRows)
private def box30328_29_gram769_run32 : Option (Grid 12) := box30328_29_gram769_run32Rows.map Grid.ofRows
private theorem box30328_29_gram769_run32_eq : (box30328_29_gram769_run0.bind (run row30328Orientation.signs 19 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b5)) = box30328_29_gram769_run32 := by decide +kernel

private theorem box30328_29_gram769_run : box30328_29_gram767_right.bind (run row30328Orientation.signs 51 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b572b5a0b571a5b0a58073a372a8b087b0a1b086a0b2a032a0a8b7b0a7a2b572b5a0b5b0a58073a3726052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075a372) = box30328_29_gram769_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b572b5a0b571a5b0a58073a372a8b087b0a1b086a0b2a032a0a8b7b0a7a2b572b5a0b5b0a58073a3726052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075a372 box30328_29_gram769_run0_eq (box30328_29_gram769_run32_eq)

def box30328_29_gram769 : Tree 12 := .close 51 0x10535382508282a05380a8508520531082b680733172805287b086b086a082a032a082b6a2b572b5a0b571a5b0a58073a372a8b087b0a1b086a0b2a032a0a8b7b0a7a2b572b5a0b5b0a58073a3726052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075a372
private theorem box30328_29_gram769_checked : box30328_29_gram769.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram767_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram769_run (by decide +kernel)

def box30328_29_gram767 : Tree 12 := .split 8 0xa0b5b0a58073a120a0b5b0a571502150 5 7 (-149416916714766) box30328_29_gram768 box30328_29_gram769
private theorem box30328_29_gram767_checked : box30328_29_gram767.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram766_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram767_run box30328_29_gram767_left_eq box30328_29_gram767_right_eq box30328_29_gram768_checked box30328_29_gram769_checked

private def box30328_29_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram766_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram770_run0 : Option (Grid 12) := box30328_29_gram770_run0Rows.map Grid.ofRows
private theorem box30328_29_gram770_run0_eq : (box30328_29_gram766_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram770_run0 := by decide +kernel

private theorem box30328_29_gram770_run : box30328_29_gram766_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram770_run0 :=
  box30328_29_gram770_run0_eq

def box30328_29_gram770 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram770_checked : box30328_29_gram770.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram766_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram770_run (by decide +kernel)

def box30328_29_gram766 : Tree 12 := .split 1 0x3270 0 5 (186829134607672) box30328_29_gram767 box30328_29_gram770
private theorem box30328_29_gram766_checked : box30328_29_gram766.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram765_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram766_run box30328_29_gram766_left_eq box30328_29_gram766_right_eq box30328_29_gram767_checked box30328_29_gram770_checked

private def box30328_29_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram765_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram771_run0 : Option (Grid 12) := box30328_29_gram771_run0Rows.map Grid.ofRows
private theorem box30328_29_gram771_run0_eq : (box30328_29_gram765_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram771_run0 := by decide +kernel

private theorem box30328_29_gram771_run : box30328_29_gram765_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram771_run0 :=
  box30328_29_gram771_run0_eq

def box30328_29_gram771 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram771_checked : box30328_29_gram771.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram765_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram771_run (by decide +kernel)

def box30328_29_gram765 : Tree 12 := .split 0 0x0 0 7 (154391794556326) box30328_29_gram766 box30328_29_gram771
private theorem box30328_29_gram765_checked : box30328_29_gram765.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram763_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram765_run box30328_29_gram765_left_eq box30328_29_gram765_right_eq box30328_29_gram766_checked box30328_29_gram771_checked

def box30328_29_gram763 : Tree 12 := .split 0 0x0 5 7 (-169387751724013) box30328_29_gram764 box30328_29_gram765
theorem box30328_29_gram763_checked : box30328_29_gram763.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram711_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram763_run box30328_29_gram763_left_eq box30328_29_gram763_right_eq box30328_29_gram764_checked box30328_29_gram765_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
