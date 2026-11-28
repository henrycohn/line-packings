module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram123_right.bind (run row30328Orientation.signs 3 0x75a665b765a7))).map Grid.toRows)
private def box30328_19_gram351_run0 : Option (Grid 12) := box30328_19_gram351_run0Rows.map Grid.ofRows
private theorem box30328_19_gram351_run0_eq : (box30328_19_gram123_right.bind (run row30328Orientation.signs 3 0x75a665b765a7)) = box30328_19_gram351_run0 := by decide +kernel

private theorem box30328_19_gram351_run : box30328_19_gram123_right.bind (run row30328Orientation.signs 3 0x75a665b765a7) = box30328_19_gram351_run0 :=
  box30328_19_gram351_run0_eq

private def box30328_19_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram351_run0 0 0 0 5 (161577011761072) false).map Grid.toRows)
private def box30328_19_gram351_left : Option (Grid 12) := box30328_19_gram351_leftRows.map Grid.ofRows
private theorem box30328_19_gram351_left_eq : splitChild? row30328Orientation.signs box30328_19_gram351_run0 0 0 0 5 (161577011761072) false = box30328_19_gram351_left := by decide +kernel

private def box30328_19_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram351_run0 0 0 0 5 (161577011761072) true).map Grid.toRows)
private def box30328_19_gram351_right : Option (Grid 12) := box30328_19_gram351_rightRows.map Grid.ofRows
private theorem box30328_19_gram351_right_eq : splitChild? row30328Orientation.signs box30328_19_gram351_run0 0 0 0 5 (161577011761072) true = box30328_19_gram351_right := by decide +kernel

private def box30328_19_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram351_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_19_gram352_run0 : Option (Grid 12) := box30328_19_gram352_run0Rows.map Grid.ofRows
private theorem box30328_19_gram352_run0_eq : (box30328_19_gram351_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_19_gram352_run0 := by decide +kernel

private theorem box30328_19_gram352_run : box30328_19_gram351_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_19_gram352_run0 :=
  box30328_19_gram352_run0_eq

private def box30328_19_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram352_run0 0 0 0 7 (69766550867536) false).map Grid.toRows)
private def box30328_19_gram352_left : Option (Grid 12) := box30328_19_gram352_leftRows.map Grid.ofRows
private theorem box30328_19_gram352_left_eq : splitChild? row30328Orientation.signs box30328_19_gram352_run0 0 0 0 7 (69766550867536) false = box30328_19_gram352_left := by decide +kernel

private def box30328_19_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram352_run0 0 0 0 7 (69766550867536) true).map Grid.toRows)
private def box30328_19_gram352_right : Option (Grid 12) := box30328_19_gram352_rightRows.map Grid.ofRows
private theorem box30328_19_gram352_right_eq : splitChild? row30328Orientation.signs box30328_19_gram352_run0 0 0 0 7 (69766550867536) true = box30328_19_gram352_right := by decide +kernel

private def box30328_19_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram352_left.bind (run row30328Orientation.signs 3 0x706565707650))).map Grid.toRows)
private def box30328_19_gram353_run0 : Option (Grid 12) := box30328_19_gram353_run0Rows.map Grid.ofRows
private theorem box30328_19_gram353_run0_eq : (box30328_19_gram352_left.bind (run row30328Orientation.signs 3 0x706565707650)) = box30328_19_gram353_run0 := by decide +kernel

private theorem box30328_19_gram353_run : box30328_19_gram352_left.bind (run row30328Orientation.signs 3 0x706565707650) = box30328_19_gram353_run0 :=
  box30328_19_gram353_run0_eq

def box30328_19_gram353 : Tree 12 := .close 3 0x706565707650
private theorem box30328_19_gram353_checked : box30328_19_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram352_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram353_run (by decide +kernel)

private def box30328_19_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram352_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_19_gram354_run0 : Option (Grid 12) := box30328_19_gram354_run0Rows.map Grid.ofRows
private theorem box30328_19_gram354_run0_eq : (box30328_19_gram352_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_19_gram354_run0 := by decide +kernel

private theorem box30328_19_gram354_run : box30328_19_gram352_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_19_gram354_run0 :=
  box30328_19_gram354_run0_eq

private def box30328_19_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram354_run0 0 0 5 7 (-83486005438292) false).map Grid.toRows)
private def box30328_19_gram354_left : Option (Grid 12) := box30328_19_gram354_leftRows.map Grid.ofRows
private theorem box30328_19_gram354_left_eq : splitChild? row30328Orientation.signs box30328_19_gram354_run0 0 0 5 7 (-83486005438292) false = box30328_19_gram354_left := by decide +kernel

private def box30328_19_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram354_run0 0 0 5 7 (-83486005438292) true).map Grid.toRows)
private def box30328_19_gram354_right : Option (Grid 12) := box30328_19_gram354_rightRows.map Grid.ofRows
private theorem box30328_19_gram354_right_eq : splitChild? row30328Orientation.signs box30328_19_gram354_run0 0 0 5 7 (-83486005438292) true = box30328_19_gram354_right := by decide +kernel

private def box30328_19_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram354_left.bind (run row30328Orientation.signs 4 0x65b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_19_gram355_run0 : Option (Grid 12) := box30328_19_gram355_run0Rows.map Grid.ofRows
private theorem box30328_19_gram355_run0_eq : (box30328_19_gram354_left.bind (run row30328Orientation.signs 4 0x65b7b2a6a6b5ba75)) = box30328_19_gram355_run0 := by decide +kernel

private theorem box30328_19_gram355_run : box30328_19_gram354_left.bind (run row30328Orientation.signs 4 0x65b7b2a6a6b5ba75) = box30328_19_gram355_run0 :=
  box30328_19_gram355_run0_eq

private def box30328_19_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram355_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram355_left : Option (Grid 12) := box30328_19_gram355_leftRows.map Grid.ofRows
private theorem box30328_19_gram355_left_eq : splitChild? row30328Orientation.signs box30328_19_gram355_run0 0 0 0 5 (138624396537688) false = box30328_19_gram355_left := by decide +kernel

private def box30328_19_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram355_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram355_right : Option (Grid 12) := box30328_19_gram355_rightRows.map Grid.ofRows
private theorem box30328_19_gram355_right_eq : splitChild? row30328Orientation.signs box30328_19_gram355_run0 0 0 0 5 (138624396537688) true = box30328_19_gram355_right := by decide +kernel

private def box30328_19_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram355_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_19_gram356_run0 : Option (Grid 12) := box30328_19_gram356_run0Rows.map Grid.ofRows
private theorem box30328_19_gram356_run0_eq : (box30328_19_gram355_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_19_gram356_run0 := by decide +kernel

private theorem box30328_19_gram356_run : box30328_19_gram355_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_19_gram356_run0 :=
  box30328_19_gram356_run0_eq

def box30328_19_gram356 : Tree 12 := .close 2 0x60756570
private theorem box30328_19_gram356_checked : box30328_19_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram356_run (by decide +kernel)

private def box30328_19_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram355_right.bind (run row30328Orientation.signs 23 0x70657562765265b072a06570b0a7b0526052a0516570ba60a120b2a672a6a076a6b5a06260526570b05260522150))).map Grid.toRows)
private def box30328_19_gram357_run0 : Option (Grid 12) := box30328_19_gram357_run0Rows.map Grid.ofRows
private theorem box30328_19_gram357_run0_eq : (box30328_19_gram355_right.bind (run row30328Orientation.signs 23 0x70657562765265b072a06570b0a7b0526052a0516570ba60a120b2a672a6a076a6b5a06260526570b05260522150)) = box30328_19_gram357_run0 := by decide +kernel

private theorem box30328_19_gram357_run : box30328_19_gram355_right.bind (run row30328Orientation.signs 23 0x70657562765265b072a06570b0a7b0526052a0516570ba60a120b2a672a6a076a6b5a06260526570b05260522150) = box30328_19_gram357_run0 :=
  box30328_19_gram357_run0_eq

def box30328_19_gram357 : Tree 12 := .close 23 0x70657562765265b072a06570b0a7b0526052a0516570ba60a120b2a672a6a076a6b5a06260526570b05260522150
private theorem box30328_19_gram357_checked : box30328_19_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram357_run (by decide +kernel)

def box30328_19_gram355 : Tree 12 := .split 4 0x65b7b2a6a6b5ba75 0 5 (138624396537688) box30328_19_gram356 box30328_19_gram357
private theorem box30328_19_gram355_checked : box30328_19_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram354_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram355_run box30328_19_gram355_left_eq box30328_19_gram355_right_eq box30328_19_gram356_checked box30328_19_gram357_checked

private def box30328_19_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram354_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_19_gram358_run0 : Option (Grid 12) := box30328_19_gram358_run0Rows.map Grid.ofRows
private theorem box30328_19_gram358_run0_eq : (box30328_19_gram354_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_19_gram358_run0 := by decide +kernel

private theorem box30328_19_gram358_run : box30328_19_gram354_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_19_gram358_run0 :=
  box30328_19_gram358_run0_eq

def box30328_19_gram358 : Tree 12 := .close 2 0x60756570
private theorem box30328_19_gram358_checked : box30328_19_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram358_run (by decide +kernel)

def box30328_19_gram354 : Tree 12 := .split 1 0xa073 5 7 (-83486005438292) box30328_19_gram355 box30328_19_gram358
private theorem box30328_19_gram354_checked : box30328_19_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram352_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram354_run box30328_19_gram354_left_eq box30328_19_gram354_right_eq box30328_19_gram355_checked box30328_19_gram358_checked

def box30328_19_gram352 : Tree 12 := .split 1 0x6052 0 7 (69766550867536) box30328_19_gram353 box30328_19_gram354
private theorem box30328_19_gram352_checked : box30328_19_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram351_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram352_run box30328_19_gram352_left_eq box30328_19_gram352_right_eq box30328_19_gram353_checked box30328_19_gram354_checked

private def box30328_19_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram351_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_19_gram359_run0 : Option (Grid 12) := box30328_19_gram359_run0Rows.map Grid.ofRows
private theorem box30328_19_gram359_run0_eq : (box30328_19_gram351_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_19_gram359_run0 := by decide +kernel

private theorem box30328_19_gram359_run : box30328_19_gram351_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_19_gram359_run0 :=
  box30328_19_gram359_run0_eq

private def box30328_19_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram359_run0 0 0 0 7 (69766550867536) false).map Grid.toRows)
private def box30328_19_gram359_left : Option (Grid 12) := box30328_19_gram359_leftRows.map Grid.ofRows
private theorem box30328_19_gram359_left_eq : splitChild? row30328Orientation.signs box30328_19_gram359_run0 0 0 0 7 (69766550867536) false = box30328_19_gram359_left := by decide +kernel

private def box30328_19_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram359_run0 0 0 0 7 (69766550867536) true).map Grid.toRows)
private def box30328_19_gram359_right : Option (Grid 12) := box30328_19_gram359_rightRows.map Grid.ofRows
private theorem box30328_19_gram359_right_eq : splitChild? row30328Orientation.signs box30328_19_gram359_run0 0 0 0 7 (69766550867536) true = box30328_19_gram359_right := by decide +kernel

private theorem box30328_19_gram360_run : box30328_19_gram359_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram359_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram359_left

private def box30328_19_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram359_left 0 0 5 7 (-83486005438292) false).map Grid.toRows)
private def box30328_19_gram360_left : Option (Grid 12) := box30328_19_gram360_leftRows.map Grid.ofRows
private theorem box30328_19_gram360_left_eq : splitChild? row30328Orientation.signs box30328_19_gram359_left 0 0 5 7 (-83486005438292) false = box30328_19_gram360_left := by decide +kernel

private def box30328_19_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram359_left 0 0 5 7 (-83486005438292) true).map Grid.toRows)
private def box30328_19_gram360_right : Option (Grid 12) := box30328_19_gram360_rightRows.map Grid.ofRows
private theorem box30328_19_gram360_right_eq : splitChild? row30328Orientation.signs box30328_19_gram359_left 0 0 5 7 (-83486005438292) true = box30328_19_gram360_right := by decide +kernel

private def box30328_19_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram360_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_19_gram361_run0 : Option (Grid 12) := box30328_19_gram361_run0Rows.map Grid.ofRows
private theorem box30328_19_gram361_run0_eq : (box30328_19_gram360_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75)) = box30328_19_gram361_run0 := by decide +kernel

private theorem box30328_19_gram361_run : box30328_19_gram360_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75) = box30328_19_gram361_run0 :=
  box30328_19_gram361_run0_eq

private def box30328_19_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram361_run0 0 0 0 5 (184529626984456) false).map Grid.toRows)
private def box30328_19_gram361_left : Option (Grid 12) := box30328_19_gram361_leftRows.map Grid.ofRows
private theorem box30328_19_gram361_left_eq : splitChild? row30328Orientation.signs box30328_19_gram361_run0 0 0 0 5 (184529626984456) false = box30328_19_gram361_left := by decide +kernel

private def box30328_19_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram361_run0 0 0 0 5 (184529626984456) true).map Grid.toRows)
private def box30328_19_gram361_right : Option (Grid 12) := box30328_19_gram361_rightRows.map Grid.ofRows
private theorem box30328_19_gram361_right_eq : splitChild? row30328Orientation.signs box30328_19_gram361_run0 0 0 0 5 (184529626984456) true = box30328_19_gram361_right := by decide +kernel

private def box30328_19_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram361_left.bind (run row30328Orientation.signs 9 0x7150712071a57265a1655062615265702150))).map Grid.toRows)
private def box30328_19_gram362_run0 : Option (Grid 12) := box30328_19_gram362_run0Rows.map Grid.ofRows
private theorem box30328_19_gram362_run0_eq : (box30328_19_gram361_left.bind (run row30328Orientation.signs 9 0x7150712071a57265a1655062615265702150)) = box30328_19_gram362_run0 := by decide +kernel

private theorem box30328_19_gram362_run : box30328_19_gram361_left.bind (run row30328Orientation.signs 9 0x7150712071a57265a1655062615265702150) = box30328_19_gram362_run0 :=
  box30328_19_gram362_run0_eq

def box30328_19_gram362 : Tree 12 := .close 9 0x7150712071a57265a1655062615265702150
private theorem box30328_19_gram362_checked : box30328_19_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram361_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram362_run (by decide +kernel)

private def box30328_19_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram361_right.bind (run row30328Orientation.signs 3 0x71a5a1522150))).map Grid.toRows)
private def box30328_19_gram363_run0 : Option (Grid 12) := box30328_19_gram363_run0Rows.map Grid.ofRows
private theorem box30328_19_gram363_run0_eq : (box30328_19_gram361_right.bind (run row30328Orientation.signs 3 0x71a5a1522150)) = box30328_19_gram363_run0 := by decide +kernel

private theorem box30328_19_gram363_run : box30328_19_gram361_right.bind (run row30328Orientation.signs 3 0x71a5a1522150) = box30328_19_gram363_run0 :=
  box30328_19_gram363_run0_eq

private def box30328_19_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram363_run0 0 0 0 7 (46813935644152) false).map Grid.toRows)
private def box30328_19_gram363_left : Option (Grid 12) := box30328_19_gram363_leftRows.map Grid.ofRows
private theorem box30328_19_gram363_left_eq : splitChild? row30328Orientation.signs box30328_19_gram363_run0 0 0 0 7 (46813935644152) false = box30328_19_gram363_left := by decide +kernel

private def box30328_19_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram363_run0 0 0 0 7 (46813935644152) true).map Grid.toRows)
private def box30328_19_gram363_right : Option (Grid 12) := box30328_19_gram363_rightRows.map Grid.ofRows
private theorem box30328_19_gram363_right_eq : splitChild? row30328Orientation.signs box30328_19_gram363_run0 0 0 0 7 (46813935644152) true = box30328_19_gram363_right := by decide +kernel

private def box30328_19_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram363_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120))).map Grid.toRows)
private def box30328_19_gram364_run0 : Option (Grid 12) := box30328_19_gram364_run0Rows.map Grid.ofRows
private theorem box30328_19_gram364_run0_eq : (box30328_19_gram363_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120)) = box30328_19_gram364_run0 := by decide +kernel

private theorem box30328_19_gram364_run : box30328_19_gram363_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120) = box30328_19_gram364_run0 :=
  box30328_19_gram364_run0_eq

def box30328_19_gram364 : Tree 12 := .close 6 0x506250216570217072507120
private theorem box30328_19_gram364_checked : box30328_19_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram363_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram364_run (by decide +kernel)

private theorem box30328_19_gram365_run : box30328_19_gram363_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram363_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram363_right

private def box30328_19_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram363_right 0 0 5 7 (-102972280814471) false).map Grid.toRows)
private def box30328_19_gram365_left : Option (Grid 12) := box30328_19_gram365_leftRows.map Grid.ofRows
private theorem box30328_19_gram365_left_eq : splitChild? row30328Orientation.signs box30328_19_gram363_right 0 0 5 7 (-102972280814471) false = box30328_19_gram365_left := by decide +kernel

private def box30328_19_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram363_right 0 0 5 7 (-102972280814471) true).map Grid.toRows)
private def box30328_19_gram365_right : Option (Grid 12) := box30328_19_gram365_rightRows.map Grid.ofRows
private theorem box30328_19_gram365_right_eq : splitChild? row30328Orientation.signs box30328_19_gram363_right 0 0 5 7 (-102972280814471) true = box30328_19_gram365_right := by decide +kernel

private def box30328_19_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram365_left.bind (run row30328Orientation.signs 32 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_19_gram366_run0 : Option (Grid 12) := box30328_19_gram366_run0Rows.map Grid.ofRows
private theorem box30328_19_gram366_run0_eq : (box30328_19_gram365_left.bind (run row30328Orientation.signs 32 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75)) = box30328_19_gram366_run0 := by decide +kernel

private def box30328_19_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram366_run0.bind (run row30328Orientation.signs 32 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271))).map Grid.toRows)
private def box30328_19_gram366_run32 : Option (Grid 12) := box30328_19_gram366_run32Rows.map Grid.ofRows
private theorem box30328_19_gram366_run32_eq : (box30328_19_gram366_run0.bind (run row30328Orientation.signs 32 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271)) = box30328_19_gram366_run32 := by decide +kernel

private def box30328_19_gram366_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram366_run32.bind (run row30328Orientation.signs 4 0x60b8b0a780b68675))).map Grid.toRows)
private def box30328_19_gram366_run64 : Option (Grid 12) := box30328_19_gram366_run64Rows.map Grid.ofRows
private theorem box30328_19_gram366_run64_eq : (box30328_19_gram366_run32.bind (run row30328Orientation.signs 4 0x60b8b0a780b68675)) = box30328_19_gram366_run64 := by decide +kernel

private theorem box30328_19_gram366_run : box30328_19_gram365_left.bind (run row30328Orientation.signs 68 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75) = box30328_19_gram366_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75 box30328_19_gram366_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271 box30328_19_gram366_run32_eq (box30328_19_gram366_run64_eq))

def box30328_19_gram366 : Tree 12 := .close 68 0x60b8b0a780b686756075b065807365725072875276526052a05182a072a06570a8b782b68675a1758765726580736572a0726052a05171b072a06570a175876565726072b052b271b071a05171b072a0a2b572b5a072a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75
private theorem box30328_19_gram366_checked : box30328_19_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram366_run (by decide +kernel)

private def box30328_19_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram365_right.bind (run row30328Orientation.signs 7 0x7150712072a6a6b5ba7550626570))).map Grid.toRows)
private def box30328_19_gram367_run0 : Option (Grid 12) := box30328_19_gram367_run0Rows.map Grid.ofRows
private theorem box30328_19_gram367_run0_eq : (box30328_19_gram365_right.bind (run row30328Orientation.signs 7 0x7150712072a6a6b5ba7550626570)) = box30328_19_gram367_run0 := by decide +kernel

private theorem box30328_19_gram367_run : box30328_19_gram365_right.bind (run row30328Orientation.signs 7 0x7150712072a6a6b5ba7550626570) = box30328_19_gram367_run0 :=
  box30328_19_gram367_run0_eq

def box30328_19_gram367 : Tree 12 := .close 7 0x7150712072a6a6b5ba7550626570
private theorem box30328_19_gram367_checked : box30328_19_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram365_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram367_run (by decide +kernel)

def box30328_19_gram365 : Tree 12 := .split 0 0x0 5 7 (-102972280814471) box30328_19_gram366 box30328_19_gram367
private theorem box30328_19_gram365_checked : box30328_19_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram363_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram365_run box30328_19_gram365_left_eq box30328_19_gram365_right_eq box30328_19_gram366_checked box30328_19_gram367_checked

def box30328_19_gram363 : Tree 12 := .split 3 0x71a5a1522150 0 7 (46813935644152) box30328_19_gram364 box30328_19_gram365
private theorem box30328_19_gram363_checked : box30328_19_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram361_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram363_run box30328_19_gram363_left_eq box30328_19_gram363_right_eq box30328_19_gram364_checked box30328_19_gram365_checked

def box30328_19_gram361 : Tree 12 := .split 7 0x72b5605265b7b2a672a6a6b5ba75 0 5 (184529626984456) box30328_19_gram362 box30328_19_gram363
private theorem box30328_19_gram361_checked : box30328_19_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram361_run box30328_19_gram361_left_eq box30328_19_gram361_right_eq box30328_19_gram362_checked box30328_19_gram363_checked

private def box30328_19_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram360_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_19_gram368_run0 : Option (Grid 12) := box30328_19_gram368_run0Rows.map Grid.ofRows
private theorem box30328_19_gram368_run0_eq : (box30328_19_gram360_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_19_gram368_run0 := by decide +kernel

private theorem box30328_19_gram368_run : box30328_19_gram360_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_19_gram368_run0 :=
  box30328_19_gram368_run0_eq

def box30328_19_gram368 : Tree 12 := .close 3 0x706550626570
private theorem box30328_19_gram368_checked : box30328_19_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram360_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram368_run (by decide +kernel)

def box30328_19_gram360 : Tree 12 := .split 0 0x0 5 7 (-83486005438292) box30328_19_gram361 box30328_19_gram368
private theorem box30328_19_gram360_checked : box30328_19_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram359_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram360_run box30328_19_gram360_left_eq box30328_19_gram360_right_eq box30328_19_gram361_checked box30328_19_gram368_checked

private def box30328_19_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram359_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_19_gram369_run0 : Option (Grid 12) := box30328_19_gram369_run0Rows.map Grid.ofRows
private theorem box30328_19_gram369_run0_eq : (box30328_19_gram359_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_19_gram369_run0 := by decide +kernel

private theorem box30328_19_gram369_run : box30328_19_gram359_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_19_gram369_run0 :=
  box30328_19_gram369_run0_eq

private def box30328_19_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram369_run0 0 0 5 7 (-83486005438292) false).map Grid.toRows)
private def box30328_19_gram369_left : Option (Grid 12) := box30328_19_gram369_leftRows.map Grid.ofRows
private theorem box30328_19_gram369_left_eq : splitChild? row30328Orientation.signs box30328_19_gram369_run0 0 0 5 7 (-83486005438292) false = box30328_19_gram369_left := by decide +kernel

private def box30328_19_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram369_run0 0 0 5 7 (-83486005438292) true).map Grid.toRows)
private def box30328_19_gram369_right : Option (Grid 12) := box30328_19_gram369_rightRows.map Grid.ofRows
private theorem box30328_19_gram369_right_eq : splitChild? row30328Orientation.signs box30328_19_gram369_run0 0 0 5 7 (-83486005438292) true = box30328_19_gram369_right := by decide +kernel

private def box30328_19_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram369_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_19_gram370_run0 : Option (Grid 12) := box30328_19_gram370_run0Rows.map Grid.ofRows
private theorem box30328_19_gram370_run0_eq : (box30328_19_gram369_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75)) = box30328_19_gram370_run0 := by decide +kernel

private theorem box30328_19_gram370_run : box30328_19_gram369_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75) = box30328_19_gram370_run0 :=
  box30328_19_gram370_run0_eq

private def box30328_19_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram370_run0 0 0 0 5 (184529626984456) false).map Grid.toRows)
private def box30328_19_gram370_left : Option (Grid 12) := box30328_19_gram370_leftRows.map Grid.ofRows
private theorem box30328_19_gram370_left_eq : splitChild? row30328Orientation.signs box30328_19_gram370_run0 0 0 0 5 (184529626984456) false = box30328_19_gram370_left := by decide +kernel

private def box30328_19_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram370_run0 0 0 0 5 (184529626984456) true).map Grid.toRows)
private def box30328_19_gram370_right : Option (Grid 12) := box30328_19_gram370_rightRows.map Grid.ofRows
private theorem box30328_19_gram370_right_eq : splitChild? row30328Orientation.signs box30328_19_gram370_run0 0 0 0 5 (184529626984456) true = box30328_19_gram370_right := by decide +kernel

private def box30328_19_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram370_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_19_gram371_run0 : Option (Grid 12) := box30328_19_gram371_run0Rows.map Grid.ofRows
private theorem box30328_19_gram371_run0_eq : (box30328_19_gram370_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_19_gram371_run0 := by decide +kernel

private theorem box30328_19_gram371_run : box30328_19_gram370_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_19_gram371_run0 :=
  box30328_19_gram371_run0_eq

private def box30328_19_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram371_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram371_left : Option (Grid 12) := box30328_19_gram371_leftRows.map Grid.ofRows
private theorem box30328_19_gram371_left_eq : splitChild? row30328Orientation.signs box30328_19_gram371_run0 0 0 0 7 (92719166090920) false = box30328_19_gram371_left := by decide +kernel

private def box30328_19_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram371_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram371_right : Option (Grid 12) := box30328_19_gram371_rightRows.map Grid.ofRows
private theorem box30328_19_gram371_right_eq : splitChild? row30328Orientation.signs box30328_19_gram371_run0 0 0 0 7 (92719166090920) true = box30328_19_gram371_right := by decide +kernel

private def box30328_19_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram371_left.bind (run row30328Orientation.signs 21 0x873080b686758765b06580736572765272a06570b0a7876572656052a0516520a120a076a6b560526570))).map Grid.toRows)
private def box30328_19_gram372_run0 : Option (Grid 12) := box30328_19_gram372_run0Rows.map Grid.ofRows
private theorem box30328_19_gram372_run0_eq : (box30328_19_gram371_left.bind (run row30328Orientation.signs 21 0x873080b686758765b06580736572765272a06570b0a7876572656052a0516520a120a076a6b560526570)) = box30328_19_gram372_run0 := by decide +kernel

private theorem box30328_19_gram372_run : box30328_19_gram371_left.bind (run row30328Orientation.signs 21 0x873080b686758765b06580736572765272a06570b0a7876572656052a0516520a120a076a6b560526570) = box30328_19_gram372_run0 :=
  box30328_19_gram372_run0_eq

def box30328_19_gram372 : Tree 12 := .close 21 0x873080b686758765b06580736572765272a06570b0a7876572656052a0516520a120a076a6b560526570
private theorem box30328_19_gram372_checked : box30328_19_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram371_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram372_run (by decide +kernel)

private def box30328_19_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram371_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073))).map Grid.toRows)
private def box30328_19_gram373_run0 : Option (Grid 12) := box30328_19_gram373_run0Rows.map Grid.ofRows
private theorem box30328_19_gram373_run0_eq : (box30328_19_gram371_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073)) = box30328_19_gram373_run0 := by decide +kernel

private theorem box30328_19_gram373_run : box30328_19_gram371_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073) = box30328_19_gram373_run0 :=
  box30328_19_gram373_run0_eq

private def box30328_19_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram373_run0 0 0 5 7 (-102972280814471) false).map Grid.toRows)
private def box30328_19_gram373_left : Option (Grid 12) := box30328_19_gram373_leftRows.map Grid.ofRows
private theorem box30328_19_gram373_left_eq : splitChild? row30328Orientation.signs box30328_19_gram373_run0 0 0 5 7 (-102972280814471) false = box30328_19_gram373_left := by decide +kernel

private def box30328_19_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram373_run0 0 0 5 7 (-102972280814471) true).map Grid.toRows)
private def box30328_19_gram373_right : Option (Grid 12) := box30328_19_gram373_rightRows.map Grid.ofRows
private theorem box30328_19_gram373_right_eq : splitChild? row30328Orientation.signs box30328_19_gram373_run0 0 0 5 7 (-102972280814471) true = box30328_19_gram373_right := by decide +kernel

private def box30328_19_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram373_left.bind (run row30328Orientation.signs 32 0x856386538572873282a063703270536072607630652063b853b782b6b37686736073a07263b8a8b7b376a2b572b586756370873063728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_19_gram374_run0 : Option (Grid 12) := box30328_19_gram374_run0Rows.map Grid.ofRows
private theorem box30328_19_gram374_run0_eq : (box30328_19_gram373_left.bind (run row30328Orientation.signs 32 0x856386538572873282a063703270536072607630652063b853b782b6b37686736073a07263b8a8b7b376a2b572b586756370873063728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675)) = box30328_19_gram374_run0 := by decide +kernel

private def box30328_19_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram374_run0.bind (run row30328Orientation.signs 11 0x856386538572873282a0637032705360726076306520))).map Grid.toRows)
private def box30328_19_gram374_run32 : Option (Grid 12) := box30328_19_gram374_run32Rows.map Grid.ofRows
private theorem box30328_19_gram374_run32_eq : (box30328_19_gram374_run0.bind (run row30328Orientation.signs 11 0x856386538572873282a0637032705360726076306520)) = box30328_19_gram374_run32 := by decide +kernel

private theorem box30328_19_gram374_run : box30328_19_gram373_left.bind (run row30328Orientation.signs 43 0x856386538572873282a063703270536072607630652063b853b782b6b37686736073a07263b8a8b7b376a2b572b586756370873063728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675) = box30328_19_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x856386538572873282a063703270536072607630652063b853b782b6b37686736073a07263b8a8b7b376a2b572b586756370873063728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675 box30328_19_gram374_run0_eq (box30328_19_gram374_run32_eq)

def box30328_19_gram374 : Tree 12 := .close 43 0x856386538572873282a063703270536072607630652063b853b782b6b37686736073a07263b8a8b7b376a2b572b586756370873063728052605282a0a8b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675
private theorem box30328_19_gram374_checked : box30328_19_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram373_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram374_run (by decide +kernel)

private def box30328_19_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram373_right.bind (run row30328Orientation.signs 15 0x60b8b0a780b6a076a6b586758073b0526052657065b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_19_gram375_run0 : Option (Grid 12) := box30328_19_gram375_run0Rows.map Grid.ofRows
private theorem box30328_19_gram375_run0_eq : (box30328_19_gram373_right.bind (run row30328Orientation.signs 15 0x60b8b0a780b6a076a6b586758073b0526052657065b765a7b2a687b5ba75)) = box30328_19_gram375_run0 := by decide +kernel

private theorem box30328_19_gram375_run : box30328_19_gram373_right.bind (run row30328Orientation.signs 15 0x60b8b0a780b6a076a6b586758073b0526052657065b765a7b2a687b5ba75) = box30328_19_gram375_run0 :=
  box30328_19_gram375_run0_eq

def box30328_19_gram375 : Tree 12 := .close 15 0x60b8b0a780b6a076a6b586758073b0526052657065b765a7b2a687b5ba75
private theorem box30328_19_gram375_checked : box30328_19_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram373_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram375_run (by decide +kernel)

def box30328_19_gram373 : Tree 12 := .split 6 0x8230327072a0b0a7a0738073 5 7 (-102972280814471) box30328_19_gram374 box30328_19_gram375
private theorem box30328_19_gram373_checked : box30328_19_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram371_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram373_run box30328_19_gram373_left_eq box30328_19_gram373_right_eq box30328_19_gram374_checked box30328_19_gram375_checked

def box30328_19_gram371 : Tree 12 := .split 3 0xb05260522150 0 7 (92719166090920) box30328_19_gram372 box30328_19_gram373
private theorem box30328_19_gram371_checked : box30328_19_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram370_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram371_run box30328_19_gram371_left_eq box30328_19_gram371_right_eq box30328_19_gram372_checked box30328_19_gram373_checked

private def box30328_19_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram370_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_19_gram376_run0 : Option (Grid 12) := box30328_19_gram376_run0Rows.map Grid.ofRows
private theorem box30328_19_gram376_run0_eq : (box30328_19_gram370_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_19_gram376_run0 := by decide +kernel

private theorem box30328_19_gram376_run : box30328_19_gram370_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_19_gram376_run0 :=
  box30328_19_gram376_run0_eq

private def box30328_19_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram376_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram376_left : Option (Grid 12) := box30328_19_gram376_leftRows.map Grid.ofRows
private theorem box30328_19_gram376_left_eq : splitChild? row30328Orientation.signs box30328_19_gram376_run0 0 0 0 7 (92719166090920) false = box30328_19_gram376_left := by decide +kernel

private def box30328_19_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram376_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram376_right : Option (Grid 12) := box30328_19_gram376_rightRows.map Grid.ofRows
private theorem box30328_19_gram376_right_eq : splitChild? row30328Orientation.signs box30328_19_gram376_run0 0 0 0 7 (92719166090920) true = box30328_19_gram376_right := by decide +kernel

private theorem box30328_19_gram377_run : box30328_19_gram376_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram376_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram376_left

private def box30328_19_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram376_left 0 0 5 7 (-102972280814471) false).map Grid.toRows)
private def box30328_19_gram377_left : Option (Grid 12) := box30328_19_gram377_leftRows.map Grid.ofRows
private theorem box30328_19_gram377_left_eq : splitChild? row30328Orientation.signs box30328_19_gram376_left 0 0 5 7 (-102972280814471) false = box30328_19_gram377_left := by decide +kernel

private def box30328_19_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram376_left 0 0 5 7 (-102972280814471) true).map Grid.toRows)
private def box30328_19_gram377_right : Option (Grid 12) := box30328_19_gram377_rightRows.map Grid.ofRows
private theorem box30328_19_gram377_right_eq : splitChild? row30328Orientation.signs box30328_19_gram376_left 0 0 5 7 (-102972280814471) true = box30328_19_gram377_right := by decide +kernel

private def box30328_19_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram377_left.bind (run row30328Orientation.signs 7 0xb1a5a152a2b565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_19_gram378_run0 : Option (Grid 12) := box30328_19_gram378_run0Rows.map Grid.ofRows
private theorem box30328_19_gram378_run0_eq : (box30328_19_gram377_left.bind (run row30328Orientation.signs 7 0xb1a5a152a2b565b7b3a7b2a6ba75)) = box30328_19_gram378_run0 := by decide +kernel

private theorem box30328_19_gram378_run : box30328_19_gram377_left.bind (run row30328Orientation.signs 7 0xb1a5a152a2b565b7b3a7b2a6ba75) = box30328_19_gram378_run0 :=
  box30328_19_gram378_run0_eq

private def box30328_19_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram378_run0 0 0 0 5 (196005934596148) false).map Grid.toRows)
private def box30328_19_gram378_left : Option (Grid 12) := box30328_19_gram378_leftRows.map Grid.ofRows
private theorem box30328_19_gram378_left_eq : splitChild? row30328Orientation.signs box30328_19_gram378_run0 0 0 0 5 (196005934596148) false = box30328_19_gram378_left := by decide +kernel

private def box30328_19_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram378_run0 0 0 0 5 (196005934596148) true).map Grid.toRows)
private def box30328_19_gram378_right : Option (Grid 12) := box30328_19_gram378_rightRows.map Grid.ofRows
private theorem box30328_19_gram378_right_eq : splitChild? row30328Orientation.signs box30328_19_gram378_run0 0 0 0 5 (196005934596148) true = box30328_19_gram378_right := by decide +kernel

private def box30328_19_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram378_left.bind (run row30328Orientation.signs 32 0x6075708360838673807365826072805282a072a0a870876087308630763063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071327071207210a2b572b5b1a571a5a152b052b251a0512150))).map Grid.toRows)
private def box30328_19_gram379_run0 : Option (Grid 12) := box30328_19_gram379_run0Rows.map Grid.ofRows
private theorem box30328_19_gram379_run0_eq : (box30328_19_gram378_left.bind (run row30328Orientation.signs 32 0x6075708360838673807365826072805282a072a0a870876087308630763063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071327071207210a2b572b5b1a571a5a152b052b251a0512150)) = box30328_19_gram379_run0 := by decide +kernel

private def box30328_19_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram379_run0.bind (run row30328Orientation.signs 16 0x6075708360838673807365826072805282a072a0a870876087308630763063b8))).map Grid.toRows)
private def box30328_19_gram379_run32 : Option (Grid 12) := box30328_19_gram379_run32Rows.map Grid.ofRows
private theorem box30328_19_gram379_run32_eq : (box30328_19_gram379_run0.bind (run row30328Orientation.signs 16 0x6075708360838673807365826072805282a072a0a870876087308630763063b8)) = box30328_19_gram379_run32 := by decide +kernel

private theorem box30328_19_gram379_run : box30328_19_gram378_left.bind (run row30328Orientation.signs 48 0x6075708360838673807365826072805282a072a0a870876087308630763063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071327071207210a2b572b5b1a571a5a152b052b251a0512150) = box30328_19_gram379_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x6075708360838673807365826072805282a072a0a870876087308630763063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071327071207210a2b572b5b1a571a5a152b052b251a0512150 box30328_19_gram379_run0_eq (box30328_19_gram379_run32_eq)

def box30328_19_gram379 : Tree 12 := .close 48 0x6075708360838673807365826072805282a072a0a870876087308630763063b8807380a2a05182a06370b310a8b782b68675a17587658073657263723172a0726072b052b271b071327071207210a2b572b5b1a571a5a152b052b251a0512150
private theorem box30328_19_gram379_checked : box30328_19_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram378_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram379_run (by decide +kernel)

private def box30328_19_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram378_right.bind (run row30328Orientation.signs 32 0x807380a2a8b782b686758765873065206073805282a063b8a8b782b6b37686738073637063b8b376867587656052a051637065206372a152a0526052327065207210a2b572b571a5a1526052b25121506520))).map Grid.toRows)
private def box30328_19_gram380_run0 : Option (Grid 12) := box30328_19_gram380_run0Rows.map Grid.ofRows
private theorem box30328_19_gram380_run0_eq : (box30328_19_gram378_right.bind (run row30328Orientation.signs 32 0x807380a2a8b782b686758765873065206073805282a063b8a8b782b6b37686738073637063b8b376867587656052a051637065206372a152a0526052327065207210a2b572b571a5a1526052b25121506520)) = box30328_19_gram380_run0 := by decide +kernel

private def box30328_19_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram380_run0.bind (run row30328Orientation.signs 9 0x807380a2a8b782b686758765873065206073))).map Grid.toRows)
private def box30328_19_gram380_run32 : Option (Grid 12) := box30328_19_gram380_run32Rows.map Grid.ofRows
private theorem box30328_19_gram380_run32_eq : (box30328_19_gram380_run0.bind (run row30328Orientation.signs 9 0x807380a2a8b782b686758765873065206073)) = box30328_19_gram380_run32 := by decide +kernel

private theorem box30328_19_gram380_run : box30328_19_gram378_right.bind (run row30328Orientation.signs 41 0x807380a2a8b782b686758765873065206073805282a063b8a8b782b6b37686738073637063b8b376867587656052a051637065206372a152a0526052327065207210a2b572b571a5a1526052b25121506520) = box30328_19_gram380_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x807380a2a8b782b686758765873065206073805282a063b8a8b782b6b37686738073637063b8b376867587656052a051637065206372a152a0526052327065207210a2b572b571a5a1526052b25121506520 box30328_19_gram380_run0_eq (box30328_19_gram380_run32_eq)

def box30328_19_gram380 : Tree 12 := .close 41 0x807380a2a8b782b686758765873065206073805282a063b8a8b782b6b37686738073637063b8b376867587656052a051637065206372a152a0526052327065207210a2b572b571a5a1526052b25121506520
private theorem box30328_19_gram380_checked : box30328_19_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram378_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram380_run (by decide +kernel)

def box30328_19_gram378 : Tree 12 := .split 7 0xb1a5a152a2b565b7b3a7b2a6ba75 0 5 (196005934596148) box30328_19_gram379 box30328_19_gram380
private theorem box30328_19_gram378_checked : box30328_19_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram377_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram378_run box30328_19_gram378_left_eq box30328_19_gram378_right_eq box30328_19_gram379_checked box30328_19_gram380_checked

private def box30328_19_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram377_right.bind (run row30328Orientation.signs 32 0x76808760873060b8b0868073b0528052605282a08670876087306520a8b782b6b2a6a076a6b58675876580738052605282a065706520a8b782b6a076a6b5a2b5867587658073605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_19_gram381_run0 : Option (Grid 12) := box30328_19_gram381_run0Rows.map Grid.ofRows
private theorem box30328_19_gram381_run0_eq : (box30328_19_gram377_right.bind (run row30328Orientation.signs 32 0x76808760873060b8b0868073b0528052605282a08670876087306520a8b782b6b2a6a076a6b58675876580738052605282a065706520a8b782b6a076a6b5a2b5867587658073605265b765a7b2a687b5ba75)) = box30328_19_gram381_run0 := by decide +kernel

private def box30328_19_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram381_run0.bind (run row30328Orientation.signs 9 0x76808760873060b8b0868073b05280526052))).map Grid.toRows)
private def box30328_19_gram381_run32 : Option (Grid 12) := box30328_19_gram381_run32Rows.map Grid.ofRows
private theorem box30328_19_gram381_run32_eq : (box30328_19_gram381_run0.bind (run row30328Orientation.signs 9 0x76808760873060b8b0868073b05280526052)) = box30328_19_gram381_run32 := by decide +kernel

private theorem box30328_19_gram381_run : box30328_19_gram377_right.bind (run row30328Orientation.signs 41 0x76808760873060b8b0868073b0528052605282a08670876087306520a8b782b6b2a6a076a6b58675876580738052605282a065706520a8b782b6a076a6b5a2b5867587658073605265b765a7b2a687b5ba75) = box30328_19_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x76808760873060b8b0868073b0528052605282a08670876087306520a8b782b6b2a6a076a6b58675876580738052605282a065706520a8b782b6a076a6b5a2b5867587658073605265b765a7b2a687b5ba75 box30328_19_gram381_run0_eq (box30328_19_gram381_run32_eq)

def box30328_19_gram381 : Tree 12 := .close 41 0x76808760873060b8b0868073b0528052605282a08670876087306520a8b782b6b2a6a076a6b58675876580738052605282a065706520a8b782b6a076a6b5a2b5867587658073605265b765a7b2a687b5ba75
private theorem box30328_19_gram381_checked : box30328_19_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram377_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram381_run (by decide +kernel)

def box30328_19_gram377 : Tree 12 := .split 0 0x0 5 7 (-102972280814471) box30328_19_gram378 box30328_19_gram381
private theorem box30328_19_gram377_checked : box30328_19_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram376_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram377_run box30328_19_gram377_left_eq box30328_19_gram377_right_eq box30328_19_gram378_checked box30328_19_gram381_checked

private def box30328_19_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram376_right.bind (run row30328Orientation.signs 5 0x8230327072a0a0738073))).map Grid.toRows)
private def box30328_19_gram382_run0 : Option (Grid 12) := box30328_19_gram382_run0Rows.map Grid.ofRows
private theorem box30328_19_gram382_run0_eq : (box30328_19_gram376_right.bind (run row30328Orientation.signs 5 0x8230327072a0a0738073)) = box30328_19_gram382_run0 := by decide +kernel

private theorem box30328_19_gram382_run : box30328_19_gram376_right.bind (run row30328Orientation.signs 5 0x8230327072a0a0738073) = box30328_19_gram382_run0 :=
  box30328_19_gram382_run0_eq

private def box30328_19_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram382_run0 0 0 5 7 (-102972280814471) false).map Grid.toRows)
private def box30328_19_gram382_left : Option (Grid 12) := box30328_19_gram382_leftRows.map Grid.ofRows
private theorem box30328_19_gram382_left_eq : splitChild? row30328Orientation.signs box30328_19_gram382_run0 0 0 5 7 (-102972280814471) false = box30328_19_gram382_left := by decide +kernel

private def box30328_19_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram382_run0 0 0 5 7 (-102972280814471) true).map Grid.toRows)
private def box30328_19_gram382_right : Option (Grid 12) := box30328_19_gram382_rightRows.map Grid.ofRows
private theorem box30328_19_gram382_right_eq : splitChild? row30328Orientation.signs box30328_19_gram382_run0 0 0 5 7 (-102972280814471) true = box30328_19_gram382_right := by decide +kernel

private def box30328_19_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram382_left.bind (run row30328Orientation.signs 32 0x7630632032a8a8b7a3b782b6b376a2b586758765b265607360526370652063b8b37686736073605263b8b376867563a263706520a2b56372605265b7b3a772b5ba75))).map Grid.toRows)
private def box30328_19_gram383_run0 : Option (Grid 12) := box30328_19_gram383_run0Rows.map Grid.ofRows
private theorem box30328_19_gram383_run0_eq : (box30328_19_gram382_left.bind (run row30328Orientation.signs 32 0x7630632032a8a8b7a3b782b6b376a2b586758765b265607360526370652063b8b37686736073605263b8b376867563a263706520a2b56372605265b7b3a772b5ba75)) = box30328_19_gram383_run0 := by decide +kernel

private def box30328_19_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram383_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_19_gram383_run32 : Option (Grid 12) := box30328_19_gram383_run32Rows.map Grid.ofRows
private theorem box30328_19_gram383_run32_eq : (box30328_19_gram383_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_19_gram383_run32 := by decide +kernel

private theorem box30328_19_gram383_run : box30328_19_gram382_left.bind (run row30328Orientation.signs 33 0x7630632032a8a8b7a3b782b6b376a2b586758765b265607360526370652063b8b37686736073605263b8b376867563a263706520a2b56372605265b7b3a772b5ba75) = box30328_19_gram383_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7630632032a8a8b7a3b782b6b376a2b586758765b265607360526370652063b8b37686736073605263b8b376867563a263706520a2b56372605265b7b3a772b5ba75 box30328_19_gram383_run0_eq (box30328_19_gram383_run32_eq)

def box30328_19_gram383 : Tree 12 := .close 33 0x7630632032a8a8b7a3b782b6b376a2b586758765b265607360526370652063b8b37686736073605263b8b376867563a263706520a2b56372605265b7b3a772b5ba75
private theorem box30328_19_gram383_checked : box30328_19_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram382_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram383_run (by decide +kernel)

private def box30328_19_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram382_right.bind (run row30328Orientation.signs 24 0x8073805282a0a86087608730a8b782b68675876580738052605282a0a8b765b765a7a8b682b6b2a687b5a6b5ba758675))).map Grid.toRows)
private def box30328_19_gram384_run0 : Option (Grid 12) := box30328_19_gram384_run0Rows.map Grid.ofRows
private theorem box30328_19_gram384_run0_eq : (box30328_19_gram382_right.bind (run row30328Orientation.signs 24 0x8073805282a0a86087608730a8b782b68675876580738052605282a0a8b765b765a7a8b682b6b2a687b5a6b5ba758675)) = box30328_19_gram384_run0 := by decide +kernel

private theorem box30328_19_gram384_run : box30328_19_gram382_right.bind (run row30328Orientation.signs 24 0x8073805282a0a86087608730a8b782b68675876580738052605282a0a8b765b765a7a8b682b6b2a687b5a6b5ba758675) = box30328_19_gram384_run0 :=
  box30328_19_gram384_run0_eq

def box30328_19_gram384 : Tree 12 := .close 24 0x8073805282a0a86087608730a8b782b68675876580738052605282a0a8b765b765a7a8b682b6b2a687b5a6b5ba758675
private theorem box30328_19_gram384_checked : box30328_19_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram382_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram384_run (by decide +kernel)

def box30328_19_gram382 : Tree 12 := .split 5 0x8230327072a0a0738073 5 7 (-102972280814471) box30328_19_gram383 box30328_19_gram384
private theorem box30328_19_gram382_checked : box30328_19_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram376_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram382_run box30328_19_gram382_left_eq box30328_19_gram382_right_eq box30328_19_gram383_checked box30328_19_gram384_checked

def box30328_19_gram376 : Tree 12 := .split 2 0xa0522150 0 7 (92719166090920) box30328_19_gram377 box30328_19_gram382
private theorem box30328_19_gram376_checked : box30328_19_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram370_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram376_run box30328_19_gram376_left_eq box30328_19_gram376_right_eq box30328_19_gram377_checked box30328_19_gram382_checked

def box30328_19_gram370 : Tree 12 := .split 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75 0 5 (184529626984456) box30328_19_gram371 box30328_19_gram376
private theorem box30328_19_gram370_checked : box30328_19_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram369_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram370_run box30328_19_gram370_left_eq box30328_19_gram370_right_eq box30328_19_gram371_checked box30328_19_gram376_checked

private def box30328_19_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram369_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_19_gram385_run0 : Option (Grid 12) := box30328_19_gram385_run0Rows.map Grid.ofRows
private theorem box30328_19_gram385_run0_eq : (box30328_19_gram369_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_19_gram385_run0 := by decide +kernel

private theorem box30328_19_gram385_run : box30328_19_gram369_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_19_gram385_run0 :=
  box30328_19_gram385_run0_eq

def box30328_19_gram385 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_19_gram385_checked : box30328_19_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram369_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram385_run (by decide +kernel)

def box30328_19_gram369 : Tree 12 := .split 1 0xa073 5 7 (-83486005438292) box30328_19_gram370 box30328_19_gram385
private theorem box30328_19_gram369_checked : box30328_19_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram359_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram369_run box30328_19_gram369_left_eq box30328_19_gram369_right_eq box30328_19_gram370_checked box30328_19_gram385_checked

def box30328_19_gram359 : Tree 12 := .split 2 0xa0526052 0 7 (69766550867536) box30328_19_gram360 box30328_19_gram369
private theorem box30328_19_gram359_checked : box30328_19_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram351_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram359_run box30328_19_gram359_left_eq box30328_19_gram359_right_eq box30328_19_gram360_checked box30328_19_gram369_checked

def box30328_19_gram351 : Tree 12 := .split 3 0x75a665b765a7 0 5 (161577011761072) box30328_19_gram352 box30328_19_gram359
theorem box30328_19_gram351_checked : box30328_19_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram351_run box30328_19_gram351_left_eq box30328_19_gram351_right_eq box30328_19_gram352_checked box30328_19_gram359_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
