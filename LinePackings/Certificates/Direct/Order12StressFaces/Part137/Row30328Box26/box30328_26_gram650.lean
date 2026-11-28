module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram584_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_26_gram650_run0 : Option (Grid 12) := box30328_26_gram650_run0Rows.map Grid.ofRows
private theorem box30328_26_gram650_run0_eq : (box30328_26_gram584_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_26_gram650_run0 := by decide +kernel

private theorem box30328_26_gram650_run : box30328_26_gram584_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_26_gram650_run0 :=
  box30328_26_gram650_run0_eq

private def box30328_26_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram650_run0 0 0 0 5 (163502023937161) false).map Grid.toRows)
private def box30328_26_gram650_left : Option (Grid 12) := box30328_26_gram650_leftRows.map Grid.ofRows
private theorem box30328_26_gram650_left_eq : splitChild? row30328Orientation.signs box30328_26_gram650_run0 0 0 0 5 (163502023937161) false = box30328_26_gram650_left := by decide +kernel

private def box30328_26_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram650_run0 0 0 0 5 (163502023937161) true).map Grid.toRows)
private def box30328_26_gram650_right : Option (Grid 12) := box30328_26_gram650_rightRows.map Grid.ofRows
private theorem box30328_26_gram650_right_eq : splitChild? row30328Orientation.signs box30328_26_gram650_run0 0 0 0 5 (163502023937161) true = box30328_26_gram650_right := by decide +kernel

private theorem box30328_26_gram651_run : box30328_26_gram650_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram650_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram650_left

private def box30328_26_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram650_left 0 0 0 7 (163502023937161) false).map Grid.toRows)
private def box30328_26_gram651_left : Option (Grid 12) := box30328_26_gram651_leftRows.map Grid.ofRows
private theorem box30328_26_gram651_left_eq : splitChild? row30328Orientation.signs box30328_26_gram650_left 0 0 0 7 (163502023937161) false = box30328_26_gram651_left := by decide +kernel

private def box30328_26_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram650_left 0 0 0 7 (163502023937161) true).map Grid.toRows)
private def box30328_26_gram651_right : Option (Grid 12) := box30328_26_gram651_rightRows.map Grid.ofRows
private theorem box30328_26_gram651_right_eq : splitChild? row30328Orientation.signs box30328_26_gram650_left 0 0 0 7 (163502023937161) true = box30328_26_gram651_right := by decide +kernel

private theorem box30328_26_gram652_run : box30328_26_gram651_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram651_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram651_left

private def box30328_26_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram651_left 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram652_left : Option (Grid 12) := box30328_26_gram652_leftRows.map Grid.ofRows
private theorem box30328_26_gram652_left_eq : splitChild? row30328Orientation.signs box30328_26_gram651_left 0 0 5 7 (-89617450408747) false = box30328_26_gram652_left := by decide +kernel

private def box30328_26_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram651_left 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram652_right : Option (Grid 12) := box30328_26_gram652_rightRows.map Grid.ofRows
private theorem box30328_26_gram652_right_eq : splitChild? row30328Orientation.signs box30328_26_gram651_left 0 0 5 7 (-89617450408747) true = box30328_26_gram652_right := by decide +kernel

private def box30328_26_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram652_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_26_gram653_run0 : Option (Grid 12) := box30328_26_gram653_run0Rows.map Grid.ofRows
private theorem box30328_26_gram653_run0_eq : (box30328_26_gram652_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75)) = box30328_26_gram653_run0 := by decide +kernel

private theorem box30328_26_gram653_run : box30328_26_gram652_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75) = box30328_26_gram653_run0 :=
  box30328_26_gram653_run0_eq

private def box30328_26_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram653_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram653_left : Option (Grid 12) := box30328_26_gram653_leftRows.map Grid.ofRows
private theorem box30328_26_gram653_left_eq : splitChild? row30328Orientation.signs box30328_26_gram653_run0 0 0 0 5 (140865401964689) false = box30328_26_gram653_left := by decide +kernel

private def box30328_26_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram653_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram653_right : Option (Grid 12) := box30328_26_gram653_rightRows.map Grid.ofRows
private theorem box30328_26_gram653_right_eq : splitChild? row30328Orientation.signs box30328_26_gram653_run0 0 0 0 5 (140865401964689) true = box30328_26_gram653_right := by decide +kernel

private def box30328_26_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram653_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_26_gram654_run0 : Option (Grid 12) := box30328_26_gram654_run0Rows.map Grid.ofRows
private theorem box30328_26_gram654_run0_eq : (box30328_26_gram653_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_26_gram654_run0 := by decide +kernel

private theorem box30328_26_gram654_run : box30328_26_gram653_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_26_gram654_run0 :=
  box30328_26_gram654_run0_eq

private def box30328_26_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram654_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram654_left : Option (Grid 12) := box30328_26_gram654_leftRows.map Grid.ofRows
private theorem box30328_26_gram654_left_eq : splitChild? row30328Orientation.signs box30328_26_gram654_run0 0 0 0 7 (140865401964689) false = box30328_26_gram654_left := by decide +kernel

private def box30328_26_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram654_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram654_right : Option (Grid 12) := box30328_26_gram654_rightRows.map Grid.ofRows
private theorem box30328_26_gram654_right_eq : splitChild? row30328Orientation.signs box30328_26_gram654_run0 0 0 0 7 (140865401964689) true = box30328_26_gram654_right := by decide +kernel

private def box30328_26_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram654_left.bind (run row30328Orientation.signs 15 0x763063b8b3878675605287308052658782b6867587308052825082303270))).map Grid.toRows)
private def box30328_26_gram655_run0 : Option (Grid 12) := box30328_26_gram655_run0Rows.map Grid.ofRows
private theorem box30328_26_gram655_run0_eq : (box30328_26_gram654_left.bind (run row30328Orientation.signs 15 0x763063b8b3878675605287308052658782b6867587308052825082303270)) = box30328_26_gram655_run0 := by decide +kernel

private theorem box30328_26_gram655_run : box30328_26_gram654_left.bind (run row30328Orientation.signs 15 0x763063b8b3878675605287308052658782b6867587308052825082303270) = box30328_26_gram655_run0 :=
  box30328_26_gram655_run0_eq

def box30328_26_gram655 : Tree 12 := .close 15 0x763063b8b3878675605287308052658782b6867587308052825082303270
private theorem box30328_26_gram655_checked : box30328_26_gram655.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram654_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram655_run (by decide +kernel)

private def box30328_26_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram654_right.bind (run row30328Orientation.signs 25 0x763063b860b8b38786a0a870a8308730a3726072b0528052a8b08250b0a782b6b2a672a68273a0738073a672a07232707230))).map Grid.toRows)
private def box30328_26_gram656_run0 : Option (Grid 12) := box30328_26_gram656_run0Rows.map Grid.ofRows
private theorem box30328_26_gram656_run0_eq : (box30328_26_gram654_right.bind (run row30328Orientation.signs 25 0x763063b860b8b38786a0a870a8308730a3726072b0528052a8b08250b0a782b6b2a672a68273a0738073a672a07232707230)) = box30328_26_gram656_run0 := by decide +kernel

private theorem box30328_26_gram656_run : box30328_26_gram654_right.bind (run row30328Orientation.signs 25 0x763063b860b8b38786a0a870a8308730a3726072b0528052a8b08250b0a782b6b2a672a68273a0738073a672a07232707230) = box30328_26_gram656_run0 :=
  box30328_26_gram656_run0_eq

def box30328_26_gram656 : Tree 12 := .close 25 0x763063b860b8b38786a0a870a8308730a3726072b0528052a8b08250b0a782b6b2a672a68273a0738073a672a07232707230
private theorem box30328_26_gram656_checked : box30328_26_gram656.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram654_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram656_run (by decide +kernel)

def box30328_26_gram654 : Tree 12 := .split 2 0x82b68650 0 7 (140865401964689) box30328_26_gram655 box30328_26_gram656
private theorem box30328_26_gram654_checked : box30328_26_gram654.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram653_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram654_run box30328_26_gram654_left_eq box30328_26_gram654_right_eq box30328_26_gram655_checked box30328_26_gram656_checked

private def box30328_26_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram653_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_26_gram657_run0 : Option (Grid 12) := box30328_26_gram657_run0Rows.map Grid.ofRows
private theorem box30328_26_gram657_run0_eq : (box30328_26_gram653_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_26_gram657_run0 := by decide +kernel

private theorem box30328_26_gram657_run : box30328_26_gram653_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_26_gram657_run0 :=
  box30328_26_gram657_run0_eq

private def box30328_26_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram657_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram657_left : Option (Grid 12) := box30328_26_gram657_leftRows.map Grid.ofRows
private theorem box30328_26_gram657_left_eq : splitChild? row30328Orientation.signs box30328_26_gram657_run0 0 0 0 7 (140865401964689) false = box30328_26_gram657_left := by decide +kernel

private def box30328_26_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram657_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram657_right : Option (Grid 12) := box30328_26_gram657_rightRows.map Grid.ofRows
private theorem box30328_26_gram657_right_eq : splitChild? row30328Orientation.signs box30328_26_gram657_run0 0 0 0 7 (140865401964689) true = box30328_26_gram657_right := by decide +kernel

private def box30328_26_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram657_left.bind (run row30328Orientation.signs 9 0x763063b8b387867087308052825082303270))).map Grid.toRows)
private def box30328_26_gram658_run0 : Option (Grid 12) := box30328_26_gram658_run0Rows.map Grid.ofRows
private theorem box30328_26_gram658_run0_eq : (box30328_26_gram657_left.bind (run row30328Orientation.signs 9 0x763063b8b387867087308052825082303270)) = box30328_26_gram658_run0 := by decide +kernel

private theorem box30328_26_gram658_run : box30328_26_gram657_left.bind (run row30328Orientation.signs 9 0x763063b8b387867087308052825082303270) = box30328_26_gram658_run0 :=
  box30328_26_gram658_run0_eq

def box30328_26_gram658 : Tree 12 := .close 9 0x763063b8b387867087308052825082303270
private theorem box30328_26_gram658_checked : box30328_26_gram658.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram657_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram658_run (by decide +kernel)

private def box30328_26_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram657_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230))).map Grid.toRows)
private def box30328_26_gram659_run0 : Option (Grid 12) := box30328_26_gram659_run0Rows.map Grid.ofRows
private theorem box30328_26_gram659_run0_eq : (box30328_26_gram657_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230)) = box30328_26_gram659_run0 := by decide +kernel

private theorem box30328_26_gram659_run : box30328_26_gram657_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230) = box30328_26_gram659_run0 :=
  box30328_26_gram659_run0_eq

def box30328_26_gram659 : Tree 12 := .close 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230
private theorem box30328_26_gram659_checked : box30328_26_gram659.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram657_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram659_run (by decide +kernel)

def box30328_26_gram657 : Tree 12 := .split 3 0x82b686506052 0 7 (140865401964689) box30328_26_gram658 box30328_26_gram659
private theorem box30328_26_gram657_checked : box30328_26_gram657.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram653_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram657_run box30328_26_gram657_left_eq box30328_26_gram657_right_eq box30328_26_gram658_checked box30328_26_gram659_checked

def box30328_26_gram653 : Tree 12 := .split 7 0x80738765605265b7b3a7b2a6ba75 0 5 (140865401964689) box30328_26_gram654 box30328_26_gram657
private theorem box30328_26_gram653_checked : box30328_26_gram653.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram652_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram653_run box30328_26_gram653_left_eq box30328_26_gram653_right_eq box30328_26_gram654_checked box30328_26_gram657_checked

private def box30328_26_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram652_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_26_gram660_run0 : Option (Grid 12) := box30328_26_gram660_run0Rows.map Grid.ofRows
private theorem box30328_26_gram660_run0_eq : (box30328_26_gram652_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_26_gram660_run0 := by decide +kernel

private theorem box30328_26_gram660_run : box30328_26_gram652_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_26_gram660_run0 :=
  box30328_26_gram660_run0_eq

def box30328_26_gram660 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_26_gram660_checked : box30328_26_gram660.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram652_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram660_run (by decide +kernel)

def box30328_26_gram652 : Tree 12 := .split 0 0x0 5 7 (-89617450408747) box30328_26_gram653 box30328_26_gram660
private theorem box30328_26_gram652_checked : box30328_26_gram652.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram651_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram652_run box30328_26_gram652_left_eq box30328_26_gram652_right_eq box30328_26_gram653_checked box30328_26_gram660_checked

private def box30328_26_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram651_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_26_gram661_run0 : Option (Grid 12) := box30328_26_gram661_run0Rows.map Grid.ofRows
private theorem box30328_26_gram661_run0_eq : (box30328_26_gram651_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_26_gram661_run0 := by decide +kernel

private theorem box30328_26_gram661_run : box30328_26_gram651_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_26_gram661_run0 :=
  box30328_26_gram661_run0_eq

def box30328_26_gram661 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_26_gram661_checked : box30328_26_gram661.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram651_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram661_run (by decide +kernel)

def box30328_26_gram651 : Tree 12 := .split 0 0x0 0 7 (163502023937161) box30328_26_gram652 box30328_26_gram661
private theorem box30328_26_gram651_checked : box30328_26_gram651.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram650_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram651_run box30328_26_gram651_left_eq box30328_26_gram651_right_eq box30328_26_gram652_checked box30328_26_gram661_checked

private def box30328_26_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram650_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_26_gram662_run0 : Option (Grid 12) := box30328_26_gram662_run0Rows.map Grid.ofRows
private theorem box30328_26_gram662_run0_eq : (box30328_26_gram650_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_26_gram662_run0 := by decide +kernel

private theorem box30328_26_gram662_run : box30328_26_gram650_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_26_gram662_run0 :=
  box30328_26_gram662_run0_eq

private def box30328_26_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram662_run0 0 0 0 7 (162670856470786) false).map Grid.toRows)
private def box30328_26_gram662_left : Option (Grid 12) := box30328_26_gram662_leftRows.map Grid.ofRows
private theorem box30328_26_gram662_left_eq : splitChild? row30328Orientation.signs box30328_26_gram662_run0 0 0 0 7 (162670856470786) false = box30328_26_gram662_left := by decide +kernel

private def box30328_26_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram662_run0 0 0 0 7 (162670856470786) true).map Grid.toRows)
private def box30328_26_gram662_right : Option (Grid 12) := box30328_26_gram662_rightRows.map Grid.ofRows
private theorem box30328_26_gram662_right_eq : splitChild? row30328Orientation.signs box30328_26_gram662_run0 0 0 0 7 (162670856470786) true = box30328_26_gram662_right := by decide +kernel

private def box30328_26_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram662_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_26_gram663_run0 : Option (Grid 12) := box30328_26_gram663_run0Rows.map Grid.ofRows
private theorem box30328_26_gram663_run0_eq : (box30328_26_gram662_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_26_gram663_run0 := by decide +kernel

private theorem box30328_26_gram663_run : box30328_26_gram662_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_26_gram663_run0 :=
  box30328_26_gram663_run0_eq

private def box30328_26_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram663_run0 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram663_left : Option (Grid 12) := box30328_26_gram663_leftRows.map Grid.ofRows
private theorem box30328_26_gram663_left_eq : splitChild? row30328Orientation.signs box30328_26_gram663_run0 0 0 5 7 (-89617450408747) false = box30328_26_gram663_left := by decide +kernel

private def box30328_26_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram663_run0 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram663_right : Option (Grid 12) := box30328_26_gram663_rightRows.map Grid.ofRows
private theorem box30328_26_gram663_right_eq : splitChild? row30328Orientation.signs box30328_26_gram663_run0 0 0 5 7 (-89617450408747) true = box30328_26_gram663_right := by decide +kernel

private def box30328_26_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram663_left.bind (run row30328Orientation.signs 9 0x8230807386758765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_26_gram664_run0 : Option (Grid 12) := box30328_26_gram664_run0Rows.map Grid.ofRows
private theorem box30328_26_gram664_run0_eq : (box30328_26_gram663_left.bind (run row30328Orientation.signs 9 0x8230807386758765605265b7b3a7b2a6ba75)) = box30328_26_gram664_run0 := by decide +kernel

private theorem box30328_26_gram664_run : box30328_26_gram663_left.bind (run row30328Orientation.signs 9 0x8230807386758765605265b7b3a7b2a6ba75) = box30328_26_gram664_run0 :=
  box30328_26_gram664_run0_eq

private def box30328_26_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram664_run0 0 0 0 5 (186138645909633) false).map Grid.toRows)
private def box30328_26_gram664_left : Option (Grid 12) := box30328_26_gram664_leftRows.map Grid.ofRows
private theorem box30328_26_gram664_left_eq : splitChild? row30328Orientation.signs box30328_26_gram664_run0 0 0 0 5 (186138645909633) false = box30328_26_gram664_left := by decide +kernel

private def box30328_26_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram664_run0 0 0 0 5 (186138645909633) true).map Grid.toRows)
private def box30328_26_gram664_right : Option (Grid 12) := box30328_26_gram664_rightRows.map Grid.ofRows
private theorem box30328_26_gram664_right_eq : splitChild? row30328Orientation.signs box30328_26_gram664_run0 0 0 0 5 (186138645909633) true = box30328_26_gram664_right := by decide +kernel

private def box30328_26_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram664_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_26_gram665_run0 : Option (Grid 12) := box30328_26_gram665_run0Rows.map Grid.ofRows
private theorem box30328_26_gram665_run0_eq : (box30328_26_gram664_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_26_gram665_run0 := by decide +kernel

private theorem box30328_26_gram665_run : box30328_26_gram664_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_26_gram665_run0 :=
  box30328_26_gram665_run0_eq

private def box30328_26_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram665_run0 0 0 0 7 (140449818231501) false).map Grid.toRows)
private def box30328_26_gram665_left : Option (Grid 12) := box30328_26_gram665_leftRows.map Grid.ofRows
private theorem box30328_26_gram665_left_eq : splitChild? row30328Orientation.signs box30328_26_gram665_run0 0 0 0 7 (140449818231501) false = box30328_26_gram665_left := by decide +kernel

private def box30328_26_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram665_run0 0 0 0 7 (140449818231501) true).map Grid.toRows)
private def box30328_26_gram665_right : Option (Grid 12) := box30328_26_gram665_rightRows.map Grid.ofRows
private theorem box30328_26_gram665_right_eq : splitChild? row30328Orientation.signs box30328_26_gram665_run0 0 0 0 7 (140449818231501) true = box30328_26_gram665_right := by decide +kernel

private def box30328_26_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram665_left.bind (run row30328Orientation.signs 29 0x763063b8b38786758765607360528730652063b8b3768673607380528250823063b8b376805263703270823082b6b2a6a672637272a086703270))).map Grid.toRows)
private def box30328_26_gram666_run0 : Option (Grid 12) := box30328_26_gram666_run0Rows.map Grid.ofRows
private theorem box30328_26_gram666_run0_eq : (box30328_26_gram665_left.bind (run row30328Orientation.signs 29 0x763063b8b38786758765607360528730652063b8b3768673607380528250823063b8b376805263703270823082b6b2a6a672637272a086703270)) = box30328_26_gram666_run0 := by decide +kernel

private theorem box30328_26_gram666_run : box30328_26_gram665_left.bind (run row30328Orientation.signs 29 0x763063b8b38786758765607360528730652063b8b3768673607380528250823063b8b376805263703270823082b6b2a6a672637272a086703270) = box30328_26_gram666_run0 :=
  box30328_26_gram666_run0_eq

def box30328_26_gram666 : Tree 12 := .close 29 0x763063b8b38786758765607360528730652063b8b3768673607380528250823063b8b376805263703270823082b6b2a6a672637272a086703270
private theorem box30328_26_gram666_checked : box30328_26_gram666.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram665_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram666_run (by decide +kernel)

private def box30328_26_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram665_right.bind (run row30328Orientation.signs 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230))).map Grid.toRows)
private def box30328_26_gram667_run0 : Option (Grid 12) := box30328_26_gram667_run0Rows.map Grid.ofRows
private theorem box30328_26_gram667_run0_eq : (box30328_26_gram665_right.bind (run row30328Orientation.signs 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230)) = box30328_26_gram667_run0 := by decide +kernel

private theorem box30328_26_gram667_run : box30328_26_gram665_right.bind (run row30328Orientation.signs 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230) = box30328_26_gram667_run0 :=
  box30328_26_gram667_run0_eq

def box30328_26_gram667 : Tree 12 := .close 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230
private theorem box30328_26_gram667_checked : box30328_26_gram667.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram665_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram667_run (by decide +kernel)

def box30328_26_gram665 : Tree 12 := .split 1 0x6052 0 7 (140449818231501) box30328_26_gram666 box30328_26_gram667
private theorem box30328_26_gram665_checked : box30328_26_gram665.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram664_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram665_run box30328_26_gram665_left_eq box30328_26_gram665_right_eq box30328_26_gram666_checked box30328_26_gram667_checked

private def box30328_26_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram664_right.bind (run row30328Orientation.signs 32 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b6867587658073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a0a8b78765605265a0a052))).map Grid.toRows)
private def box30328_26_gram668_run0 : Option (Grid 12) := box30328_26_gram668_run0Rows.map Grid.ofRows
private theorem box30328_26_gram668_run0_eq : (box30328_26_gram664_right.bind (run row30328Orientation.signs 32 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b6867587658073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a0a8b78765605265a0a052)) = box30328_26_gram668_run0 := by decide +kernel

private def box30328_26_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram668_run0.bind (run row30328Orientation.signs 32 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b68675))).map Grid.toRows)
private def box30328_26_gram668_run32 : Option (Grid 12) := box30328_26_gram668_run32Rows.map Grid.ofRows
private theorem box30328_26_gram668_run32_eq : (box30328_26_gram668_run0.bind (run row30328Orientation.signs 32 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b68675)) = box30328_26_gram668_run32 := by decide +kernel

private def box30328_26_gram668_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram668_run32.bind (run row30328Orientation.signs 2 0xa0535382))).map Grid.toRows)
private def box30328_26_gram668_run64 : Option (Grid 12) := box30328_26_gram668_run64Rows.map Grid.ofRows
private theorem box30328_26_gram668_run64_eq : (box30328_26_gram668_run32.bind (run row30328Orientation.signs 2 0xa0535382)) = box30328_26_gram668_run64 := by decide +kernel

private theorem box30328_26_gram668_run : box30328_26_gram664_right.bind (run row30328Orientation.signs 66 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b6867587658073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a0a8b78765605265a0a052) = box30328_26_gram668_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b6867587658073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a0a8b78765605265a0a052 box30328_26_gram668_run0_eq (run_from_eq row30328Orientation.signs 32 2 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b68675 box30328_26_gram668_run32_eq (box30328_26_gram668_run64_eq))

def box30328_26_gram668 : Tree 12 := .close 66 0xa0535382a0825082536253a082a032a0a860a850a820852063b8a3b76587b38782b6a085a8758675a872805282a0a8508730a8b782b68675807380528250873082b6867587658073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a0a8b78765605265a0a052
private theorem box30328_26_gram668_checked : box30328_26_gram668.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram664_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram668_run (by decide +kernel)

def box30328_26_gram664 : Tree 12 := .split 9 0x8230807386758765605265b7b3a7b2a6ba75 0 5 (186138645909633) box30328_26_gram665 box30328_26_gram668
private theorem box30328_26_gram664_checked : box30328_26_gram664.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram663_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram664_run box30328_26_gram664_left_eq box30328_26_gram664_right_eq box30328_26_gram665_checked box30328_26_gram668_checked

private def box30328_26_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram663_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_26_gram669_run0 : Option (Grid 12) := box30328_26_gram669_run0Rows.map Grid.ofRows
private theorem box30328_26_gram669_run0_eq : (box30328_26_gram663_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_26_gram669_run0 := by decide +kernel

private theorem box30328_26_gram669_run : box30328_26_gram663_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_26_gram669_run0 :=
  box30328_26_gram669_run0_eq

def box30328_26_gram669 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_26_gram669_checked : box30328_26_gram669.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram663_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram669_run (by decide +kernel)

def box30328_26_gram663 : Tree 12 := .split 1 0x3270 5 7 (-89617450408747) box30328_26_gram664 box30328_26_gram669
private theorem box30328_26_gram663_checked : box30328_26_gram663.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram662_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram663_run box30328_26_gram663_left_eq box30328_26_gram663_right_eq box30328_26_gram664_checked box30328_26_gram669_checked

private def box30328_26_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram662_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_26_gram670_run0 : Option (Grid 12) := box30328_26_gram670_run0Rows.map Grid.ofRows
private theorem box30328_26_gram670_run0_eq : (box30328_26_gram662_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_26_gram670_run0 := by decide +kernel

private theorem box30328_26_gram670_run : box30328_26_gram662_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_26_gram670_run0 :=
  box30328_26_gram670_run0_eq

def box30328_26_gram670 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_26_gram670_checked : box30328_26_gram670.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram662_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram670_run (by decide +kernel)

def box30328_26_gram662 : Tree 12 := .split 1 0xa052 0 7 (162670856470786) box30328_26_gram663 box30328_26_gram670
private theorem box30328_26_gram662_checked : box30328_26_gram662.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram650_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram662_run box30328_26_gram662_left_eq box30328_26_gram662_right_eq box30328_26_gram663_checked box30328_26_gram670_checked

def box30328_26_gram650 : Tree 12 := .split 1 0x65a7 0 5 (163502023937161) box30328_26_gram651 box30328_26_gram662
theorem box30328_26_gram650_checked : box30328_26_gram650.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram584_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram650_run box30328_26_gram650_left_eq box30328_26_gram650_right_eq box30328_26_gram651_checked box30328_26_gram662_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
