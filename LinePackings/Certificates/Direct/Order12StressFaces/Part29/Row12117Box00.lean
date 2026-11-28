module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12117_0_start : Option (Grid 12) := box12117_0_startRows.map Grid.ofRows
private theorem box12117_0_start_eq : (some (angleStart row12117Pattern row12117Cuts (203787883138514, 204157319045446))) = box12117_0_start := by decide +kernel

private def box12117_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_start.bind (run row12117Orientation.signs 13 0x2130321087b37083437121303210b387b4a67496a96487b32130))).map Grid.toRows)
private def box12117_0_gram0_run0 : Option (Grid 12) := box12117_0_gram0_run0Rows.map Grid.ofRows
private theorem box12117_0_gram0_run0_eq : (box12117_0_start.bind (run row12117Orientation.signs 13 0x2130321087b37083437121303210b387b4a67496a96487b32130)) = box12117_0_gram0_run0 := by decide +kernel

private theorem box12117_0_gram0_run : box12117_0_start.bind (run row12117Orientation.signs 13 0x2130321087b37083437121303210b387b4a67496a96487b32130) = box12117_0_gram0_run0 :=
  box12117_0_gram0_run0_eq

private def box12117_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram0_run0 0 0 5 9 (-108883598559678) false).map Grid.toRows)
private def box12117_0_gram0_left : Option (Grid 12) := box12117_0_gram0_leftRows.map Grid.ofRows
private theorem box12117_0_gram0_left_eq : splitChild? row12117Orientation.signs box12117_0_gram0_run0 0 0 5 9 (-108883598559678) false = box12117_0_gram0_left := by decide +kernel

private def box12117_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram0_run0 0 0 5 9 (-108883598559678) true).map Grid.toRows)
private def box12117_0_gram0_right : Option (Grid 12) := box12117_0_gram0_rightRows.map Grid.ofRows
private theorem box12117_0_gram0_right_eq : splitChild? row12117Orientation.signs box12117_0_gram0_run0 0 0 5 9 (-108883598559678) true = box12117_0_gram0_right := by decide +kernel

private def box12117_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram0_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_0_gram1_run0 : Option (Grid 12) := box12117_0_gram1_run0Rows.map Grid.ofRows
private theorem box12117_0_gram1_run0_eq : (box12117_0_gram0_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_0_gram1_run0 := by decide +kernel

private theorem box12117_0_gram1_run : box12117_0_gram0_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_0_gram1_run0 :=
  box12117_0_gram1_run0_eq

private def box12117_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram1_run0 0 0 5 11 (-82087293383202) false).map Grid.toRows)
private def box12117_0_gram1_left : Option (Grid 12) := box12117_0_gram1_leftRows.map Grid.ofRows
private theorem box12117_0_gram1_left_eq : splitChild? row12117Orientation.signs box12117_0_gram1_run0 0 0 5 11 (-82087293383202) false = box12117_0_gram1_left := by decide +kernel

private def box12117_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram1_run0 0 0 5 11 (-82087293383202) true).map Grid.toRows)
private def box12117_0_gram1_right : Option (Grid 12) := box12117_0_gram1_rightRows.map Grid.ofRows
private theorem box12117_0_gram1_right_eq : splitChild? row12117Orientation.signs box12117_0_gram1_run0 0 0 5 11 (-82087293383202) true = box12117_0_gram1_right := by decide +kernel

private def box12117_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_0_gram2_run0 : Option (Grid 12) := box12117_0_gram2_run0Rows.map Grid.ofRows
private theorem box12117_0_gram2_run0_eq : (box12117_0_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_0_gram2_run0 := by decide +kernel

private theorem box12117_0_gram2_run : box12117_0_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_0_gram2_run0 :=
  box12117_0_gram2_run0_eq

def box12117_0_gram2 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_0_gram2_checked : box12117_0_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram2_run (by decide +kernel)

private theorem box12117_0_gram3_run : box12117_0_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram1_right

private def box12117_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram1_right 0 0 5 9 (-156520458802562) false).map Grid.toRows)
private def box12117_0_gram3_left : Option (Grid 12) := box12117_0_gram3_leftRows.map Grid.ofRows
private theorem box12117_0_gram3_left_eq : splitChild? row12117Orientation.signs box12117_0_gram1_right 0 0 5 9 (-156520458802562) false = box12117_0_gram3_left := by decide +kernel

private def box12117_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram1_right 0 0 5 9 (-156520458802562) true).map Grid.toRows)
private def box12117_0_gram3_right : Option (Grid 12) := box12117_0_gram3_rightRows.map Grid.ofRows
private theorem box12117_0_gram3_right_eq : splitChild? row12117Orientation.signs box12117_0_gram1_right 0 0 5 9 (-156520458802562) true = box12117_0_gram3_right := by decide +kernel

private def box12117_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram3_left.bind (run row12117Orientation.signs 4 0xa095a96464b9b495))).map Grid.toRows)
private def box12117_0_gram4_run0 : Option (Grid 12) := box12117_0_gram4_run0Rows.map Grid.ofRows
private theorem box12117_0_gram4_run0_eq : (box12117_0_gram3_left.bind (run row12117Orientation.signs 4 0xa095a96464b9b495)) = box12117_0_gram4_run0 := by decide +kernel

private theorem box12117_0_gram4_run : box12117_0_gram3_left.bind (run row12117Orientation.signs 4 0xa095a96464b9b495) = box12117_0_gram4_run0 :=
  box12117_0_gram4_run0_eq

def box12117_0_gram4 : Tree 12 := .close 4 0xa095a96464b9b495
private theorem box12117_0_gram4_checked : box12117_0_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram4_run (by decide +kernel)

private theorem box12117_0_gram5_run : box12117_0_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram3_right

private def box12117_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram3_right 0 0 5 11 (-47848585728556) false).map Grid.toRows)
private def box12117_0_gram5_left : Option (Grid 12) := box12117_0_gram5_leftRows.map Grid.ofRows
private theorem box12117_0_gram5_left_eq : splitChild? row12117Orientation.signs box12117_0_gram3_right 0 0 5 11 (-47848585728556) false = box12117_0_gram5_left := by decide +kernel

private def box12117_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram3_right 0 0 5 11 (-47848585728556) true).map Grid.toRows)
private def box12117_0_gram5_right : Option (Grid 12) := box12117_0_gram5_rightRows.map Grid.ofRows
private theorem box12117_0_gram5_right_eq : splitChild? row12117Orientation.signs box12117_0_gram3_right 0 0 5 11 (-47848585728556) true = box12117_0_gram5_right := by decide +kernel

private def box12117_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram5_left.bind (run row12117Orientation.signs 6 0x54ba74b9a2b8a8b582b5b495))).map Grid.toRows)
private def box12117_0_gram6_run0 : Option (Grid 12) := box12117_0_gram6_run0Rows.map Grid.ofRows
private theorem box12117_0_gram6_run0_eq : (box12117_0_gram5_left.bind (run row12117Orientation.signs 6 0x54ba74b9a2b8a8b582b5b495)) = box12117_0_gram6_run0 := by decide +kernel

private theorem box12117_0_gram6_run : box12117_0_gram5_left.bind (run row12117Orientation.signs 6 0x54ba74b9a2b8a8b582b5b495) = box12117_0_gram6_run0 :=
  box12117_0_gram6_run0_eq

private def box12117_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram6_run0 0 0 5 9 (-132702028681120) false).map Grid.toRows)
private def box12117_0_gram6_left : Option (Grid 12) := box12117_0_gram6_leftRows.map Grid.ofRows
private theorem box12117_0_gram6_left_eq : splitChild? row12117Orientation.signs box12117_0_gram6_run0 0 0 5 9 (-132702028681120) false = box12117_0_gram6_left := by decide +kernel

private def box12117_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram6_run0 0 0 5 9 (-132702028681120) true).map Grid.toRows)
private def box12117_0_gram6_right : Option (Grid 12) := box12117_0_gram6_rightRows.map Grid.ofRows
private theorem box12117_0_gram6_right_eq : splitChild? row12117Orientation.signs box12117_0_gram6_run0 0 0 5 9 (-132702028681120) true = box12117_0_gram6_right := by decide +kernel

private def box12117_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram6_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_0_gram7_run0 : Option (Grid 12) := box12117_0_gram7_run0Rows.map Grid.ofRows
private theorem box12117_0_gram7_run0_eq : (box12117_0_gram6_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_0_gram7_run0 := by decide +kernel

private theorem box12117_0_gram7_run : box12117_0_gram6_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_0_gram7_run0 :=
  box12117_0_gram7_run0_eq

def box12117_0_gram7 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_0_gram7_checked : box12117_0_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram7_run (by decide +kernel)

private theorem box12117_0_gram8_run : box12117_0_gram6_right.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram6_right :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram6_right

private def box12117_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram6_right 0 0 5 11 (-64967939555879) false).map Grid.toRows)
private def box12117_0_gram8_left : Option (Grid 12) := box12117_0_gram8_leftRows.map Grid.ofRows
private theorem box12117_0_gram8_left_eq : splitChild? row12117Orientation.signs box12117_0_gram6_right 0 0 5 11 (-64967939555879) false = box12117_0_gram8_left := by decide +kernel

private def box12117_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram6_right 0 0 5 11 (-64967939555879) true).map Grid.toRows)
private def box12117_0_gram8_right : Option (Grid 12) := box12117_0_gram8_rightRows.map Grid.ofRows
private theorem box12117_0_gram8_right_eq : splitChild? row12117Orientation.signs box12117_0_gram6_right 0 0 5 11 (-64967939555879) true = box12117_0_gram8_right := by decide +kernel

private def box12117_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram8_left.bind (run row12117Orientation.signs 17 0x904242712130321021b7729642b572a542a5b1a475b9a197a796a9b5a2b592b5b495))).map Grid.toRows)
private def box12117_0_gram9_run0 : Option (Grid 12) := box12117_0_gram9_run0Rows.map Grid.ofRows
private theorem box12117_0_gram9_run0_eq : (box12117_0_gram8_left.bind (run row12117Orientation.signs 17 0x904242712130321021b7729642b572a542a5b1a475b9a197a796a9b5a2b592b5b495)) = box12117_0_gram9_run0 := by decide +kernel

private theorem box12117_0_gram9_run : box12117_0_gram8_left.bind (run row12117Orientation.signs 17 0x904242712130321021b7729642b572a542a5b1a475b9a197a796a9b5a2b592b5b495) = box12117_0_gram9_run0 :=
  box12117_0_gram9_run0_eq

def box12117_0_gram9 : Tree 12 := .close 17 0x904242712130321021b7729642b572a542a5b1a475b9a197a796a9b5a2b592b5b495
private theorem box12117_0_gram9_checked : box12117_0_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram9_run (by decide +kernel)

private def box12117_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram8_right.bind (run row12117Orientation.signs 24 0x312021b8b17681b5b1a461a461949174517475b951b7a197619751977596b1a491a451a465b975b8a197a796a9b582b5))).map Grid.toRows)
private def box12117_0_gram10_run0 : Option (Grid 12) := box12117_0_gram10_run0Rows.map Grid.ofRows
private theorem box12117_0_gram10_run0_eq : (box12117_0_gram8_right.bind (run row12117Orientation.signs 24 0x312021b8b17681b5b1a461a461949174517475b951b7a197619751977596b1a491a451a465b975b8a197a796a9b582b5)) = box12117_0_gram10_run0 := by decide +kernel

private theorem box12117_0_gram10_run : box12117_0_gram8_right.bind (run row12117Orientation.signs 24 0x312021b8b17681b5b1a461a461949174517475b951b7a197619751977596b1a491a451a465b975b8a197a796a9b582b5) = box12117_0_gram10_run0 :=
  box12117_0_gram10_run0_eq

def box12117_0_gram10 : Tree 12 := .close 24 0x312021b8b17681b5b1a461a461949174517475b951b7a197619751977596b1a491a451a465b975b8a197a796a9b582b5
private theorem box12117_0_gram10_checked : box12117_0_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram10_run (by decide +kernel)

def box12117_0_gram8 : Tree 12 := .split 0 0x0 5 11 (-64967939555879) box12117_0_gram9 box12117_0_gram10
private theorem box12117_0_gram8_checked : box12117_0_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram8_run box12117_0_gram8_left_eq box12117_0_gram8_right_eq box12117_0_gram9_checked box12117_0_gram10_checked

def box12117_0_gram6 : Tree 12 := .split 6 0x54ba74b9a2b8a8b582b5b495 5 9 (-132702028681120) box12117_0_gram7 box12117_0_gram8
private theorem box12117_0_gram6_checked : box12117_0_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram6_run box12117_0_gram6_left_eq box12117_0_gram6_right_eq box12117_0_gram7_checked box12117_0_gram8_checked

private def box12117_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram5_right.bind (run row12117Orientation.signs 23 0xb5212130321021b851985197b1769176b1a461a451a4619481b2a1976197b1a491a4a197a7b975b8a796a9b582b5))).map Grid.toRows)
private def box12117_0_gram11_run0 : Option (Grid 12) := box12117_0_gram11_run0Rows.map Grid.ofRows
private theorem box12117_0_gram11_run0_eq : (box12117_0_gram5_right.bind (run row12117Orientation.signs 23 0xb5212130321021b851985197b1769176b1a461a451a4619481b2a1976197b1a491a4a197a7b975b8a796a9b582b5)) = box12117_0_gram11_run0 := by decide +kernel

private theorem box12117_0_gram11_run : box12117_0_gram5_right.bind (run row12117Orientation.signs 23 0xb5212130321021b851985197b1769176b1a461a451a4619481b2a1976197b1a491a4a197a7b975b8a796a9b582b5) = box12117_0_gram11_run0 :=
  box12117_0_gram11_run0_eq

def box12117_0_gram11 : Tree 12 := .close 23 0xb5212130321021b851985197b1769176b1a461a451a4619481b2a1976197b1a491a4a197a7b975b8a796a9b582b5
private theorem box12117_0_gram11_checked : box12117_0_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram11_run (by decide +kernel)

def box12117_0_gram5 : Tree 12 := .split 0 0x0 5 11 (-47848585728556) box12117_0_gram6 box12117_0_gram11
private theorem box12117_0_gram5_checked : box12117_0_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram5_run box12117_0_gram5_left_eq box12117_0_gram5_right_eq box12117_0_gram6_checked box12117_0_gram11_checked

def box12117_0_gram3 : Tree 12 := .split 0 0x0 5 9 (-156520458802562) box12117_0_gram4 box12117_0_gram5
private theorem box12117_0_gram3_checked : box12117_0_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram3_run box12117_0_gram3_left_eq box12117_0_gram3_right_eq box12117_0_gram4_checked box12117_0_gram5_checked

def box12117_0_gram1 : Tree 12 := .split 1 0xb495 5 11 (-82087293383202) box12117_0_gram2 box12117_0_gram3
private theorem box12117_0_gram1_checked : box12117_0_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram1_run box12117_0_gram1_left_eq box12117_0_gram1_right_eq box12117_0_gram2_checked box12117_0_gram3_checked

private def box12117_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram0_right.bind (run row12117Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box12117_0_gram12_run0 : Option (Grid 12) := box12117_0_gram12_run0Rows.map Grid.ofRows
private theorem box12117_0_gram12_run0_eq : (box12117_0_gram0_right.bind (run row12117Orientation.signs 6 0x431040314310403143104031)) = box12117_0_gram12_run0 := by decide +kernel

private theorem box12117_0_gram12_run : box12117_0_gram0_right.bind (run row12117Orientation.signs 6 0x431040314310403143104031) = box12117_0_gram12_run0 :=
  box12117_0_gram12_run0_eq

private def box12117_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram12_run0 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box12117_0_gram12_left : Option (Grid 12) := box12117_0_gram12_leftRows.map Grid.ofRows
private theorem box12117_0_gram12_left_eq : splitChild? row12117Orientation.signs box12117_0_gram12_run0 0 0 5 11 (-108883598559678) false = box12117_0_gram12_left := by decide +kernel

private def box12117_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram12_run0 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box12117_0_gram12_right : Option (Grid 12) := box12117_0_gram12_rightRows.map Grid.ofRows
private theorem box12117_0_gram12_right_eq : splitChild? row12117Orientation.signs box12117_0_gram12_run0 0 0 5 11 (-108883598559678) true = box12117_0_gram12_right := by decide +kernel

private def box12117_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram12_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_0_gram13_run0 : Option (Grid 12) := box12117_0_gram13_run0Rows.map Grid.ofRows
private theorem box12117_0_gram13_run0_eq : (box12117_0_gram12_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495)) = box12117_0_gram13_run0 := by decide +kernel

private theorem box12117_0_gram13_run : box12117_0_gram12_left.bind (run row12117Orientation.signs 5 0x54bab5a8a8b5b8a5b495) = box12117_0_gram13_run0 :=
  box12117_0_gram13_run0_eq

private def box12117_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram13_run0 0 0 5 9 (-61246738316794) false).map Grid.toRows)
private def box12117_0_gram13_left : Option (Grid 12) := box12117_0_gram13_leftRows.map Grid.ofRows
private theorem box12117_0_gram13_left_eq : splitChild? row12117Orientation.signs box12117_0_gram13_run0 0 0 5 9 (-61246738316794) false = box12117_0_gram13_left := by decide +kernel

private def box12117_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram13_run0 0 0 5 9 (-61246738316794) true).map Grid.toRows)
private def box12117_0_gram13_right : Option (Grid 12) := box12117_0_gram13_rightRows.map Grid.ofRows
private theorem box12117_0_gram13_right_eq : splitChild? row12117Orientation.signs box12117_0_gram13_run0 0 0 5 9 (-61246738316794) true = box12117_0_gram13_right := by decide +kernel

private def box12117_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram13_left.bind (run row12117Orientation.signs 6 0x54bab59675b965b992b5b495))).map Grid.toRows)
private def box12117_0_gram14_run0 : Option (Grid 12) := box12117_0_gram14_run0Rows.map Grid.ofRows
private theorem box12117_0_gram14_run0_eq : (box12117_0_gram13_left.bind (run row12117Orientation.signs 6 0x54bab59675b965b992b5b495)) = box12117_0_gram14_run0 := by decide +kernel

private theorem box12117_0_gram14_run : box12117_0_gram13_left.bind (run row12117Orientation.signs 6 0x54bab59675b965b992b5b495) = box12117_0_gram14_run0 :=
  box12117_0_gram14_run0_eq

private def box12117_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram14_run0 0 0 5 11 (-141009718393859) false).map Grid.toRows)
private def box12117_0_gram14_left : Option (Grid 12) := box12117_0_gram14_leftRows.map Grid.ofRows
private theorem box12117_0_gram14_left_eq : splitChild? row12117Orientation.signs box12117_0_gram14_run0 0 0 5 11 (-141009718393859) false = box12117_0_gram14_left := by decide +kernel

private def box12117_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram14_run0 0 0 5 11 (-141009718393859) true).map Grid.toRows)
private def box12117_0_gram14_right : Option (Grid 12) := box12117_0_gram14_rightRows.map Grid.ofRows
private theorem box12117_0_gram14_right_eq : splitChild? row12117Orientation.signs box12117_0_gram14_run0 0 0 5 11 (-141009718393859) true = box12117_0_gram14_right := by decide +kernel

private def box12117_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram14_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_0_gram15_run0 : Option (Grid 12) := box12117_0_gram15_run0Rows.map Grid.ofRows
private theorem box12117_0_gram15_run0_eq : (box12117_0_gram14_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_0_gram15_run0 := by decide +kernel

private theorem box12117_0_gram15_run : box12117_0_gram14_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_0_gram15_run0 :=
  box12117_0_gram15_run0_eq

def box12117_0_gram15 : Tree 12 := .close 1 0xb8a5
private theorem box12117_0_gram15_checked : box12117_0_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram15_run (by decide +kernel)

private def box12117_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram14_right.bind (run row12117Orientation.signs 9 0x431042a5728540314310a2b8a8b582b54031))).map Grid.toRows)
private def box12117_0_gram16_run0 : Option (Grid 12) := box12117_0_gram16_run0Rows.map Grid.ofRows
private theorem box12117_0_gram16_run0_eq : (box12117_0_gram14_right.bind (run row12117Orientation.signs 9 0x431042a5728540314310a2b8a8b582b54031)) = box12117_0_gram16_run0 := by decide +kernel

private theorem box12117_0_gram16_run : box12117_0_gram14_right.bind (run row12117Orientation.signs 9 0x431042a5728540314310a2b8a8b582b54031) = box12117_0_gram16_run0 :=
  box12117_0_gram16_run0_eq

private def box12117_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram16_run0 0 0 5 9 (-85065168438236) false).map Grid.toRows)
private def box12117_0_gram16_left : Option (Grid 12) := box12117_0_gram16_leftRows.map Grid.ofRows
private theorem box12117_0_gram16_left_eq : splitChild? row12117Orientation.signs box12117_0_gram16_run0 0 0 5 9 (-85065168438236) false = box12117_0_gram16_left := by decide +kernel

private def box12117_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram16_run0 0 0 5 9 (-85065168438236) true).map Grid.toRows)
private def box12117_0_gram16_right : Option (Grid 12) := box12117_0_gram16_rightRows.map Grid.ofRows
private theorem box12117_0_gram16_right_eq : splitChild? row12117Orientation.signs box12117_0_gram16_run0 0 0 5 9 (-85065168438236) true = box12117_0_gram16_right := by decide +kernel

private def box12117_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram16_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_0_gram17_run0 : Option (Grid 12) := box12117_0_gram17_run0Rows.map Grid.ofRows
private theorem box12117_0_gram17_run0_eq : (box12117_0_gram16_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_0_gram17_run0 := by decide +kernel

private theorem box12117_0_gram17_run : box12117_0_gram16_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_0_gram17_run0 :=
  box12117_0_gram17_run0_eq

def box12117_0_gram17 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_0_gram17_checked : box12117_0_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram17_run (by decide +kernel)

private def box12117_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram16_right.bind (run row12117Orientation.signs 10 0xb17363b7b38787b672968695728575b965b97596))).map Grid.toRows)
private def box12117_0_gram18_run0 : Option (Grid 12) := box12117_0_gram18_run0Rows.map Grid.ofRows
private theorem box12117_0_gram18_run0_eq : (box12117_0_gram16_right.bind (run row12117Orientation.signs 10 0xb17363b7b38787b672968695728575b965b97596)) = box12117_0_gram18_run0 := by decide +kernel

private theorem box12117_0_gram18_run : box12117_0_gram16_right.bind (run row12117Orientation.signs 10 0xb17363b7b38787b672968695728575b965b97596) = box12117_0_gram18_run0 :=
  box12117_0_gram18_run0_eq

private def box12117_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram18_run0 0 0 5 11 (-124946658476769) false).map Grid.toRows)
private def box12117_0_gram18_left : Option (Grid 12) := box12117_0_gram18_leftRows.map Grid.ofRows
private theorem box12117_0_gram18_left_eq : splitChild? row12117Orientation.signs box12117_0_gram18_run0 0 0 5 11 (-124946658476769) false = box12117_0_gram18_left := by decide +kernel

private def box12117_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram18_run0 0 0 5 11 (-124946658476769) true).map Grid.toRows)
private def box12117_0_gram18_right : Option (Grid 12) := box12117_0_gram18_rightRows.map Grid.ofRows
private theorem box12117_0_gram18_right_eq : splitChild? row12117Orientation.signs box12117_0_gram18_run0 0 0 5 11 (-124946658476769) true = box12117_0_gram18_right := by decide +kernel

private def box12117_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram18_left.bind (run row12117Orientation.signs 24 0x71a4a1947483437291724271213084ba87b974b9a9b8a7b832b8a1977296a9b5a8b5a7b592b582b542b5b8a5b4a5b495))).map Grid.toRows)
private def box12117_0_gram19_run0 : Option (Grid 12) := box12117_0_gram19_run0Rows.map Grid.ofRows
private theorem box12117_0_gram19_run0_eq : (box12117_0_gram18_left.bind (run row12117Orientation.signs 24 0x71a4a1947483437291724271213084ba87b974b9a9b8a7b832b8a1977296a9b5a8b5a7b592b582b542b5b8a5b4a5b495)) = box12117_0_gram19_run0 := by decide +kernel

private theorem box12117_0_gram19_run : box12117_0_gram18_left.bind (run row12117Orientation.signs 24 0x71a4a1947483437291724271213084ba87b974b9a9b8a7b832b8a1977296a9b5a8b5a7b592b582b542b5b8a5b4a5b495) = box12117_0_gram19_run0 :=
  box12117_0_gram19_run0_eq

def box12117_0_gram19 : Tree 12 := .close 24 0x71a4a1947483437291724271213084ba87b974b9a9b8a7b832b8a1977296a9b5a8b5a7b592b582b542b5b8a5b4a5b495
private theorem box12117_0_gram19_checked : box12117_0_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram19_run (by decide +kernel)

private def box12117_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram18_right.bind (run row12117Orientation.signs 28 0xb673b372634242714251b3212130321074b964b9b1a821b7a197519742a6a2b5b4a5b1a491a451a454baa2b8a197a187a9b5a8b5a7b5b4a5))).map Grid.toRows)
private def box12117_0_gram20_run0 : Option (Grid 12) := box12117_0_gram20_run0Rows.map Grid.ofRows
private theorem box12117_0_gram20_run0_eq : (box12117_0_gram18_right.bind (run row12117Orientation.signs 28 0xb673b372634242714251b3212130321074b964b9b1a821b7a197519742a6a2b5b4a5b1a491a451a454baa2b8a197a187a9b5a8b5a7b5b4a5)) = box12117_0_gram20_run0 := by decide +kernel

private theorem box12117_0_gram20_run : box12117_0_gram18_right.bind (run row12117Orientation.signs 28 0xb673b372634242714251b3212130321074b964b9b1a821b7a197519742a6a2b5b4a5b1a491a451a454baa2b8a197a187a9b5a8b5a7b5b4a5) = box12117_0_gram20_run0 :=
  box12117_0_gram20_run0_eq

def box12117_0_gram20 : Tree 12 := .close 28 0xb673b372634242714251b3212130321074b964b9b1a821b7a197519742a6a2b5b4a5b1a491a451a454baa2b8a197a187a9b5a8b5a7b5b4a5
private theorem box12117_0_gram20_checked : box12117_0_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram20_run (by decide +kernel)

def box12117_0_gram18 : Tree 12 := .split 10 0xb17363b7b38787b672968695728575b965b97596 5 11 (-124946658476769) box12117_0_gram19 box12117_0_gram20
private theorem box12117_0_gram18_checked : box12117_0_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram18_run box12117_0_gram18_left_eq box12117_0_gram18_right_eq box12117_0_gram19_checked box12117_0_gram20_checked

def box12117_0_gram16 : Tree 12 := .split 9 0x431042a5728540314310a2b8a8b582b54031 5 9 (-85065168438236) box12117_0_gram17 box12117_0_gram18
private theorem box12117_0_gram16_checked : box12117_0_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram16_run box12117_0_gram16_left_eq box12117_0_gram16_right_eq box12117_0_gram17_checked box12117_0_gram18_checked

def box12117_0_gram14 : Tree 12 := .split 6 0x54bab59675b965b992b5b495 5 11 (-141009718393859) box12117_0_gram15 box12117_0_gram16
private theorem box12117_0_gram14_checked : box12117_0_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram14_run box12117_0_gram14_left_eq box12117_0_gram14_right_eq box12117_0_gram15_checked box12117_0_gram16_checked

private def box12117_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram13_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_0_gram21_run0 : Option (Grid 12) := box12117_0_gram21_run0Rows.map Grid.ofRows
private theorem box12117_0_gram21_run0_eq : (box12117_0_gram13_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_0_gram21_run0 := by decide +kernel

private theorem box12117_0_gram21_run : box12117_0_gram13_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_0_gram21_run0 :=
  box12117_0_gram21_run0_eq

private def box12117_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram21_run0 0 0 5 11 (-143979828272048) false).map Grid.toRows)
private def box12117_0_gram21_left : Option (Grid 12) := box12117_0_gram21_leftRows.map Grid.ofRows
private theorem box12117_0_gram21_left_eq : splitChild? row12117Orientation.signs box12117_0_gram21_run0 0 0 5 11 (-143979828272048) false = box12117_0_gram21_left := by decide +kernel

private def box12117_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram21_run0 0 0 5 11 (-143979828272048) true).map Grid.toRows)
private def box12117_0_gram21_right : Option (Grid 12) := box12117_0_gram21_rightRows.map Grid.ofRows
private theorem box12117_0_gram21_right_eq : splitChild? row12117Orientation.signs box12117_0_gram21_run0 0 0 5 11 (-143979828272048) true = box12117_0_gram21_right := by decide +kernel

private def box12117_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram21_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_0_gram22_run0 : Option (Grid 12) := box12117_0_gram22_run0Rows.map Grid.ofRows
private theorem box12117_0_gram22_run0_eq : (box12117_0_gram21_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_0_gram22_run0 := by decide +kernel

private theorem box12117_0_gram22_run : box12117_0_gram21_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_0_gram22_run0 :=
  box12117_0_gram22_run0_eq

def box12117_0_gram22 : Tree 12 := .close 1 0xb8a5
private theorem box12117_0_gram22_checked : box12117_0_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram22_run (by decide +kernel)

private theorem box12117_0_gram23_run : box12117_0_gram21_right.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram21_right :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram21_right

private def box12117_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram21_right 0 0 5 9 (-37428308195352) false).map Grid.toRows)
private def box12117_0_gram23_left : Option (Grid 12) := box12117_0_gram23_leftRows.map Grid.ofRows
private theorem box12117_0_gram23_left_eq : splitChild? row12117Orientation.signs box12117_0_gram21_right 0 0 5 9 (-37428308195352) false = box12117_0_gram23_left := by decide +kernel

private def box12117_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram21_right 0 0 5 9 (-37428308195352) true).map Grid.toRows)
private def box12117_0_gram23_right : Option (Grid 12) := box12117_0_gram23_rightRows.map Grid.ofRows
private theorem box12117_0_gram23_right_eq : splitChild? row12117Orientation.signs box12117_0_gram21_right 0 0 5 9 (-37428308195352) true = box12117_0_gram23_right := by decide +kernel

private def box12117_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram23_left.bind (run row12117Orientation.signs 28 0x40959085406590645064605450624031431054ba4031b4804310b076605450626054506240314310605440314371749554ba65b97596b495))).map Grid.toRows)
private def box12117_0_gram24_run0 : Option (Grid 12) := box12117_0_gram24_run0Rows.map Grid.ofRows
private theorem box12117_0_gram24_run0_eq : (box12117_0_gram23_left.bind (run row12117Orientation.signs 28 0x40959085406590645064605450624031431054ba4031b4804310b076605450626054506240314310605440314371749554ba65b97596b495)) = box12117_0_gram24_run0 := by decide +kernel

private theorem box12117_0_gram24_run : box12117_0_gram23_left.bind (run row12117Orientation.signs 28 0x40959085406590645064605450624031431054ba4031b4804310b076605450626054506240314310605440314371749554ba65b97596b495) = box12117_0_gram24_run0 :=
  box12117_0_gram24_run0_eq

def box12117_0_gram24 : Tree 12 := .close 28 0x40959085406590645064605450624031431054ba4031b4804310b076605450626054506240314310605440314371749554ba65b97596b495
private theorem box12117_0_gram24_checked : box12117_0_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram24_run (by decide +kernel)

private def box12117_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram23_right.bind (run row12117Orientation.signs 24 0x40b84098b0768095b0859085708490645064605450624031431060544371403184977495437175b965b9b49584957495))).map Grid.toRows)
private def box12117_0_gram25_run0 : Option (Grid 12) := box12117_0_gram25_run0Rows.map Grid.ofRows
private theorem box12117_0_gram25_run0_eq : (box12117_0_gram23_right.bind (run row12117Orientation.signs 24 0x40b84098b0768095b0859085708490645064605450624031431060544371403184977495437175b965b9b49584957495)) = box12117_0_gram25_run0 := by decide +kernel

private theorem box12117_0_gram25_run : box12117_0_gram23_right.bind (run row12117Orientation.signs 24 0x40b84098b0768095b0859085708490645064605450624031431060544371403184977495437175b965b9b49584957495) = box12117_0_gram25_run0 :=
  box12117_0_gram25_run0_eq

def box12117_0_gram25 : Tree 12 := .close 24 0x40b84098b0768095b0859085708490645064605450624031431060544371403184977495437175b965b9b49584957495
private theorem box12117_0_gram25_checked : box12117_0_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram25_run (by decide +kernel)

def box12117_0_gram23 : Tree 12 := .split 0 0x0 5 9 (-37428308195352) box12117_0_gram24 box12117_0_gram25
private theorem box12117_0_gram23_checked : box12117_0_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram23_run box12117_0_gram23_left_eq box12117_0_gram23_right_eq box12117_0_gram24_checked box12117_0_gram25_checked

def box12117_0_gram21 : Tree 12 := .split 2 0x75b97596 5 11 (-143979828272048) box12117_0_gram22 box12117_0_gram23
private theorem box12117_0_gram21_checked : box12117_0_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram21_run box12117_0_gram21_left_eq box12117_0_gram21_right_eq box12117_0_gram22_checked box12117_0_gram23_checked

def box12117_0_gram13 : Tree 12 := .split 5 0x54bab5a8a8b5b8a5b495 5 9 (-61246738316794) box12117_0_gram14 box12117_0_gram21
private theorem box12117_0_gram13_checked : box12117_0_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram13_run box12117_0_gram13_left_eq box12117_0_gram13_right_eq box12117_0_gram14_checked box12117_0_gram21_checked

private theorem box12117_0_gram26_run : box12117_0_gram12_right.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram12_right :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram12_right

private def box12117_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram12_right 0 0 5 9 (-61246738316794) false).map Grid.toRows)
private def box12117_0_gram26_left : Option (Grid 12) := box12117_0_gram26_leftRows.map Grid.ofRows
private theorem box12117_0_gram26_left_eq : splitChild? row12117Orientation.signs box12117_0_gram12_right 0 0 5 9 (-61246738316794) false = box12117_0_gram26_left := by decide +kernel

private def box12117_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram12_right 0 0 5 9 (-61246738316794) true).map Grid.toRows)
private def box12117_0_gram26_right : Option (Grid 12) := box12117_0_gram26_rightRows.map Grid.ofRows
private theorem box12117_0_gram26_right_eq : splitChild? row12117Orientation.signs box12117_0_gram12_right 0 0 5 9 (-61246738316794) true = box12117_0_gram26_right := by decide +kernel

private theorem box12117_0_gram27_run : box12117_0_gram26_left.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram26_left :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram26_left

private def box12117_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram26_left 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box12117_0_gram27_left : Option (Grid 12) := box12117_0_gram27_leftRows.map Grid.ofRows
private theorem box12117_0_gram27_left_eq : splitChild? row12117Orientation.signs box12117_0_gram26_left 0 0 5 11 (-61246738316794) false = box12117_0_gram27_left := by decide +kernel

private def box12117_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram26_left 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box12117_0_gram27_right : Option (Grid 12) := box12117_0_gram27_rightRows.map Grid.ofRows
private theorem box12117_0_gram27_right_eq : splitChild? row12117Orientation.signs box12117_0_gram26_left 0 0 5 11 (-61246738316794) true = box12117_0_gram27_right := by decide +kernel

private def box12117_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram27_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_0_gram28_run0 : Option (Grid 12) := box12117_0_gram28_run0Rows.map Grid.ofRows
private theorem box12117_0_gram28_run0_eq : (box12117_0_gram27_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_0_gram28_run0 := by decide +kernel

private theorem box12117_0_gram28_run : box12117_0_gram27_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_0_gram28_run0 :=
  box12117_0_gram28_run0_eq

private def box12117_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram28_run0 0 0 5 9 (-85065168438236) false).map Grid.toRows)
private def box12117_0_gram28_left : Option (Grid 12) := box12117_0_gram28_leftRows.map Grid.ofRows
private theorem box12117_0_gram28_left_eq : splitChild? row12117Orientation.signs box12117_0_gram28_run0 0 0 5 9 (-85065168438236) false = box12117_0_gram28_left := by decide +kernel

private def box12117_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram28_run0 0 0 5 9 (-85065168438236) true).map Grid.toRows)
private def box12117_0_gram28_right : Option (Grid 12) := box12117_0_gram28_rightRows.map Grid.ofRows
private theorem box12117_0_gram28_right_eq : splitChild? row12117Orientation.signs box12117_0_gram28_run0 0 0 5 9 (-85065168438236) true = box12117_0_gram28_right := by decide +kernel

private theorem box12117_0_gram29_run : box12117_0_gram28_left.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram28_left :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram28_left

private def box12117_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram28_left 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box12117_0_gram29_left : Option (Grid 12) := box12117_0_gram29_leftRows.map Grid.ofRows
private theorem box12117_0_gram29_left_eq : splitChild? row12117Orientation.signs box12117_0_gram28_left 0 0 5 11 (-85065168438236) false = box12117_0_gram29_left := by decide +kernel

private def box12117_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram28_left 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box12117_0_gram29_right : Option (Grid 12) := box12117_0_gram29_rightRows.map Grid.ofRows
private theorem box12117_0_gram29_right_eq : splitChild? row12117Orientation.signs box12117_0_gram28_left 0 0 5 11 (-85065168438236) true = box12117_0_gram29_right := by decide +kernel

private def box12117_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram29_left.bind (run row12117Orientation.signs 2 0x72b575b9))).map Grid.toRows)
private def box12117_0_gram30_run0 : Option (Grid 12) := box12117_0_gram30_run0Rows.map Grid.ofRows
private theorem box12117_0_gram30_run0_eq : (box12117_0_gram29_left.bind (run row12117Orientation.signs 2 0x72b575b9)) = box12117_0_gram30_run0 := by decide +kernel

private theorem box12117_0_gram30_run : box12117_0_gram29_left.bind (run row12117Orientation.signs 2 0x72b575b9) = box12117_0_gram30_run0 :=
  box12117_0_gram30_run0_eq

private def box12117_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram30_run0 0 0 5 9 (-96974383498957) false).map Grid.toRows)
private def box12117_0_gram30_left : Option (Grid 12) := box12117_0_gram30_leftRows.map Grid.ofRows
private theorem box12117_0_gram30_left_eq : splitChild? row12117Orientation.signs box12117_0_gram30_run0 0 0 5 9 (-96974383498957) false = box12117_0_gram30_left := by decide +kernel

private def box12117_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram30_run0 0 0 5 9 (-96974383498957) true).map Grid.toRows)
private def box12117_0_gram30_right : Option (Grid 12) := box12117_0_gram30_rightRows.map Grid.ofRows
private theorem box12117_0_gram30_right_eq : splitChild? row12117Orientation.signs box12117_0_gram30_run0 0 0 5 9 (-96974383498957) true = box12117_0_gram30_right := by decide +kernel

private def box12117_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram30_left.bind (run row12117Orientation.signs 15 0x6120219761a461949174605454ba65b974b9a197a7967296a9b592b5b495))).map Grid.toRows)
private def box12117_0_gram31_run0 : Option (Grid 12) := box12117_0_gram31_run0Rows.map Grid.ofRows
private theorem box12117_0_gram31_run0_eq : (box12117_0_gram30_left.bind (run row12117Orientation.signs 15 0x6120219761a461949174605454ba65b974b9a197a7967296a9b592b5b495)) = box12117_0_gram31_run0 := by decide +kernel

private theorem box12117_0_gram31_run : box12117_0_gram30_left.bind (run row12117Orientation.signs 15 0x6120219761a461949174605454ba65b974b9a197a7967296a9b592b5b495) = box12117_0_gram31_run0 :=
  box12117_0_gram31_run0_eq

def box12117_0_gram31 : Tree 12 := .close 15 0x6120219761a461949174605454ba65b974b9a197a7967296a9b592b5b495
private theorem box12117_0_gram31_checked : box12117_0_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram31_run (by decide +kernel)

private def box12117_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram30_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_0_gram32_run0 : Option (Grid 12) := box12117_0_gram32_run0Rows.map Grid.ofRows
private theorem box12117_0_gram32_run0_eq : (box12117_0_gram30_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_0_gram32_run0 := by decide +kernel

private theorem box12117_0_gram32_run : box12117_0_gram30_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_0_gram32_run0 :=
  box12117_0_gram32_run0_eq

private def box12117_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram32_run0 0 0 5 11 (-96974383498957) false).map Grid.toRows)
private def box12117_0_gram32_left : Option (Grid 12) := box12117_0_gram32_leftRows.map Grid.ofRows
private theorem box12117_0_gram32_left_eq : splitChild? row12117Orientation.signs box12117_0_gram32_run0 0 0 5 11 (-96974383498957) false = box12117_0_gram32_left := by decide +kernel

private def box12117_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram32_run0 0 0 5 11 (-96974383498957) true).map Grid.toRows)
private def box12117_0_gram32_right : Option (Grid 12) := box12117_0_gram32_rightRows.map Grid.ofRows
private theorem box12117_0_gram32_right_eq : splitChild? row12117Orientation.signs box12117_0_gram32_run0 0 0 5 11 (-96974383498957) true = box12117_0_gram32_right := by decide +kernel

private def box12117_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram32_left.bind (run row12117Orientation.signs 9 0x312021b7b1a4a1977296a9b5a7b592b5b495))).map Grid.toRows)
private def box12117_0_gram33_run0 : Option (Grid 12) := box12117_0_gram33_run0Rows.map Grid.ofRows
private theorem box12117_0_gram33_run0_eq : (box12117_0_gram32_left.bind (run row12117Orientation.signs 9 0x312021b7b1a4a1977296a9b5a7b592b5b495)) = box12117_0_gram33_run0 := by decide +kernel

private theorem box12117_0_gram33_run : box12117_0_gram32_left.bind (run row12117Orientation.signs 9 0x312021b7b1a4a1977296a9b5a7b592b5b495) = box12117_0_gram33_run0 :=
  box12117_0_gram33_run0_eq

def box12117_0_gram33 : Tree 12 := .close 9 0x312021b7b1a4a1977296a9b5a7b592b5b495
private theorem box12117_0_gram33_checked : box12117_0_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram33_run (by decide +kernel)

private def box12117_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram32_right.bind (run row12117Orientation.signs 20 0x321021b932b8b1a891a7a197b387879582959265b1a491a4a7b975b965b9a197a796a9b5b895b495))).map Grid.toRows)
private def box12117_0_gram34_run0 : Option (Grid 12) := box12117_0_gram34_run0Rows.map Grid.ofRows
private theorem box12117_0_gram34_run0_eq : (box12117_0_gram32_right.bind (run row12117Orientation.signs 20 0x321021b932b8b1a891a7a197b387879582959265b1a491a4a7b975b965b9a197a796a9b5b895b495)) = box12117_0_gram34_run0 := by decide +kernel

private theorem box12117_0_gram34_run : box12117_0_gram32_right.bind (run row12117Orientation.signs 20 0x321021b932b8b1a891a7a197b387879582959265b1a491a4a7b975b965b9a197a796a9b5b895b495) = box12117_0_gram34_run0 :=
  box12117_0_gram34_run0_eq

def box12117_0_gram34 : Tree 12 := .close 20 0x321021b932b8b1a891a7a197b387879582959265b1a491a4a7b975b965b9a197a796a9b5b895b495
private theorem box12117_0_gram34_checked : box12117_0_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram34_run (by decide +kernel)

def box12117_0_gram32 : Tree 12 := .split 1 0x7596 5 11 (-96974383498957) box12117_0_gram33 box12117_0_gram34
private theorem box12117_0_gram32_checked : box12117_0_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram32_run box12117_0_gram32_left_eq box12117_0_gram32_right_eq box12117_0_gram33_checked box12117_0_gram34_checked

def box12117_0_gram30 : Tree 12 := .split 2 0x72b575b9 5 9 (-96974383498957) box12117_0_gram31 box12117_0_gram32
private theorem box12117_0_gram30_checked : box12117_0_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram30_run box12117_0_gram30_left_eq box12117_0_gram30_right_eq box12117_0_gram31_checked box12117_0_gram32_checked

private def box12117_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram29_right.bind (run row12117Orientation.signs 10 0x8173a7b542a575b97596a2b565b9a2b8a8b582b5))).map Grid.toRows)
private def box12117_0_gram35_run0 : Option (Grid 12) := box12117_0_gram35_run0Rows.map Grid.ofRows
private theorem box12117_0_gram35_run0_eq : (box12117_0_gram29_right.bind (run row12117Orientation.signs 10 0x8173a7b542a575b97596a2b565b9a2b8a8b582b5)) = box12117_0_gram35_run0 := by decide +kernel

private theorem box12117_0_gram35_run : box12117_0_gram29_right.bind (run row12117Orientation.signs 10 0x8173a7b542a575b97596a2b565b9a2b8a8b582b5) = box12117_0_gram35_run0 :=
  box12117_0_gram35_run0_eq

private def box12117_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram35_run0 0 0 5 9 (-96974383498957) false).map Grid.toRows)
private def box12117_0_gram35_left : Option (Grid 12) := box12117_0_gram35_leftRows.map Grid.ofRows
private theorem box12117_0_gram35_left_eq : splitChild? row12117Orientation.signs box12117_0_gram35_run0 0 0 5 9 (-96974383498957) false = box12117_0_gram35_left := by decide +kernel

private def box12117_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram35_run0 0 0 5 9 (-96974383498957) true).map Grid.toRows)
private def box12117_0_gram35_right : Option (Grid 12) := box12117_0_gram35_rightRows.map Grid.ofRows
private theorem box12117_0_gram35_right_eq : splitChild? row12117Orientation.signs box12117_0_gram35_run0 0 0 5 9 (-96974383498957) true = box12117_0_gram35_right := by decide +kernel

private def box12117_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram35_left.bind (run row12117Orientation.signs 22 0xb152514242512130321021b8b1a85198a1975197a7b542b5b1a491a451a454ba75b9a197a9b582b5b895b495))).map Grid.toRows)
private def box12117_0_gram36_run0 : Option (Grid 12) := box12117_0_gram36_run0Rows.map Grid.ofRows
private theorem box12117_0_gram36_run0_eq : (box12117_0_gram35_left.bind (run row12117Orientation.signs 22 0xb152514242512130321021b8b1a85198a1975197a7b542b5b1a491a451a454ba75b9a197a9b582b5b895b495)) = box12117_0_gram36_run0 := by decide +kernel

private theorem box12117_0_gram36_run : box12117_0_gram35_left.bind (run row12117Orientation.signs 22 0xb152514242512130321021b8b1a85198a1975197a7b542b5b1a491a451a454ba75b9a197a9b582b5b895b495) = box12117_0_gram36_run0 :=
  box12117_0_gram36_run0_eq

def box12117_0_gram36 : Tree 12 := .close 22 0xb152514242512130321021b8b1a85198a1975197a7b542b5b1a491a451a454ba75b9a197a9b582b5b895b495
private theorem box12117_0_gram36_checked : box12117_0_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram36_run (by decide +kernel)

private def box12117_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram35_right.bind (run row12117Orientation.signs 17 0x312032b82197b3879276879582957295926591a475b965b9a197a187a9b5a8b5b895))).map Grid.toRows)
private def box12117_0_gram37_run0 : Option (Grid 12) := box12117_0_gram37_run0Rows.map Grid.ofRows
private theorem box12117_0_gram37_run0_eq : (box12117_0_gram35_right.bind (run row12117Orientation.signs 17 0x312032b82197b3879276879582957295926591a475b965b9a197a187a9b5a8b5b895)) = box12117_0_gram37_run0 := by decide +kernel

private theorem box12117_0_gram37_run : box12117_0_gram35_right.bind (run row12117Orientation.signs 17 0x312032b82197b3879276879582957295926591a475b965b9a197a187a9b5a8b5b895) = box12117_0_gram37_run0 :=
  box12117_0_gram37_run0_eq

def box12117_0_gram37 : Tree 12 := .close 17 0x312032b82197b3879276879582957295926591a475b965b9a197a187a9b5a8b5b895
private theorem box12117_0_gram37_checked : box12117_0_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram37_run (by decide +kernel)

def box12117_0_gram35 : Tree 12 := .split 10 0x8173a7b542a575b97596a2b565b9a2b8a8b582b5 5 9 (-96974383498957) box12117_0_gram36 box12117_0_gram37
private theorem box12117_0_gram35_checked : box12117_0_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram35_run box12117_0_gram35_left_eq box12117_0_gram35_right_eq box12117_0_gram36_checked box12117_0_gram37_checked

def box12117_0_gram29 : Tree 12 := .split 0 0x0 5 11 (-85065168438236) box12117_0_gram30 box12117_0_gram35
private theorem box12117_0_gram29_checked : box12117_0_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram29_run box12117_0_gram29_left_eq box12117_0_gram29_right_eq box12117_0_gram30_checked box12117_0_gram35_checked

private def box12117_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram28_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_0_gram38_run0 : Option (Grid 12) := box12117_0_gram38_run0Rows.map Grid.ofRows
private theorem box12117_0_gram38_run0_eq : (box12117_0_gram28_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_0_gram38_run0 := by decide +kernel

private theorem box12117_0_gram38_run : box12117_0_gram28_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_0_gram38_run0 :=
  box12117_0_gram38_run0_eq

private def box12117_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram38_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box12117_0_gram38_left : Option (Grid 12) := box12117_0_gram38_leftRows.map Grid.ofRows
private theorem box12117_0_gram38_left_eq : splitChild? row12117Orientation.signs box12117_0_gram38_run0 0 0 5 11 (-85065168438236) false = box12117_0_gram38_left := by decide +kernel

private def box12117_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram38_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box12117_0_gram38_right : Option (Grid 12) := box12117_0_gram38_rightRows.map Grid.ofRows
private theorem box12117_0_gram38_right_eq : splitChild? row12117Orientation.signs box12117_0_gram38_run0 0 0 5 11 (-85065168438236) true = box12117_0_gram38_right := by decide +kernel

private def box12117_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram38_left.bind (run row12117Orientation.signs 24 0x70437431403143104065705474835062403143104065605450626054506284a687958695605454ba75b965b9a8b5b495))).map Grid.toRows)
private def box12117_0_gram39_run0 : Option (Grid 12) := box12117_0_gram39_run0Rows.map Grid.ofRows
private theorem box12117_0_gram39_run0_eq : (box12117_0_gram38_left.bind (run row12117Orientation.signs 24 0x70437431403143104065705474835062403143104065605450626054506284a687958695605454ba75b965b9a8b5b495)) = box12117_0_gram39_run0 := by decide +kernel

private theorem box12117_0_gram39_run : box12117_0_gram38_left.bind (run row12117Orientation.signs 24 0x70437431403143104065705474835062403143104065605450626054506284a687958695605454ba75b965b9a8b5b495) = box12117_0_gram39_run0 :=
  box12117_0_gram39_run0_eq

def box12117_0_gram39 : Tree 12 := .close 24 0x70437431403143104065705474835062403143104065605450626054506284a687958695605454ba75b965b9a8b5b495
private theorem box12117_0_gram39_checked : box12117_0_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram39_run (by decide +kernel)

private def box12117_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram38_right.bind (run row12117Orientation.signs 32 0xb1525142b13242512130321042b95197219792767295b1a491a451a4a194b197a18742a6a9769276a7b572b5729591759265517375b965b953b8a2b8a8b582b5b895))).map Grid.toRows)
private def box12117_0_gram40_run0 : Option (Grid 12) := box12117_0_gram40_run0Rows.map Grid.ofRows
private theorem box12117_0_gram40_run0_eq : (box12117_0_gram38_right.bind (run row12117Orientation.signs 32 0xb1525142b13242512130321042b95197219792767295b1a491a451a4a194b197a18742a6a9769276a7b572b5729591759265517375b965b953b8a2b8a8b582b5b895)) = box12117_0_gram40_run0 := by decide +kernel

private def box12117_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram40_run0.bind (run row12117Orientation.signs 1 0xb152))).map Grid.toRows)
private def box12117_0_gram40_run32 : Option (Grid 12) := box12117_0_gram40_run32Rows.map Grid.ofRows
private theorem box12117_0_gram40_run32_eq : (box12117_0_gram40_run0.bind (run row12117Orientation.signs 1 0xb152)) = box12117_0_gram40_run32 := by decide +kernel

private theorem box12117_0_gram40_run : box12117_0_gram38_right.bind (run row12117Orientation.signs 33 0xb1525142b13242512130321042b95197219792767295b1a491a451a4a194b197a18742a6a9769276a7b572b5729591759265517375b965b953b8a2b8a8b582b5b895) = box12117_0_gram40_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0xb1525142b13242512130321042b95197219792767295b1a491a451a4a194b197a18742a6a9769276a7b572b5729591759265517375b965b953b8a2b8a8b582b5b895 box12117_0_gram40_run0_eq (box12117_0_gram40_run32_eq)

def box12117_0_gram40 : Tree 12 := .close 33 0xb1525142b13242512130321042b95197219792767295b1a491a451a4a194b197a18742a6a9769276a7b572b5729591759265517375b965b953b8a2b8a8b582b5b895
private theorem box12117_0_gram40_checked : box12117_0_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram40_run (by decide +kernel)

def box12117_0_gram38 : Tree 12 := .split 1 0x7596 5 11 (-85065168438236) box12117_0_gram39 box12117_0_gram40
private theorem box12117_0_gram38_checked : box12117_0_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram38_run box12117_0_gram38_left_eq box12117_0_gram38_right_eq box12117_0_gram39_checked box12117_0_gram40_checked

def box12117_0_gram28 : Tree 12 := .split 2 0x54bab495 5 9 (-85065168438236) box12117_0_gram29 box12117_0_gram38
private theorem box12117_0_gram28_checked : box12117_0_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram28_run box12117_0_gram28_left_eq box12117_0_gram28_right_eq box12117_0_gram29_checked box12117_0_gram38_checked

private def box12117_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram27_right.bind (run row12117Orientation.signs 32 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132613221303210b19761979175b194a194517353b2759291722130512032102197729692b59276729592767295927672959276729575b97596928565b9a9b582b5))).map Grid.toRows)
private def box12117_0_gram41_run0 : Option (Grid 12) := box12117_0_gram41_run0Rows.map Grid.ofRows
private theorem box12117_0_gram41_run0_eq : (box12117_0_gram27_right.bind (run row12117Orientation.signs 32 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132613221303210b19761979175b194a194517353b2759291722130512032102197729692b59276729592767295927672959276729575b97596928565b9a9b582b5)) = box12117_0_gram41_run0 := by decide +kernel

private def box12117_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram41_run0.bind (run row12117Orientation.signs 18 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132))).map Grid.toRows)
private def box12117_0_gram41_run32 : Option (Grid 12) := box12117_0_gram41_run32Rows.map Grid.ofRows
private theorem box12117_0_gram41_run32_eq : (box12117_0_gram41_run0.bind (run row12117Orientation.signs 18 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132)) = box12117_0_gram41_run32 := by decide +kernel

private theorem box12117_0_gram41_run : box12117_0_gram27_right.bind (run row12117Orientation.signs 50 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132613221303210b19761979175b194a194517353b2759291722130512032102197729692b59276729592767295927672959276729575b97596928565b9a9b582b5) = box12117_0_gram41_run32 :=
  run_from_eq row12117Orientation.signs 32 18 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132613221303210b19761979175b194a194517353b2759291722130512032102197729692b59276729592767295927672959276729575b97596928565b9a9b582b5 box12117_0_gram41_run0_eq (box12117_0_gram41_run32_eq)

def box12117_0_gram41 : Tree 12 := .close 50 0xb19771b5b1a59175a19491b251b2b15275315197b1a4a1645183517353b281b2b382b132613221303210b19761979175b194a194517353b2759291722130512032102197729692b59276729592767295927672959276729575b97596928565b9a9b582b5
private theorem box12117_0_gram41_checked : box12117_0_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram41_run (by decide +kernel)

def box12117_0_gram27 : Tree 12 := .split 0 0x0 5 11 (-61246738316794) box12117_0_gram28 box12117_0_gram41
private theorem box12117_0_gram27_checked : box12117_0_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram27_run box12117_0_gram27_left_eq box12117_0_gram27_right_eq box12117_0_gram28_checked box12117_0_gram41_checked

private def box12117_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram26_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_0_gram42_run0 : Option (Grid 12) := box12117_0_gram42_run0Rows.map Grid.ofRows
private theorem box12117_0_gram42_run0_eq : (box12117_0_gram26_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_0_gram42_run0 := by decide +kernel

private theorem box12117_0_gram42_run : box12117_0_gram26_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_0_gram42_run0 :=
  box12117_0_gram42_run0_eq

private def box12117_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram42_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box12117_0_gram42_left : Option (Grid 12) := box12117_0_gram42_leftRows.map Grid.ofRows
private theorem box12117_0_gram42_left_eq : splitChild? row12117Orientation.signs box12117_0_gram42_run0 0 0 5 11 (-61246738316794) false = box12117_0_gram42_left := by decide +kernel

private def box12117_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram42_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box12117_0_gram42_right : Option (Grid 12) := box12117_0_gram42_rightRows.map Grid.ofRows
private theorem box12117_0_gram42_right_eq : splitChild? row12117Orientation.signs box12117_0_gram42_run0 0 0 5 11 (-61246738316794) true = box12117_0_gram42_right := by decide +kernel

private def box12117_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram42_left.bind (run row12117Orientation.signs 1 0xa8b5))).map Grid.toRows)
private def box12117_0_gram43_run0 : Option (Grid 12) := box12117_0_gram43_run0Rows.map Grid.ofRows
private theorem box12117_0_gram43_run0_eq : (box12117_0_gram42_left.bind (run row12117Orientation.signs 1 0xa8b5)) = box12117_0_gram43_run0 := by decide +kernel

private theorem box12117_0_gram43_run : box12117_0_gram42_left.bind (run row12117Orientation.signs 1 0xa8b5) = box12117_0_gram43_run0 :=
  box12117_0_gram43_run0_eq

private def box12117_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram43_run0 0 0 5 9 (-37428308195352) false).map Grid.toRows)
private def box12117_0_gram43_left : Option (Grid 12) := box12117_0_gram43_leftRows.map Grid.ofRows
private theorem box12117_0_gram43_left_eq : splitChild? row12117Orientation.signs box12117_0_gram43_run0 0 0 5 9 (-37428308195352) false = box12117_0_gram43_left := by decide +kernel

private def box12117_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram43_run0 0 0 5 9 (-37428308195352) true).map Grid.toRows)
private def box12117_0_gram43_right : Option (Grid 12) := box12117_0_gram43_rightRows.map Grid.ofRows
private theorem box12117_0_gram43_right_eq : splitChild? row12117Orientation.signs box12117_0_gram43_run0 0 0 5 9 (-37428308195352) true = box12117_0_gram43_right := by decide +kernel

private theorem box12117_0_gram44_run : box12117_0_gram43_left.bind (run row12117Orientation.signs 0 0x0) = box12117_0_gram43_left :=
  run_from_zero row12117Orientation.signs 0 box12117_0_gram43_left

private def box12117_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram43_left 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box12117_0_gram44_left : Option (Grid 12) := box12117_0_gram44_leftRows.map Grid.ofRows
private theorem box12117_0_gram44_left_eq : splitChild? row12117Orientation.signs box12117_0_gram43_left 0 0 5 11 (-85065168438236) false = box12117_0_gram44_left := by decide +kernel

private def box12117_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_0_gram43_left 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box12117_0_gram44_right : Option (Grid 12) := box12117_0_gram44_rightRows.map Grid.ofRows
private theorem box12117_0_gram44_right_eq : splitChild? row12117Orientation.signs box12117_0_gram43_left 0 0 5 11 (-85065168438236) true = box12117_0_gram44_right := by decide +kernel

private def box12117_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram44_left.bind (run row12117Orientation.signs 16 0x519881a751a7a197519791a451a4a194a187a976a7b59175517375b953b8a8b5))).map Grid.toRows)
private def box12117_0_gram45_run0 : Option (Grid 12) := box12117_0_gram45_run0Rows.map Grid.ofRows
private theorem box12117_0_gram45_run0_eq : (box12117_0_gram44_left.bind (run row12117Orientation.signs 16 0x519881a751a7a197519791a451a4a194a187a976a7b59175517375b953b8a8b5)) = box12117_0_gram45_run0 := by decide +kernel

private theorem box12117_0_gram45_run : box12117_0_gram44_left.bind (run row12117Orientation.signs 16 0x519881a751a7a197519791a451a4a194a187a976a7b59175517375b953b8a8b5) = box12117_0_gram45_run0 :=
  box12117_0_gram45_run0_eq

def box12117_0_gram45 : Tree 12 := .close 16 0x519881a751a7a197519791a451a4a194a187a976a7b59175517375b953b8a8b5
private theorem box12117_0_gram45_checked : box12117_0_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box12117_0_gram45_run (by decide +kernel)

private def box12117_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram44_right.bind (run row12117Orientation.signs 14 0x719292717231213032102197927672959175926551a4517375b965b9))).map Grid.toRows)
private def box12117_0_gram46_run0 : Option (Grid 12) := box12117_0_gram46_run0Rows.map Grid.ofRows
private theorem box12117_0_gram46_run0_eq : (box12117_0_gram44_right.bind (run row12117Orientation.signs 14 0x719292717231213032102197927672959175926551a4517375b965b9)) = box12117_0_gram46_run0 := by decide +kernel

private theorem box12117_0_gram46_run : box12117_0_gram44_right.bind (run row12117Orientation.signs 14 0x719292717231213032102197927672959175926551a4517375b965b9) = box12117_0_gram46_run0 :=
  box12117_0_gram46_run0_eq

def box12117_0_gram46 : Tree 12 := .close 14 0x719292717231213032102197927672959175926551a4517375b965b9
private theorem box12117_0_gram46_checked : box12117_0_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram46_run (by decide +kernel)

def box12117_0_gram44 : Tree 12 := .split 0 0x0 5 11 (-85065168438236) box12117_0_gram45 box12117_0_gram46
private theorem box12117_0_gram44_checked : box12117_0_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram43_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram44_run box12117_0_gram44_left_eq box12117_0_gram44_right_eq box12117_0_gram45_checked box12117_0_gram46_checked

private def box12117_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram43_right.bind (run row12117Orientation.signs 13 0x8197917591a451a4817351735398a187a7b58795937575b97598))).map Grid.toRows)
private def box12117_0_gram47_run0 : Option (Grid 12) := box12117_0_gram47_run0Rows.map Grid.ofRows
private theorem box12117_0_gram47_run0_eq : (box12117_0_gram43_right.bind (run row12117Orientation.signs 13 0x8197917591a451a4817351735398a187a7b58795937575b97598)) = box12117_0_gram47_run0 := by decide +kernel

private theorem box12117_0_gram47_run : box12117_0_gram43_right.bind (run row12117Orientation.signs 13 0x8197917591a451a4817351735398a187a7b58795937575b97598) = box12117_0_gram47_run0 :=
  box12117_0_gram47_run0_eq

def box12117_0_gram47 : Tree 12 := .close 13 0x8197917591a451a4817351735398a187a7b58795937575b97598
private theorem box12117_0_gram47_checked : box12117_0_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram47_run (by decide +kernel)

def box12117_0_gram43 : Tree 12 := .split 1 0xa8b5 5 9 (-37428308195352) box12117_0_gram44 box12117_0_gram47
private theorem box12117_0_gram43_checked : box12117_0_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram42_left = true :=
  Tree.checkToFrom_split_eq box12117_0_gram43_run box12117_0_gram43_left_eq box12117_0_gram43_right_eq box12117_0_gram44_checked box12117_0_gram47_checked

private def box12117_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_0_gram42_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5))).map Grid.toRows)
private def box12117_0_gram48_run0 : Option (Grid 12) := box12117_0_gram48_run0Rows.map Grid.ofRows
private theorem box12117_0_gram48_run0_eq : (box12117_0_gram42_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5)) = box12117_0_gram48_run0 := by decide +kernel

private theorem box12117_0_gram48_run : box12117_0_gram42_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5) = box12117_0_gram48_run0 :=
  box12117_0_gram48_run0_eq

def box12117_0_gram48 : Tree 12 := .close 6 0x31202197729692b5928582b5
private theorem box12117_0_gram48_checked : box12117_0_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_0_gram48_run (by decide +kernel)

def box12117_0_gram42 : Tree 12 := .split 1 0x7596 5 11 (-61246738316794) box12117_0_gram43 box12117_0_gram48
private theorem box12117_0_gram42_checked : box12117_0_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram42_run box12117_0_gram42_left_eq box12117_0_gram42_right_eq box12117_0_gram43_checked box12117_0_gram48_checked

def box12117_0_gram26 : Tree 12 := .split 0 0x0 5 9 (-61246738316794) box12117_0_gram27 box12117_0_gram42
private theorem box12117_0_gram26_checked : box12117_0_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram26_run box12117_0_gram26_left_eq box12117_0_gram26_right_eq box12117_0_gram27_checked box12117_0_gram42_checked

def box12117_0_gram12 : Tree 12 := .split 6 0x431040314310403143104031 5 11 (-108883598559678) box12117_0_gram13 box12117_0_gram26
private theorem box12117_0_gram12_checked : box12117_0_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_0_gram12_run box12117_0_gram12_left_eq box12117_0_gram12_right_eq box12117_0_gram13_checked box12117_0_gram26_checked

def box12117_0_gram0 : Tree 12 := .split 13 0x2130321087b37083437121303210b387b4a67496a96487b32130 5 9 (-108883598559678) box12117_0_gram1 box12117_0_gram12
private theorem box12117_0_gram0_checked : box12117_0_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_0_start = true :=
  Tree.checkToFrom_split_eq box12117_0_gram0_run box12117_0_gram0_left_eq box12117_0_gram0_right_eq box12117_0_gram1_checked box12117_0_gram12_checked

def box12117_0 : CoherenceTree 12 := .box box12117_0_gram0

theorem box12117_0_checked : box12117_0.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12117_0_gram0)
    box12117_0_start_eq box12117_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
