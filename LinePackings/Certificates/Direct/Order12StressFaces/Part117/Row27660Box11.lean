module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27660_11_start : Option (Grid 12) := box27660_11_startRows.map Grid.ofRows
private theorem box27660_11_start_eq : (some (angleStart row27660Pattern row27660Cuts (207851678114774, 208221114021707))) = box27660_11_start := by decide +kernel

private def box27660_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_start.bind (run row27660Orientation.signs 6 0xb398b5a2a152438185315021))).map Grid.toRows)
private def box27660_11_gram0_run0 : Option (Grid 12) := box27660_11_gram0_run0Rows.map Grid.ofRows
private theorem box27660_11_gram0_run0_eq : (box27660_11_start.bind (run row27660Orientation.signs 6 0xb398b5a2a152438185315021)) = box27660_11_gram0_run0 := by decide +kernel

private theorem box27660_11_gram0_run : box27660_11_start.bind (run row27660Orientation.signs 6 0xb398b5a2a152438185315021) = box27660_11_gram0_run0 :=
  box27660_11_gram0_run0_eq

private def box27660_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram0_run0 0 0 1 7 (-116858542213403) false).map Grid.toRows)
private def box27660_11_gram0_left : Option (Grid 12) := box27660_11_gram0_leftRows.map Grid.ofRows
private theorem box27660_11_gram0_left_eq : splitChild? row27660Orientation.signs box27660_11_gram0_run0 0 0 1 7 (-116858542213403) false = box27660_11_gram0_left := by decide +kernel

private def box27660_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram0_run0 0 0 1 7 (-116858542213403) true).map Grid.toRows)
private def box27660_11_gram0_right : Option (Grid 12) := box27660_11_gram0_rightRows.map Grid.ofRows
private theorem box27660_11_gram0_right_eq : splitChild? row27660Orientation.signs box27660_11_gram0_run0 0 0 1 7 (-116858542213403) true = box27660_11_gram0_right := by decide +kernel

private def box27660_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_11_gram1_run0 : Option (Grid 12) := box27660_11_gram1_run0Rows.map Grid.ofRows
private theorem box27660_11_gram1_run0_eq : (box27660_11_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_11_gram1_run0 := by decide +kernel

private theorem box27660_11_gram1_run : box27660_11_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_11_gram1_run0 :=
  box27660_11_gram1_run0_eq

private def box27660_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram1_run0 0 0 3 4 (131280148111517) false).map Grid.toRows)
private def box27660_11_gram1_left : Option (Grid 12) := box27660_11_gram1_leftRows.map Grid.ofRows
private theorem box27660_11_gram1_left_eq : splitChild? row27660Orientation.signs box27660_11_gram1_run0 0 0 3 4 (131280148111517) false = box27660_11_gram1_left := by decide +kernel

private def box27660_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram1_run0 0 0 3 4 (131280148111517) true).map Grid.toRows)
private def box27660_11_gram1_right : Option (Grid 12) := box27660_11_gram1_rightRows.map Grid.ofRows
private theorem box27660_11_gram1_right_eq : splitChild? row27660Orientation.signs box27660_11_gram1_run0 0 0 3 4 (131280148111517) true = box27660_11_gram1_right := by decide +kernel

private def box27660_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram1_left.bind (run row27660Orientation.signs 22 0x4381502121808230321021808230321082b78741849071948193914380434381408121508193914380435043))).map Grid.toRows)
private def box27660_11_gram2_run0 : Option (Grid 12) := box27660_11_gram2_run0Rows.map Grid.ofRows
private theorem box27660_11_gram2_run0_eq : (box27660_11_gram1_left.bind (run row27660Orientation.signs 22 0x4381502121808230321021808230321082b78741849071948193914380434381408121508193914380435043)) = box27660_11_gram2_run0 := by decide +kernel

private theorem box27660_11_gram2_run : box27660_11_gram1_left.bind (run row27660Orientation.signs 22 0x4381502121808230321021808230321082b78741849071948193914380434381408121508193914380435043) = box27660_11_gram2_run0 :=
  box27660_11_gram2_run0_eq

private def box27660_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram2_run0 0 0 1 7 (-156974990058185) false).map Grid.toRows)
private def box27660_11_gram2_left : Option (Grid 12) := box27660_11_gram2_leftRows.map Grid.ofRows
private theorem box27660_11_gram2_left_eq : splitChild? row27660Orientation.signs box27660_11_gram2_run0 0 0 1 7 (-156974990058185) false = box27660_11_gram2_left := by decide +kernel

private def box27660_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram2_run0 0 0 1 7 (-156974990058185) true).map Grid.toRows)
private def box27660_11_gram2_right : Option (Grid 12) := box27660_11_gram2_rightRows.map Grid.ofRows
private theorem box27660_11_gram2_right_eq : splitChild? row27660Orientation.signs box27660_11_gram2_run0 0 0 1 7 (-156974990058185) true = box27660_11_gram2_right := by decide +kernel

private def box27660_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430))).map Grid.toRows)
private def box27660_11_gram3_run0 : Option (Grid 12) := box27660_11_gram3_run0Rows.map Grid.ofRows
private theorem box27660_11_gram3_run0_eq : (box27660_11_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430)) = box27660_11_gram3_run0 := by decide +kernel

private theorem box27660_11_gram3_run : box27660_11_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430) = box27660_11_gram3_run0 :=
  box27660_11_gram3_run0_eq

def box27660_11_gram3 : Tree 12 := .close 4 0x5174715454715430
private theorem box27660_11_gram3_checked : box27660_11_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram3_run (by decide +kernel)

private def box27660_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram2_right.bind (run row27660Orientation.signs 30 0xb084b054b083b453b5435043b3848490b398b9848043b0714031849043505430b175b543804350434031502121804350504354718271543082303210))).map Grid.toRows)
private def box27660_11_gram4_run0 : Option (Grid 12) := box27660_11_gram4_run0Rows.map Grid.ofRows
private theorem box27660_11_gram4_run0_eq : (box27660_11_gram2_right.bind (run row27660Orientation.signs 30 0xb084b054b083b453b5435043b3848490b398b9848043b0714031849043505430b175b543804350434031502121804350504354718271543082303210)) = box27660_11_gram4_run0 := by decide +kernel

private theorem box27660_11_gram4_run : box27660_11_gram2_right.bind (run row27660Orientation.signs 30 0xb084b054b083b453b5435043b3848490b398b9848043b0714031849043505430b175b543804350434031502121804350504354718271543082303210) = box27660_11_gram4_run0 :=
  box27660_11_gram4_run0_eq

def box27660_11_gram4 : Tree 12 := .close 30 0xb084b054b083b453b5435043b3848490b398b9848043b0714031849043505430b175b543804350434031502121804350504354718271543082303210
private theorem box27660_11_gram4_checked : box27660_11_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram4_run (by decide +kernel)

def box27660_11_gram2 : Tree 12 := .split 22 0x4381502121808230321021808230321082b78741849071948193914380434381408121508193914380435043 1 7 (-156974990058185) box27660_11_gram3 box27660_11_gram4
private theorem box27660_11_gram2_checked : box27660_11_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram2_run box27660_11_gram2_left_eq box27660_11_gram2_right_eq box27660_11_gram3_checked box27660_11_gram4_checked

private theorem box27660_11_gram5_run : box27660_11_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_11_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_11_gram1_right

private def box27660_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram1_right 0 0 1 7 (-162539828117555) false).map Grid.toRows)
private def box27660_11_gram5_left : Option (Grid 12) := box27660_11_gram5_leftRows.map Grid.ofRows
private theorem box27660_11_gram5_left_eq : splitChild? row27660Orientation.signs box27660_11_gram1_right 0 0 1 7 (-162539828117555) false = box27660_11_gram5_left := by decide +kernel

private def box27660_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram1_right 0 0 1 7 (-162539828117555) true).map Grid.toRows)
private def box27660_11_gram5_right : Option (Grid 12) := box27660_11_gram5_rightRows.map Grid.ofRows
private theorem box27660_11_gram5_right_eq : splitChild? row27660Orientation.signs box27660_11_gram1_right 0 0 1 7 (-162539828117555) true = box27660_11_gram5_right := by decide +kernel

private def box27660_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram5_left.bind (run row27660Orientation.signs 7 0xb0715021b1a5a175217554718741))).map Grid.toRows)
private def box27660_11_gram6_run0 : Option (Grid 12) := box27660_11_gram6_run0Rows.map Grid.ofRows
private theorem box27660_11_gram6_run0_eq : (box27660_11_gram5_left.bind (run row27660Orientation.signs 7 0xb0715021b1a5a175217554718741)) = box27660_11_gram6_run0 := by decide +kernel

private theorem box27660_11_gram6_run : box27660_11_gram5_left.bind (run row27660Orientation.signs 7 0xb0715021b1a5a175217554718741) = box27660_11_gram6_run0 :=
  box27660_11_gram6_run0_eq

private def box27660_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram6_run0 0 0 3 4 (169750631066612) false).map Grid.toRows)
private def box27660_11_gram6_left : Option (Grid 12) := box27660_11_gram6_leftRows.map Grid.ofRows
private theorem box27660_11_gram6_left_eq : splitChild? row27660Orientation.signs box27660_11_gram6_run0 0 0 3 4 (169750631066612) false = box27660_11_gram6_left := by decide +kernel

private def box27660_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram6_run0 0 0 3 4 (169750631066612) true).map Grid.toRows)
private def box27660_11_gram6_right : Option (Grid 12) := box27660_11_gram6_rightRows.map Grid.ofRows
private theorem box27660_11_gram6_right_eq : splitChild? row27660Orientation.signs box27660_11_gram6_run0 0 0 3 4 (169750631066612) true = box27660_11_gram6_right := by decide +kernel

private def box27660_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram6_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b05484938043b07270414031))).map Grid.toRows)
private def box27660_11_gram7_run0 : Option (Grid 12) := box27660_11_gram7_run0Rows.map Grid.ofRows
private theorem box27660_11_gram7_run0_eq : (box27660_11_gram6_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b05484938043b07270414031)) = box27660_11_gram7_run0 := by decide +kernel

private theorem box27660_11_gram7_run : box27660_11_gram6_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b05484938043b07270414031) = box27660_11_gram7_run0 :=
  box27660_11_gram7_run0_eq

def box27660_11_gram7 : Tree 12 := .close 9 0x80b780b4b084b05484938043b07270414031
private theorem box27660_11_gram7_checked : box27660_11_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram7_run (by decide +kernel)

private def box27660_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram6_right.bind (run row27660Orientation.signs 12 0x42972197b1a5a175a7219270974071408493914370414031))).map Grid.toRows)
private def box27660_11_gram8_run0 : Option (Grid 12) := box27660_11_gram8_run0Rows.map Grid.ofRows
private theorem box27660_11_gram8_run0_eq : (box27660_11_gram6_right.bind (run row27660Orientation.signs 12 0x42972197b1a5a175a7219270974071408493914370414031)) = box27660_11_gram8_run0 := by decide +kernel

private theorem box27660_11_gram8_run : box27660_11_gram6_right.bind (run row27660Orientation.signs 12 0x42972197b1a5a175a7219270974071408493914370414031) = box27660_11_gram8_run0 :=
  box27660_11_gram8_run0_eq

private def box27660_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram8_run0 0 0 1 7 (-182328404573070) false).map Grid.toRows)
private def box27660_11_gram8_left : Option (Grid 12) := box27660_11_gram8_leftRows.map Grid.ofRows
private theorem box27660_11_gram8_left_eq : splitChild? row27660Orientation.signs box27660_11_gram8_run0 0 0 1 7 (-182328404573070) false = box27660_11_gram8_left := by decide +kernel

private def box27660_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram8_run0 0 0 1 7 (-182328404573070) true).map Grid.toRows)
private def box27660_11_gram8_right : Option (Grid 12) := box27660_11_gram8_rightRows.map Grid.ofRows
private theorem box27660_11_gram8_right_eq : splitChild? row27660Orientation.signs box27660_11_gram8_run0 0 0 1 7 (-182328404573070) true = box27660_11_gram8_right := by decide +kernel

private def box27660_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram8_left.bind (run row27660Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27660_11_gram9_run0 : Option (Grid 12) := box27660_11_gram9_run0Rows.map Grid.ofRows
private theorem box27660_11_gram9_run0_eq : (box27660_11_gram8_left.bind (run row27660Orientation.signs 1 0x7210)) = box27660_11_gram9_run0 := by decide +kernel

private theorem box27660_11_gram9_run : box27660_11_gram8_left.bind (run row27660Orientation.signs 1 0x7210) = box27660_11_gram9_run0 :=
  box27660_11_gram9_run0_eq

def box27660_11_gram9 : Tree 12 := .close 1 0x7210
private theorem box27660_11_gram9_checked : box27660_11_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram9_run (by decide +kernel)

private def box27660_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram8_right.bind (run row27660Orientation.signs 15 0x73b8b375b584b5a2b271854185b7b1758793b5425471b271427187417341))).map Grid.toRows)
private def box27660_11_gram10_run0 : Option (Grid 12) := box27660_11_gram10_run0Rows.map Grid.ofRows
private theorem box27660_11_gram10_run0_eq : (box27660_11_gram8_right.bind (run row27660Orientation.signs 15 0x73b8b375b584b5a2b271854185b7b1758793b5425471b271427187417341)) = box27660_11_gram10_run0 := by decide +kernel

private theorem box27660_11_gram10_run : box27660_11_gram8_right.bind (run row27660Orientation.signs 15 0x73b8b375b584b5a2b271854185b7b1758793b5425471b271427187417341) = box27660_11_gram10_run0 :=
  box27660_11_gram10_run0_eq

def box27660_11_gram10 : Tree 12 := .close 15 0x73b8b375b584b5a2b271854185b7b1758793b5425471b271427187417341
private theorem box27660_11_gram10_checked : box27660_11_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram10_run (by decide +kernel)

def box27660_11_gram8 : Tree 12 := .split 12 0x42972197b1a5a175a7219270974071408493914370414031 1 7 (-182328404573070) box27660_11_gram9 box27660_11_gram10
private theorem box27660_11_gram8_checked : box27660_11_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram8_run box27660_11_gram8_left_eq box27660_11_gram8_right_eq box27660_11_gram9_checked box27660_11_gram10_checked

def box27660_11_gram6 : Tree 12 := .split 7 0xb0715021b1a5a175217554718741 3 4 (169750631066612) box27660_11_gram7 box27660_11_gram8
private theorem box27660_11_gram6_checked : box27660_11_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram6_run box27660_11_gram6_left_eq box27660_11_gram6_right_eq box27660_11_gram7_checked box27660_11_gram8_checked

private def box27660_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram5_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_11_gram11_run0 : Option (Grid 12) := box27660_11_gram11_run0Rows.map Grid.ofRows
private theorem box27660_11_gram11_run0_eq : (box27660_11_gram5_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_11_gram11_run0 := by decide +kernel

private theorem box27660_11_gram11_run : box27660_11_gram5_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_11_gram11_run0 :=
  box27660_11_gram11_run0_eq

private def box27660_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram11_run0 0 0 3 4 (169750631066612) false).map Grid.toRows)
private def box27660_11_gram11_left : Option (Grid 12) := box27660_11_gram11_leftRows.map Grid.ofRows
private theorem box27660_11_gram11_left_eq : splitChild? row27660Orientation.signs box27660_11_gram11_run0 0 0 3 4 (169750631066612) false = box27660_11_gram11_left := by decide +kernel

private def box27660_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram11_run0 0 0 3 4 (169750631066612) true).map Grid.toRows)
private def box27660_11_gram11_right : Option (Grid 12) := box27660_11_gram11_rightRows.map Grid.ofRows
private theorem box27660_11_gram11_right_eq : splitChild? row27660Orientation.signs box27660_11_gram11_run0 0 0 3 4 (169750631066612) true = box27660_11_gram11_right := by decide +kernel

private def box27660_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram11_left.bind (run row27660Orientation.signs 7 0x2150b398b984b074849380434031))).map Grid.toRows)
private def box27660_11_gram12_run0 : Option (Grid 12) := box27660_11_gram12_run0Rows.map Grid.ofRows
private theorem box27660_11_gram12_run0_eq : (box27660_11_gram11_left.bind (run row27660Orientation.signs 7 0x2150b398b984b074849380434031)) = box27660_11_gram12_run0 := by decide +kernel

private theorem box27660_11_gram12_run : box27660_11_gram11_left.bind (run row27660Orientation.signs 7 0x2150b398b984b074849380434031) = box27660_11_gram12_run0 :=
  box27660_11_gram12_run0_eq

private def box27660_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram12_run0 0 0 1 7 (-139699185165479) false).map Grid.toRows)
private def box27660_11_gram12_left : Option (Grid 12) := box27660_11_gram12_leftRows.map Grid.ofRows
private theorem box27660_11_gram12_left_eq : splitChild? row27660Orientation.signs box27660_11_gram12_run0 0 0 1 7 (-139699185165479) false = box27660_11_gram12_left := by decide +kernel

private def box27660_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram12_run0 0 0 1 7 (-139699185165479) true).map Grid.toRows)
private def box27660_11_gram12_right : Option (Grid 12) := box27660_11_gram12_rightRows.map Grid.ofRows
private theorem box27660_11_gram12_right_eq : splitChild? row27660Orientation.signs box27660_11_gram12_run0 0 0 1 7 (-139699185165479) true = box27660_11_gram12_right := by decide +kernel

private def box27660_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram12_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041))).map Grid.toRows)
private def box27660_11_gram13_run0 : Option (Grid 12) := box27660_11_gram13_run0Rows.map Grid.ofRows
private theorem box27660_11_gram13_run0_eq : (box27660_11_gram12_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041)) = box27660_11_gram13_run0 := by decide +kernel

private theorem box27660_11_gram13_run : box27660_11_gram12_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041) = box27660_11_gram13_run0 :=
  box27660_11_gram13_run0_eq

def box27660_11_gram13 : Tree 12 := .close 8 0x80b7b084b054b0735471874173417041
private theorem box27660_11_gram13_checked : box27660_11_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram13_run (by decide +kernel)

private def box27660_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram12_right.bind (run row27660Orientation.signs 17 0xb094b084b983b073b398b983b940b354b054b073b07153415021b175547173417041))).map Grid.toRows)
private def box27660_11_gram14_run0 : Option (Grid 12) := box27660_11_gram14_run0Rows.map Grid.ofRows
private theorem box27660_11_gram14_run0_eq : (box27660_11_gram12_right.bind (run row27660Orientation.signs 17 0xb094b084b983b073b398b983b940b354b054b073b07153415021b175547173417041)) = box27660_11_gram14_run0 := by decide +kernel

private theorem box27660_11_gram14_run : box27660_11_gram12_right.bind (run row27660Orientation.signs 17 0xb094b084b983b073b398b983b940b354b054b073b07153415021b175547173417041) = box27660_11_gram14_run0 :=
  box27660_11_gram14_run0_eq

def box27660_11_gram14 : Tree 12 := .close 17 0xb094b084b983b073b398b983b940b354b054b073b07153415021b175547173417041
private theorem box27660_11_gram14_checked : box27660_11_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram14_run (by decide +kernel)

def box27660_11_gram12 : Tree 12 := .split 7 0x2150b398b984b074849380434031 1 7 (-139699185165479) box27660_11_gram13 box27660_11_gram14
private theorem box27660_11_gram12_checked : box27660_11_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram12_run box27660_11_gram12_left_eq box27660_11_gram12_right_eq box27660_11_gram13_checked box27660_11_gram14_checked

private def box27660_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram11_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_11_gram15_run0 : Option (Grid 12) := box27660_11_gram15_run0Rows.map Grid.ofRows
private theorem box27660_11_gram15_run0_eq : (box27660_11_gram11_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_11_gram15_run0 := by decide +kernel

private theorem box27660_11_gram15_run : box27660_11_gram11_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_11_gram15_run0 :=
  box27660_11_gram15_run0_eq

private def box27660_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram15_run0 0 0 1 7 (-139699185165479) false).map Grid.toRows)
private def box27660_11_gram15_left : Option (Grid 12) := box27660_11_gram15_leftRows.map Grid.ofRows
private theorem box27660_11_gram15_left_eq : splitChild? row27660Orientation.signs box27660_11_gram15_run0 0 0 1 7 (-139699185165479) false = box27660_11_gram15_left := by decide +kernel

private def box27660_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram15_run0 0 0 1 7 (-139699185165479) true).map Grid.toRows)
private def box27660_11_gram15_right : Option (Grid 12) := box27660_11_gram15_rightRows.map Grid.ofRows
private theorem box27660_11_gram15_right_eq : splitChild? row27660Orientation.signs box27660_11_gram15_run0 0 0 1 7 (-139699185165479) true = box27660_11_gram15_right := by decide +kernel

private def box27660_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram15_left.bind (run row27660Orientation.signs 14 0x85b7b175b5a29540b254425185415041502121758793547187417341))).map Grid.toRows)
private def box27660_11_gram16_run0 : Option (Grid 12) := box27660_11_gram16_run0Rows.map Grid.ofRows
private theorem box27660_11_gram16_run0_eq : (box27660_11_gram15_left.bind (run row27660Orientation.signs 14 0x85b7b175b5a29540b254425185415041502121758793547187417341)) = box27660_11_gram16_run0 := by decide +kernel

private theorem box27660_11_gram16_run : box27660_11_gram15_left.bind (run row27660Orientation.signs 14 0x85b7b175b5a29540b254425185415041502121758793547187417341) = box27660_11_gram16_run0 :=
  box27660_11_gram16_run0_eq

private def box27660_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram16_run0 0 0 3 4 (188985872544159) false).map Grid.toRows)
private def box27660_11_gram16_left : Option (Grid 12) := box27660_11_gram16_leftRows.map Grid.ofRows
private theorem box27660_11_gram16_left_eq : splitChild? row27660Orientation.signs box27660_11_gram16_run0 0 0 3 4 (188985872544159) false = box27660_11_gram16_left := by decide +kernel

private def box27660_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram16_run0 0 0 3 4 (188985872544159) true).map Grid.toRows)
private def box27660_11_gram16_right : Option (Grid 12) := box27660_11_gram16_rightRows.map Grid.ofRows
private theorem box27660_11_gram16_right_eq : splitChild? row27660Orientation.signs box27660_11_gram16_run0 0 0 3 4 (188985872544159) true = box27660_11_gram16_right := by decide +kernel

private def box27660_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram16_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341))).map Grid.toRows)
private def box27660_11_gram17_run0 : Option (Grid 12) := box27660_11_gram17_run0Rows.map Grid.ofRows
private theorem box27660_11_gram17_run0_eq : (box27660_11_gram16_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341)) = box27660_11_gram17_run0 := by decide +kernel

private theorem box27660_11_gram17_run : box27660_11_gram16_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341) = box27660_11_gram17_run0 :=
  box27660_11_gram17_run0_eq

def box27660_11_gram17 : Tree 12 := .close 7 0x85b7879585939583957373415341
private theorem box27660_11_gram17_checked : box27660_11_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram17_run (by decide +kernel)

private def box27660_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram16_right.bind (run row27660Orientation.signs 15 0x51b4b584b1848193b54254818451854185b7918487938493819391437341))).map Grid.toRows)
private def box27660_11_gram18_run0 : Option (Grid 12) := box27660_11_gram18_run0Rows.map Grid.ofRows
private theorem box27660_11_gram18_run0_eq : (box27660_11_gram16_right.bind (run row27660Orientation.signs 15 0x51b4b584b1848193b54254818451854185b7918487938493819391437341)) = box27660_11_gram18_run0 := by decide +kernel

private theorem box27660_11_gram18_run : box27660_11_gram16_right.bind (run row27660Orientation.signs 15 0x51b4b584b1848193b54254818451854185b7918487938493819391437341) = box27660_11_gram18_run0 :=
  box27660_11_gram18_run0_eq

def box27660_11_gram18 : Tree 12 := .close 15 0x51b4b584b1848193b54254818451854185b7918487938493819391437341
private theorem box27660_11_gram18_checked : box27660_11_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram18_run (by decide +kernel)

def box27660_11_gram16 : Tree 12 := .split 14 0x85b7b175b5a29540b254425185415041502121758793547187417341 3 4 (188985872544159) box27660_11_gram17 box27660_11_gram18
private theorem box27660_11_gram16_checked : box27660_11_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram16_run box27660_11_gram16_left_eq box27660_11_gram16_right_eq box27660_11_gram17_checked box27660_11_gram18_checked

private def box27660_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram15_right.bind (run row27660Orientation.signs 2 0x53415471))).map Grid.toRows)
private def box27660_11_gram19_run0 : Option (Grid 12) := box27660_11_gram19_run0Rows.map Grid.ofRows
private theorem box27660_11_gram19_run0_eq : (box27660_11_gram15_right.bind (run row27660Orientation.signs 2 0x53415471)) = box27660_11_gram19_run0 := by decide +kernel

private theorem box27660_11_gram19_run : box27660_11_gram15_right.bind (run row27660Orientation.signs 2 0x53415471) = box27660_11_gram19_run0 :=
  box27660_11_gram19_run0_eq

private def box27660_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram19_run0 0 0 3 4 (188985872544159) false).map Grid.toRows)
private def box27660_11_gram19_left : Option (Grid 12) := box27660_11_gram19_leftRows.map Grid.ofRows
private theorem box27660_11_gram19_left_eq : splitChild? row27660Orientation.signs box27660_11_gram19_run0 0 0 3 4 (188985872544159) false = box27660_11_gram19_left := by decide +kernel

private def box27660_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram19_run0 0 0 3 4 (188985872544159) true).map Grid.toRows)
private def box27660_11_gram19_right : Option (Grid 12) := box27660_11_gram19_rightRows.map Grid.ofRows
private theorem box27660_11_gram19_right_eq : splitChild? row27660Orientation.signs box27660_11_gram19_run0 0 0 3 4 (188985872544159) true = box27660_11_gram19_right := by decide +kernel

private def box27660_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram19_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341))).map Grid.toRows)
private def box27660_11_gram20_run0 : Option (Grid 12) := box27660_11_gram20_run0Rows.map Grid.ofRows
private theorem box27660_11_gram20_run0_eq : (box27660_11_gram19_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341)) = box27660_11_gram20_run0 := by decide +kernel

private theorem box27660_11_gram20_run : box27660_11_gram19_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341) = box27660_11_gram20_run0 :=
  box27660_11_gram20_run0_eq

def box27660_11_gram20 : Tree 12 := .close 8 0x73b8b375874184938193914373415341
private theorem box27660_11_gram20_checked : box27660_11_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram20_run (by decide +kernel)

private def box27660_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram19_right.bind (run row27660Orientation.signs 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031))).map Grid.toRows)
private def box27660_11_gram21_run0 : Option (Grid 12) := box27660_11_gram21_run0Rows.map Grid.ofRows
private theorem box27660_11_gram21_run0_eq : (box27660_11_gram19_right.bind (run row27660Orientation.signs 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031)) = box27660_11_gram21_run0 := by decide +kernel

private theorem box27660_11_gram21_run : box27660_11_gram19_right.bind (run row27660Orientation.signs 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031) = box27660_11_gram21_run0 :=
  box27660_11_gram21_run0_eq

def box27660_11_gram21 : Tree 12 := .close 20 0x5493958354818451954085b78175908387418541804185b781938741918484938193914350414031
private theorem box27660_11_gram21_checked : box27660_11_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram21_run (by decide +kernel)

def box27660_11_gram19 : Tree 12 := .split 2 0x53415471 3 4 (188985872544159) box27660_11_gram20 box27660_11_gram21
private theorem box27660_11_gram19_checked : box27660_11_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram19_run box27660_11_gram19_left_eq box27660_11_gram19_right_eq box27660_11_gram20_checked box27660_11_gram21_checked

def box27660_11_gram15 : Tree 12 := .split 2 0x91848493 1 7 (-139699185165479) box27660_11_gram16 box27660_11_gram19
private theorem box27660_11_gram15_checked : box27660_11_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram15_run box27660_11_gram15_left_eq box27660_11_gram15_right_eq box27660_11_gram16_checked box27660_11_gram19_checked

def box27660_11_gram11 : Tree 12 := .split 2 0x95415471 3 4 (169750631066612) box27660_11_gram12 box27660_11_gram15
private theorem box27660_11_gram11_checked : box27660_11_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram11_run box27660_11_gram11_left_eq box27660_11_gram11_right_eq box27660_11_gram12_checked box27660_11_gram15_checked

def box27660_11_gram5 : Tree 12 := .split 0 0x0 1 7 (-162539828117555) box27660_11_gram6 box27660_11_gram11
private theorem box27660_11_gram5_checked : box27660_11_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram5_run box27660_11_gram5_left_eq box27660_11_gram5_right_eq box27660_11_gram6_checked box27660_11_gram11_checked

def box27660_11_gram1 : Tree 12 := .split 1 0x9174 3 4 (131280148111517) box27660_11_gram2 box27660_11_gram5
private theorem box27660_11_gram1_checked : box27660_11_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram1_run box27660_11_gram1_left_eq box27660_11_gram1_right_eq box27660_11_gram2_checked box27660_11_gram5_checked

private theorem box27660_11_gram22_run : box27660_11_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_11_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_11_gram0_right

private def box27660_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram0_right 0 0 3 4 (131280148111517) false).map Grid.toRows)
private def box27660_11_gram22_left : Option (Grid 12) := box27660_11_gram22_leftRows.map Grid.ofRows
private theorem box27660_11_gram22_left_eq : splitChild? row27660Orientation.signs box27660_11_gram0_right 0 0 3 4 (131280148111517) false = box27660_11_gram22_left := by decide +kernel

private def box27660_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram0_right 0 0 3 4 (131280148111517) true).map Grid.toRows)
private def box27660_11_gram22_right : Option (Grid 12) := box27660_11_gram22_rightRows.map Grid.ofRows
private theorem box27660_11_gram22_right_eq : splitChild? row27660Orientation.signs box27660_11_gram0_right 0 0 3 4 (131280148111517) true = box27660_11_gram22_right := by decide +kernel

private def box27660_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram22_left.bind (run row27660Orientation.signs 10 0x5021849032104081849040812150b08380435043))).map Grid.toRows)
private def box27660_11_gram23_run0 : Option (Grid 12) := box27660_11_gram23_run0Rows.map Grid.ofRows
private theorem box27660_11_gram23_run0_eq : (box27660_11_gram22_left.bind (run row27660Orientation.signs 10 0x5021849032104081849040812150b08380435043)) = box27660_11_gram23_run0 := by decide +kernel

private theorem box27660_11_gram23_run : box27660_11_gram22_left.bind (run row27660Orientation.signs 10 0x5021849032104081849040812150b08380435043) = box27660_11_gram23_run0 :=
  box27660_11_gram23_run0_eq

private def box27660_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram23_run0 0 0 1 7 (-71177256309251) false).map Grid.toRows)
private def box27660_11_gram23_left : Option (Grid 12) := box27660_11_gram23_leftRows.map Grid.ofRows
private theorem box27660_11_gram23_left_eq : splitChild? row27660Orientation.signs box27660_11_gram23_run0 0 0 1 7 (-71177256309251) false = box27660_11_gram23_left := by decide +kernel

private def box27660_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram23_run0 0 0 1 7 (-71177256309251) true).map Grid.toRows)
private def box27660_11_gram23_right : Option (Grid 12) := box27660_11_gram23_rightRows.map Grid.ofRows
private theorem box27660_11_gram23_right_eq : splitChild? row27660Orientation.signs box27660_11_gram23_run0 0 0 1 7 (-71177256309251) true = box27660_11_gram23_right := by decide +kernel

private def box27660_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram23_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_11_gram24_run0 : Option (Grid 12) := box27660_11_gram24_run0Rows.map Grid.ofRows
private theorem box27660_11_gram24_run0_eq : (box27660_11_gram23_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_11_gram24_run0 := by decide +kernel

private theorem box27660_11_gram24_run : box27660_11_gram23_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_11_gram24_run0 :=
  box27660_11_gram24_run0_eq

private def box27660_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram24_run0 0 0 3 4 (92809665156422) false).map Grid.toRows)
private def box27660_11_gram24_left : Option (Grid 12) := box27660_11_gram24_leftRows.map Grid.ofRows
private theorem box27660_11_gram24_left_eq : splitChild? row27660Orientation.signs box27660_11_gram24_run0 0 0 3 4 (92809665156422) false = box27660_11_gram24_left := by decide +kernel

private def box27660_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram24_run0 0 0 3 4 (92809665156422) true).map Grid.toRows)
private def box27660_11_gram24_right : Option (Grid 12) := box27660_11_gram24_rightRows.map Grid.ofRows
private theorem box27660_11_gram24_right_eq : splitChild? row27660Orientation.signs box27660_11_gram24_run0 0 0 3 4 (92809665156422) true = box27660_11_gram24_right := by decide +kernel

private def box27660_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram24_left.bind (run row27660Orientation.signs 26 0xb263b653b253b543b6316521b48021808250325054308230b130851053105210b1756194b384b0746493b083b543914380435043))).map Grid.toRows)
private def box27660_11_gram25_run0 : Option (Grid 12) := box27660_11_gram25_run0Rows.map Grid.ofRows
private theorem box27660_11_gram25_run0_eq : (box27660_11_gram24_left.bind (run row27660Orientation.signs 26 0xb263b653b253b543b6316521b48021808250325054308230b130851053105210b1756194b384b0746493b083b543914380435043)) = box27660_11_gram25_run0 := by decide +kernel

private theorem box27660_11_gram25_run : box27660_11_gram24_left.bind (run row27660Orientation.signs 26 0xb263b653b253b543b6316521b48021808250325054308230b130851053105210b1756194b384b0746493b083b543914380435043) = box27660_11_gram25_run0 :=
  box27660_11_gram25_run0_eq

def box27660_11_gram25 : Tree 12 := .close 26 0xb263b653b253b543b6316521b48021808250325054308230b130851053105210b1756194b384b0746493b083b543914380435043
private theorem box27660_11_gram25_checked : box27660_11_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram25_run (by decide +kernel)

private def box27660_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram24_right.bind (run row27660Orientation.signs 9 0x52b3b273b253b54373b4b384849373415341))).map Grid.toRows)
private def box27660_11_gram26_run0 : Option (Grid 12) := box27660_11_gram26_run0Rows.map Grid.ofRows
private theorem box27660_11_gram26_run0_eq : (box27660_11_gram24_right.bind (run row27660Orientation.signs 9 0x52b3b273b253b54373b4b384849373415341)) = box27660_11_gram26_run0 := by decide +kernel

private theorem box27660_11_gram26_run : box27660_11_gram24_right.bind (run row27660Orientation.signs 9 0x52b3b273b253b54373b4b384849373415341) = box27660_11_gram26_run0 :=
  box27660_11_gram26_run0_eq

def box27660_11_gram26 : Tree 12 := .close 9 0x52b3b273b253b54373b4b384849373415341
private theorem box27660_11_gram26_checked : box27660_11_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram26_run (by decide +kernel)

def box27660_11_gram24 : Tree 12 := .split 1 0x5471 3 4 (92809665156422) box27660_11_gram25 box27660_11_gram26
private theorem box27660_11_gram24_checked : box27660_11_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram24_run box27660_11_gram24_left_eq box27660_11_gram24_right_eq box27660_11_gram25_checked box27660_11_gram26_checked

private def box27660_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram23_right.bind (run row27660Orientation.signs 27 0x80b7705470b3b083b04354718741734173b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471))).map Grid.toRows)
private def box27660_11_gram27_run0 : Option (Grid 12) := box27660_11_gram27_run0Rows.map Grid.ofRows
private theorem box27660_11_gram27_run0_eq : (box27660_11_gram23_right.bind (run row27660Orientation.signs 27 0x80b7705470b3b083b04354718741734173b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471)) = box27660_11_gram27_run0 := by decide +kernel

private theorem box27660_11_gram27_run : box27660_11_gram23_right.bind (run row27660Orientation.signs 27 0x80b7705470b3b083b04354718741734173b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471) = box27660_11_gram27_run0 :=
  box27660_11_gram27_run0_eq

def box27660_11_gram27 : Tree 12 := .close 27 0x80b7705470b3b083b04354718741734173b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471
private theorem box27660_11_gram27_checked : box27660_11_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram27_run (by decide +kernel)

def box27660_11_gram23 : Tree 12 := .split 10 0x5021849032104081849040812150b08380435043 1 7 (-71177256309251) box27660_11_gram24 box27660_11_gram27
private theorem box27660_11_gram23_checked : box27660_11_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram23_run box27660_11_gram23_left_eq box27660_11_gram23_right_eq box27660_11_gram24_checked box27660_11_gram27_checked

private theorem box27660_11_gram28_run : box27660_11_gram22_right.bind (run row27660Orientation.signs 0 0x0) = box27660_11_gram22_right :=
  run_from_zero row27660Orientation.signs 0 box27660_11_gram22_right

private def box27660_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram22_right 0 0 1 7 (-71177256309251) false).map Grid.toRows)
private def box27660_11_gram28_left : Option (Grid 12) := box27660_11_gram28_leftRows.map Grid.ofRows
private theorem box27660_11_gram28_left_eq : splitChild? row27660Orientation.signs box27660_11_gram22_right 0 0 1 7 (-71177256309251) false = box27660_11_gram28_left := by decide +kernel

private def box27660_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram22_right 0 0 1 7 (-71177256309251) true).map Grid.toRows)
private def box27660_11_gram28_right : Option (Grid 12) := box27660_11_gram28_rightRows.map Grid.ofRows
private theorem box27660_11_gram28_right_eq : splitChild? row27660Orientation.signs box27660_11_gram22_right 0 0 1 7 (-71177256309251) true = box27660_11_gram28_right := by decide +kernel

private def box27660_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram28_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_11_gram29_run0 : Option (Grid 12) := box27660_11_gram29_run0Rows.map Grid.ofRows
private theorem box27660_11_gram29_run0_eq : (box27660_11_gram28_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_11_gram29_run0 := by decide +kernel

private theorem box27660_11_gram29_run : box27660_11_gram28_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_11_gram29_run0 :=
  box27660_11_gram29_run0_eq

private def box27660_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram29_run0 0 0 3 4 (169750631066612) false).map Grid.toRows)
private def box27660_11_gram29_left : Option (Grid 12) := box27660_11_gram29_leftRows.map Grid.ofRows
private theorem box27660_11_gram29_left_eq : splitChild? row27660Orientation.signs box27660_11_gram29_run0 0 0 3 4 (169750631066612) false = box27660_11_gram29_left := by decide +kernel

private def box27660_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram29_run0 0 0 3 4 (169750631066612) true).map Grid.toRows)
private def box27660_11_gram29_right : Option (Grid 12) := box27660_11_gram29_rightRows.map Grid.ofRows
private theorem box27660_11_gram29_right_eq : splitChild? row27660Orientation.signs box27660_11_gram29_run0 0 0 3 4 (169750631066612) true = box27660_11_gram29_right := by decide +kernel

private def box27660_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram29_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031))).map Grid.toRows)
private def box27660_11_gram30_run0 : Option (Grid 12) := box27660_11_gram30_run0Rows.map Grid.ofRows
private theorem box27660_11_gram30_run0_eq : (box27660_11_gram29_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031)) = box27660_11_gram30_run0 := by decide +kernel

private theorem box27660_11_gram30_run : box27660_11_gram29_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031) = box27660_11_gram30_run0 :=
  box27660_11_gram30_run0_eq

private def box27660_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram30_run0 0 0 1 7 (-94017899261327) false).map Grid.toRows)
private def box27660_11_gram30_left : Option (Grid 12) := box27660_11_gram30_leftRows.map Grid.ofRows
private theorem box27660_11_gram30_left_eq : splitChild? row27660Orientation.signs box27660_11_gram30_run0 0 0 1 7 (-94017899261327) false = box27660_11_gram30_left := by decide +kernel

private def box27660_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram30_run0 0 0 1 7 (-94017899261327) true).map Grid.toRows)
private def box27660_11_gram30_right : Option (Grid 12) := box27660_11_gram30_rightRows.map Grid.ofRows
private theorem box27660_11_gram30_right_eq : splitChild? row27660Orientation.signs box27660_11_gram30_run0 0 0 1 7 (-94017899261327) true = box27660_11_gram30_right := by decide +kernel

private def box27660_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram30_left.bind (run row27660Orientation.signs 4 0x85b7b17554718741))).map Grid.toRows)
private def box27660_11_gram31_run0 : Option (Grid 12) := box27660_11_gram31_run0Rows.map Grid.ofRows
private theorem box27660_11_gram31_run0_eq : (box27660_11_gram30_left.bind (run row27660Orientation.signs 4 0x85b7b17554718741)) = box27660_11_gram31_run0 := by decide +kernel

private theorem box27660_11_gram31_run : box27660_11_gram30_left.bind (run row27660Orientation.signs 4 0x85b7b17554718741) = box27660_11_gram31_run0 :=
  box27660_11_gram31_run0_eq

private def box27660_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram31_run0 0 0 3 4 (150515389589064) false).map Grid.toRows)
private def box27660_11_gram31_left : Option (Grid 12) := box27660_11_gram31_leftRows.map Grid.ofRows
private theorem box27660_11_gram31_left_eq : splitChild? row27660Orientation.signs box27660_11_gram31_run0 0 0 3 4 (150515389589064) false = box27660_11_gram31_left := by decide +kernel

private def box27660_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram31_run0 0 0 3 4 (150515389589064) true).map Grid.toRows)
private def box27660_11_gram31_right : Option (Grid 12) := box27660_11_gram31_rightRows.map Grid.ofRows
private theorem box27660_11_gram31_right_eq : splitChild? row27660Orientation.signs box27660_11_gram31_run0 0 0 3 4 (150515389589064) true = box27660_11_gram31_right := by decide +kernel

private def box27660_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram31_left.bind (run row27660Orientation.signs 12 0xb573b543b381b531b398b984b18484938193914373415341))).map Grid.toRows)
private def box27660_11_gram32_run0 : Option (Grid 12) := box27660_11_gram32_run0Rows.map Grid.ofRows
private theorem box27660_11_gram32_run0_eq : (box27660_11_gram31_left.bind (run row27660Orientation.signs 12 0xb573b543b381b531b398b984b18484938193914373415341)) = box27660_11_gram32_run0 := by decide +kernel

private theorem box27660_11_gram32_run : box27660_11_gram31_left.bind (run row27660Orientation.signs 12 0xb573b543b381b531b398b984b18484938193914373415341) = box27660_11_gram32_run0 :=
  box27660_11_gram32_run0_eq

def box27660_11_gram32 : Tree 12 := .close 12 0xb573b543b381b531b398b984b18484938193914373415341
private theorem box27660_11_gram32_checked : box27660_11_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram32_run (by decide +kernel)

private def box27660_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram31_right.bind (run row27660Orientation.signs 12 0xb38787a5b384a7b1b38187418541b1848493819391437341))).map Grid.toRows)
private def box27660_11_gram33_run0 : Option (Grid 12) := box27660_11_gram33_run0Rows.map Grid.ofRows
private theorem box27660_11_gram33_run0_eq : (box27660_11_gram31_right.bind (run row27660Orientation.signs 12 0xb38787a5b384a7b1b38187418541b1848493819391437341)) = box27660_11_gram33_run0 := by decide +kernel

private theorem box27660_11_gram33_run : box27660_11_gram31_right.bind (run row27660Orientation.signs 12 0xb38787a5b384a7b1b38187418541b1848493819391437341) = box27660_11_gram33_run0 :=
  box27660_11_gram33_run0_eq

def box27660_11_gram33 : Tree 12 := .close 12 0xb38787a5b384a7b1b38187418541b1848493819391437341
private theorem box27660_11_gram33_checked : box27660_11_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram33_run (by decide +kernel)

def box27660_11_gram31 : Tree 12 := .split 4 0x85b7b17554718741 3 4 (150515389589064) box27660_11_gram32 box27660_11_gram33
private theorem box27660_11_gram31_checked : box27660_11_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram31_run box27660_11_gram31_left_eq box27660_11_gram31_right_eq box27660_11_gram32_checked box27660_11_gram33_checked

private def box27660_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram30_right.bind (run row27660Orientation.signs 16 0x734173b843b8b398b375b593b983b398b983b3819540b184b174547187417341))).map Grid.toRows)
private def box27660_11_gram34_run0 : Option (Grid 12) := box27660_11_gram34_run0Rows.map Grid.ofRows
private theorem box27660_11_gram34_run0_eq : (box27660_11_gram30_right.bind (run row27660Orientation.signs 16 0x734173b843b8b398b375b593b983b398b983b3819540b184b174547187417341)) = box27660_11_gram34_run0 := by decide +kernel

private theorem box27660_11_gram34_run : box27660_11_gram30_right.bind (run row27660Orientation.signs 16 0x734173b843b8b398b375b593b983b398b983b3819540b184b174547187417341) = box27660_11_gram34_run0 :=
  box27660_11_gram34_run0_eq

def box27660_11_gram34 : Tree 12 := .close 16 0x734173b843b8b398b375b593b983b398b983b3819540b184b174547187417341
private theorem box27660_11_gram34_checked : box27660_11_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram34_run (by decide +kernel)

def box27660_11_gram30 : Tree 12 := .split 7 0x8193954191408493914353414031 1 7 (-94017899261327) box27660_11_gram31 box27660_11_gram34
private theorem box27660_11_gram30_checked : box27660_11_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram30_run box27660_11_gram30_left_eq box27660_11_gram30_right_eq box27660_11_gram31_checked box27660_11_gram34_checked

private def box27660_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram29_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_11_gram35_run0 : Option (Grid 12) := box27660_11_gram35_run0Rows.map Grid.ofRows
private theorem box27660_11_gram35_run0_eq : (box27660_11_gram29_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_11_gram35_run0 := by decide +kernel

private theorem box27660_11_gram35_run : box27660_11_gram29_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_11_gram35_run0 :=
  box27660_11_gram35_run0_eq

private def box27660_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram35_run0 0 0 1 7 (-94017899261327) false).map Grid.toRows)
private def box27660_11_gram35_left : Option (Grid 12) := box27660_11_gram35_leftRows.map Grid.ofRows
private theorem box27660_11_gram35_left_eq : splitChild? row27660Orientation.signs box27660_11_gram35_run0 0 0 1 7 (-94017899261327) false = box27660_11_gram35_left := by decide +kernel

private def box27660_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram35_run0 0 0 1 7 (-94017899261327) true).map Grid.toRows)
private def box27660_11_gram35_right : Option (Grid 12) := box27660_11_gram35_rightRows.map Grid.ofRows
private theorem box27660_11_gram35_right_eq : splitChild? row27660Orientation.signs box27660_11_gram35_run0 0 0 1 7 (-94017899261327) true = box27660_11_gram35_right := by decide +kernel

private def box27660_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram35_left.bind (run row27660Orientation.signs 2 0xb1755471))).map Grid.toRows)
private def box27660_11_gram36_run0 : Option (Grid 12) := box27660_11_gram36_run0Rows.map Grid.ofRows
private theorem box27660_11_gram36_run0_eq : (box27660_11_gram35_left.bind (run row27660Orientation.signs 2 0xb1755471)) = box27660_11_gram36_run0 := by decide +kernel

private theorem box27660_11_gram36_run : box27660_11_gram35_left.bind (run row27660Orientation.signs 2 0xb1755471) = box27660_11_gram36_run0 :=
  box27660_11_gram36_run0_eq

private def box27660_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram36_run0 0 0 3 4 (188985872544159) false).map Grid.toRows)
private def box27660_11_gram36_left : Option (Grid 12) := box27660_11_gram36_leftRows.map Grid.ofRows
private theorem box27660_11_gram36_left_eq : splitChild? row27660Orientation.signs box27660_11_gram36_run0 0 0 3 4 (188985872544159) false = box27660_11_gram36_left := by decide +kernel

private def box27660_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram36_run0 0 0 3 4 (188985872544159) true).map Grid.toRows)
private def box27660_11_gram36_right : Option (Grid 12) := box27660_11_gram36_rightRows.map Grid.ofRows
private theorem box27660_11_gram36_right_eq : splitChild? row27660Orientation.signs box27660_11_gram36_run0 0 0 3 4 (188985872544159) true = box27660_11_gram36_right := by decide +kernel

private def box27660_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram36_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031))).map Grid.toRows)
private def box27660_11_gram37_run0 : Option (Grid 12) := box27660_11_gram37_run0Rows.map Grid.ofRows
private theorem box27660_11_gram37_run0_eq : (box27660_11_gram36_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031)) = box27660_11_gram37_run0 := by decide +kernel

private theorem box27660_11_gram37_run : box27660_11_gram36_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031) = box27660_11_gram37_run0 :=
  box27660_11_gram37_run0_eq

def box27660_11_gram37 : Tree 12 := .close 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031
private theorem box27660_11_gram37_checked : box27660_11_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram37_run (by decide +kernel)

private def box27660_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram36_right.bind (run row27660Orientation.signs 11 0x875185b7b5a2b27187418541b1848193918484939143))).map Grid.toRows)
private def box27660_11_gram38_run0 : Option (Grid 12) := box27660_11_gram38_run0Rows.map Grid.ofRows
private theorem box27660_11_gram38_run0_eq : (box27660_11_gram36_right.bind (run row27660Orientation.signs 11 0x875185b7b5a2b27187418541b1848193918484939143)) = box27660_11_gram38_run0 := by decide +kernel

private theorem box27660_11_gram38_run : box27660_11_gram36_right.bind (run row27660Orientation.signs 11 0x875185b7b5a2b27187418541b1848193918484939143) = box27660_11_gram38_run0 :=
  box27660_11_gram38_run0_eq

def box27660_11_gram38 : Tree 12 := .close 11 0x875185b7b5a2b27187418541b1848193918484939143
private theorem box27660_11_gram38_checked : box27660_11_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram38_run (by decide +kernel)

def box27660_11_gram36 : Tree 12 := .split 2 0xb1755471 3 4 (188985872544159) box27660_11_gram37 box27660_11_gram38
private theorem box27660_11_gram36_checked : box27660_11_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram36_run box27660_11_gram36_left_eq box27660_11_gram36_right_eq box27660_11_gram37_checked box27660_11_gram38_checked

private def box27660_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram35_right.bind (run row27660Orientation.signs 6 0x954050417031b17454717341))).map Grid.toRows)
private def box27660_11_gram39_run0 : Option (Grid 12) := box27660_11_gram39_run0Rows.map Grid.ofRows
private theorem box27660_11_gram39_run0_eq : (box27660_11_gram35_right.bind (run row27660Orientation.signs 6 0x954050417031b17454717341)) = box27660_11_gram39_run0 := by decide +kernel

private theorem box27660_11_gram39_run : box27660_11_gram35_right.bind (run row27660Orientation.signs 6 0x954050417031b17454717341) = box27660_11_gram39_run0 :=
  box27660_11_gram39_run0_eq

private def box27660_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram39_run0 0 0 3 4 (188985872544159) false).map Grid.toRows)
private def box27660_11_gram39_left : Option (Grid 12) := box27660_11_gram39_leftRows.map Grid.ofRows
private theorem box27660_11_gram39_left_eq : splitChild? row27660Orientation.signs box27660_11_gram39_run0 0 0 3 4 (188985872544159) false = box27660_11_gram39_left := by decide +kernel

private def box27660_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_11_gram39_run0 0 0 3 4 (188985872544159) true).map Grid.toRows)
private def box27660_11_gram39_right : Option (Grid 12) := box27660_11_gram39_rightRows.map Grid.ofRows
private theorem box27660_11_gram39_right_eq : splitChild? row27660Orientation.signs box27660_11_gram39_run0 0 0 3 4 (188985872544159) true = box27660_11_gram39_right := by decide +kernel

private def box27660_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram39_left.bind (run row27660Orientation.signs 14 0x721070b880b780b4b084804387418041b07484938193914370414031))).map Grid.toRows)
private def box27660_11_gram40_run0 : Option (Grid 12) := box27660_11_gram40_run0Rows.map Grid.ofRows
private theorem box27660_11_gram40_run0_eq : (box27660_11_gram39_left.bind (run row27660Orientation.signs 14 0x721070b880b780b4b084804387418041b07484938193914370414031)) = box27660_11_gram40_run0 := by decide +kernel

private theorem box27660_11_gram40_run : box27660_11_gram39_left.bind (run row27660Orientation.signs 14 0x721070b880b780b4b084804387418041b07484938193914370414031) = box27660_11_gram40_run0 :=
  box27660_11_gram40_run0_eq

def box27660_11_gram40 : Tree 12 := .close 14 0x721070b880b780b4b084804387418041b07484938193914370414031
private theorem box27660_11_gram40_checked : box27660_11_gram40.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box27660_11_gram40_run (by decide +kernel)

private def box27660_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram39_right.bind (run row27660Orientation.signs 32 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b321b3b5938293b273b981b38187418041b231b190925095402130b39881939053b091b981b07132509540b984b184918484938193905391437341534150414031))).map Grid.toRows)
private def box27660_11_gram41_run0 : Option (Grid 12) := box27660_11_gram41_run0Rows.map Grid.ofRows
private theorem box27660_11_gram41_run0_eq : (box27660_11_gram39_right.bind (run row27660Orientation.signs 32 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b321b3b5938293b273b981b38187418041b231b190925095402130b39881939053b091b981b07132509540b984b184918484938193905391437341534150414031)) = box27660_11_gram41_run0 := by decide +kernel

private def box27660_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram41_run0.bind (run row27660Orientation.signs 14 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b3))).map Grid.toRows)
private def box27660_11_gram41_run32 : Option (Grid 12) := box27660_11_gram41_run32Rows.map Grid.ofRows
private theorem box27660_11_gram41_run32_eq : (box27660_11_gram41_run0.bind (run row27660Orientation.signs 14 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b3)) = box27660_11_gram41_run32 := by decide +kernel

private theorem box27660_11_gram41_run : box27660_11_gram39_right.bind (run row27660Orientation.signs 46 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b321b3b5938293b273b981b38187418041b231b190925095402130b39881939053b091b981b07132509540b984b184918484938193905391437341534150414031) = box27660_11_gram41_run32 :=
  run_from_eq row27660Orientation.signs 32 14 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b321b3b5938293b273b981b38187418041b231b190925095402130b39881939053b091b981b07132509540b984b184918484938193905391437341534150414031 box27660_11_gram41_run0_eq (box27660_11_gram41_run32_eq)

def box27660_11_gram41 : Tree 12 := .close 46 0xb382b37282b1b2818231b1902130321073b821b882b7b375b08491b321b3b5938293b273b981b38187418041b231b190925095402130b39881939053b091b981b07132509540b984b184918484938193905391437341534150414031
private theorem box27660_11_gram41_checked : box27660_11_gram41.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram41_run (by decide +kernel)

def box27660_11_gram39 : Tree 12 := .split 6 0x954050417031b17454717341 3 4 (188985872544159) box27660_11_gram40 box27660_11_gram41
private theorem box27660_11_gram39_checked : box27660_11_gram39.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram39_run box27660_11_gram39_left_eq box27660_11_gram39_right_eq box27660_11_gram40_checked box27660_11_gram41_checked

def box27660_11_gram35 : Tree 12 := .split 3 0x918484934031 1 7 (-94017899261327) box27660_11_gram36 box27660_11_gram39
private theorem box27660_11_gram35_checked : box27660_11_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram35_run box27660_11_gram35_left_eq box27660_11_gram35_right_eq box27660_11_gram36_checked box27660_11_gram39_checked

def box27660_11_gram29 : Tree 12 := .split 1 0x5471 3 4 (169750631066612) box27660_11_gram30 box27660_11_gram35
private theorem box27660_11_gram29_checked : box27660_11_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27660_11_gram29_run box27660_11_gram29_left_eq box27660_11_gram29_right_eq box27660_11_gram30_checked box27660_11_gram35_checked

private def box27660_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_11_gram28_right.bind (run row27660Orientation.signs 17 0x54717154547171545471715454717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27660_11_gram42_run0 : Option (Grid 12) := box27660_11_gram42_run0Rows.map Grid.ofRows
private theorem box27660_11_gram42_run0_eq : (box27660_11_gram28_right.bind (run row27660Orientation.signs 17 0x54717154547171545471715454717154547171545471715454717154547171545471)) = box27660_11_gram42_run0 := by decide +kernel

private theorem box27660_11_gram42_run : box27660_11_gram28_right.bind (run row27660Orientation.signs 17 0x54717154547171545471715454717154547171545471715454717154547171545471) = box27660_11_gram42_run0 :=
  box27660_11_gram42_run0_eq

def box27660_11_gram42 : Tree 12 := .close 17 0x54717154547171545471715454717154547171545471715454717154547171545471
private theorem box27660_11_gram42_checked : box27660_11_gram42.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27660_11_gram42_run (by decide +kernel)

def box27660_11_gram28 : Tree 12 := .split 0 0x0 1 7 (-71177256309251) box27660_11_gram29 box27660_11_gram42
private theorem box27660_11_gram28_checked : box27660_11_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram28_run box27660_11_gram28_left_eq box27660_11_gram28_right_eq box27660_11_gram29_checked box27660_11_gram42_checked

def box27660_11_gram22 : Tree 12 := .split 0 0x0 3 4 (131280148111517) box27660_11_gram23 box27660_11_gram28
private theorem box27660_11_gram22_checked : box27660_11_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_11_gram22_run box27660_11_gram22_left_eq box27660_11_gram22_right_eq box27660_11_gram23_checked box27660_11_gram28_checked

def box27660_11_gram0 : Tree 12 := .split 6 0xb398b5a2a152438185315021 1 7 (-116858542213403) box27660_11_gram1 box27660_11_gram22
private theorem box27660_11_gram0_checked : box27660_11_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_11_start = true :=
  Tree.checkToFrom_split_eq box27660_11_gram0_run box27660_11_gram0_left_eq box27660_11_gram0_right_eq box27660_11_gram1_checked box27660_11_gram22_checked

def box27660_11 : CoherenceTree 12 := .box box27660_11_gram0

theorem box27660_11_checked : box27660_11.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27660_11_gram0)
    box27660_11_start_eq box27660_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
