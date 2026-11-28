module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box21513_15_start : Option (Grid 12) := box21513_15_startRows.map Grid.ofRows
private theorem box21513_15_start_eq : (some (angleStart row21513Pattern row21513Cuts (209329421742506, 209698857649439))) = box21513_15_start := by decide +kernel

private def box21513_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_start.bind (run row21513Orientation.signs 17 0x54324231213032102153213032102153423021303210215376827382708221303210))).map Grid.toRows)
private def box21513_15_gram0_run0 : Option (Grid 12) := box21513_15_gram0_run0Rows.map Grid.ofRows
private theorem box21513_15_gram0_run0_eq : (box21513_15_start.bind (run row21513Orientation.signs 17 0x54324231213032102153213032102153423021303210215376827382708221303210)) = box21513_15_gram0_run0 := by decide +kernel

private theorem box21513_15_gram0_run : box21513_15_start.bind (run row21513Orientation.signs 17 0x54324231213032102153213032102153423021303210215376827382708221303210) = box21513_15_gram0_run0 :=
  box21513_15_gram0_run0_eq

private def box21513_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram0_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box21513_15_gram0_left : Option (Grid 12) := box21513_15_gram0_leftRows.map Grid.ofRows
private theorem box21513_15_gram0_left_eq : splitChild? row21513Orientation.signs box21513_15_gram0_run0 0 0 4 7 (-119787614801521) false = box21513_15_gram0_left := by decide +kernel

private def box21513_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram0_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box21513_15_gram0_right : Option (Grid 12) := box21513_15_gram0_rightRows.map Grid.ofRows
private theorem box21513_15_gram0_right_eq : splitChild? row21513Orientation.signs box21513_15_gram0_run0 0 0 4 7 (-119787614801521) true = box21513_15_gram0_right := by decide +kernel

private def box21513_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram0_left.bind (run row21513Orientation.signs 16 0x5410421050212130321021533210213032102153213032102153321071942153))).map Grid.toRows)
private def box21513_15_gram1_run0 : Option (Grid 12) := box21513_15_gram1_run0Rows.map Grid.ofRows
private theorem box21513_15_gram1_run0_eq : (box21513_15_gram0_left.bind (run row21513Orientation.signs 16 0x5410421050212130321021533210213032102153213032102153321071942153)) = box21513_15_gram1_run0 := by decide +kernel

private theorem box21513_15_gram1_run : box21513_15_gram0_left.bind (run row21513Orientation.signs 16 0x5410421050212130321021533210213032102153213032102153321071942153) = box21513_15_gram1_run0 :=
  box21513_15_gram1_run0_eq

private def box21513_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram1_run0 0 0 0 7 (126721562197473) false).map Grid.toRows)
private def box21513_15_gram1_left : Option (Grid 12) := box21513_15_gram1_leftRows.map Grid.ofRows
private theorem box21513_15_gram1_left_eq : splitChild? row21513Orientation.signs box21513_15_gram1_run0 0 0 0 7 (126721562197473) false = box21513_15_gram1_left := by decide +kernel

private def box21513_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram1_run0 0 0 0 7 (126721562197473) true).map Grid.toRows)
private def box21513_15_gram1_right : Option (Grid 12) := box21513_15_gram1_rightRows.map Grid.ofRows
private theorem box21513_15_gram1_right_eq : splitChild? row21513Orientation.signs box21513_15_gram1_run0 0 0 0 7 (126721562197473) true = box21513_15_gram1_right := by decide +kernel

private theorem box21513_15_gram2_run : box21513_15_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram1_left

private def box21513_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram1_left 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box21513_15_gram2_left : Option (Grid 12) := box21513_15_gram2_leftRows.map Grid.ofRows
private theorem box21513_15_gram2_left_eq : splitChild? row21513Orientation.signs box21513_15_gram1_left 0 0 4 7 (-164743236225480) false = box21513_15_gram2_left := by decide +kernel

private def box21513_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram1_left 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box21513_15_gram2_right : Option (Grid 12) := box21513_15_gram2_rightRows.map Grid.ofRows
private theorem box21513_15_gram2_right_eq : splitChild? row21513Orientation.signs box21513_15_gram1_left 0 0 4 7 (-164743236225480) true = box21513_15_gram2_right := by decide +kernel

private def box21513_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram2_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_15_gram3_run0 : Option (Grid 12) := box21513_15_gram3_run0Rows.map Grid.ofRows
private theorem box21513_15_gram3_run0_eq : (box21513_15_gram2_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_15_gram3_run0 := by decide +kernel

private theorem box21513_15_gram3_run : box21513_15_gram2_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_15_gram3_run0 :=
  box21513_15_gram3_run0_eq

private def box21513_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram3_run0 0 0 0 7 (85232914471490) false).map Grid.toRows)
private def box21513_15_gram3_left : Option (Grid 12) := box21513_15_gram3_leftRows.map Grid.ofRows
private theorem box21513_15_gram3_left_eq : splitChild? row21513Orientation.signs box21513_15_gram3_run0 0 0 0 7 (85232914471490) false = box21513_15_gram3_left := by decide +kernel

private def box21513_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram3_run0 0 0 0 7 (85232914471490) true).map Grid.toRows)
private def box21513_15_gram3_right : Option (Grid 12) := box21513_15_gram3_rightRows.map Grid.ofRows
private theorem box21513_15_gram3_right_eq : splitChild? row21513Orientation.signs box21513_15_gram3_run0 0 0 0 7 (85232914471490) true = box21513_15_gram3_right := by decide +kernel

private def box21513_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram3_left.bind (run row21513Orientation.signs 4 0x7530504154707340))).map Grid.toRows)
private def box21513_15_gram4_run0 : Option (Grid 12) := box21513_15_gram4_run0Rows.map Grid.ofRows
private theorem box21513_15_gram4_run0_eq : (box21513_15_gram3_left.bind (run row21513Orientation.signs 4 0x7530504154707340)) = box21513_15_gram4_run0 := by decide +kernel

private theorem box21513_15_gram4_run : box21513_15_gram3_left.bind (run row21513Orientation.signs 4 0x7530504154707340) = box21513_15_gram4_run0 :=
  box21513_15_gram4_run0_eq

def box21513_15_gram4 : Tree 12 := .close 4 0x7530504154707340
private theorem box21513_15_gram4_checked : box21513_15_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram4_run (by decide +kernel)

private def box21513_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram3_right.bind (run row21513Orientation.signs 2 0x65707620))).map Grid.toRows)
private def box21513_15_gram5_run0 : Option (Grid 12) := box21513_15_gram5_run0Rows.map Grid.ofRows
private theorem box21513_15_gram5_run0_eq : (box21513_15_gram3_right.bind (run row21513Orientation.signs 2 0x65707620)) = box21513_15_gram5_run0 := by decide +kernel

private theorem box21513_15_gram5_run : box21513_15_gram3_right.bind (run row21513Orientation.signs 2 0x65707620) = box21513_15_gram5_run0 :=
  box21513_15_gram5_run0_eq

private def box21513_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram5_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box21513_15_gram5_left : Option (Grid 12) := box21513_15_gram5_leftRows.map Grid.ofRows
private theorem box21513_15_gram5_left_eq : splitChild? row21513Orientation.signs box21513_15_gram5_run0 0 0 4 7 (-187221046937460) false = box21513_15_gram5_left := by decide +kernel

private def box21513_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram5_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box21513_15_gram5_right : Option (Grid 12) := box21513_15_gram5_rightRows.map Grid.ofRows
private theorem box21513_15_gram5_right_eq : splitChild? row21513Orientation.signs box21513_15_gram5_run0 0 0 4 7 (-187221046937460) true = box21513_15_gram5_right := by decide +kernel

private def box21513_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram5_left.bind (run row21513Orientation.signs 32 0x652161906540914021402130321042976143214390439072607261526342934192317690649032409140213093104210429770942153907292319031324042979281934190419174649771947140))).map Grid.toRows)
private def box21513_15_gram6_run0 : Option (Grid 12) := box21513_15_gram6_run0Rows.map Grid.ofRows
private theorem box21513_15_gram6_run0_eq : (box21513_15_gram5_left.bind (run row21513Orientation.signs 32 0x652161906540914021402130321042976143214390439072607261526342934192317690649032409140213093104210429770942153907292319031324042979281934190419174649771947140)) = box21513_15_gram6_run0 := by decide +kernel

private def box21513_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram6_run0.bind (run row21513Orientation.signs 7 0x6521619065409140214021303210))).map Grid.toRows)
private def box21513_15_gram6_run32 : Option (Grid 12) := box21513_15_gram6_run32Rows.map Grid.ofRows
private theorem box21513_15_gram6_run32_eq : (box21513_15_gram6_run0.bind (run row21513Orientation.signs 7 0x6521619065409140214021303210)) = box21513_15_gram6_run32 := by decide +kernel

private theorem box21513_15_gram6_run : box21513_15_gram5_left.bind (run row21513Orientation.signs 39 0x652161906540914021402130321042976143214390439072607261526342934192317690649032409140213093104210429770942153907292319031324042979281934190419174649771947140) = box21513_15_gram6_run32 :=
  run_from_eq row21513Orientation.signs 32 7 0x652161906540914021402130321042976143214390439072607261526342934192317690649032409140213093104210429770942153907292319031324042979281934190419174649771947140 box21513_15_gram6_run0_eq (box21513_15_gram6_run32_eq)

def box21513_15_gram6 : Tree 12 := .close 39 0x652161906540914021402130321042976143214390439072607261526342934192317690649032409140213093104210429770942153907292319031324042979281934190419174649771947140
private theorem box21513_15_gram6_checked : box21513_15_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram6_run (by decide +kernel)

private def box21513_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram5_right.bind (run row21513Orientation.signs 12 0x907490727042423190313240429792819341904191747140))).map Grid.toRows)
private def box21513_15_gram7_run0 : Option (Grid 12) := box21513_15_gram7_run0Rows.map Grid.ofRows
private theorem box21513_15_gram7_run0_eq : (box21513_15_gram5_right.bind (run row21513Orientation.signs 12 0x907490727042423190313240429792819341904191747140)) = box21513_15_gram7_run0 := by decide +kernel

private theorem box21513_15_gram7_run : box21513_15_gram5_right.bind (run row21513Orientation.signs 12 0x907490727042423190313240429792819341904191747140) = box21513_15_gram7_run0 :=
  box21513_15_gram7_run0_eq

def box21513_15_gram7 : Tree 12 := .close 12 0x907490727042423190313240429792819341904191747140
private theorem box21513_15_gram7_checked : box21513_15_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram7_run (by decide +kernel)

def box21513_15_gram5 : Tree 12 := .split 2 0x65707620 4 7 (-187221046937460) box21513_15_gram6 box21513_15_gram7
private theorem box21513_15_gram5_checked : box21513_15_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram5_run box21513_15_gram5_left_eq box21513_15_gram5_right_eq box21513_15_gram6_checked box21513_15_gram7_checked

def box21513_15_gram3 : Tree 12 := .split 1 0x7194 0 7 (85232914471490) box21513_15_gram4 box21513_15_gram5
private theorem box21513_15_gram3_checked : box21513_15_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram3_run box21513_15_gram3_left_eq box21513_15_gram3_right_eq box21513_15_gram4_checked box21513_15_gram5_checked

private def box21513_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram2_right.bind (run row21513Orientation.signs 3 0x205150415470))).map Grid.toRows)
private def box21513_15_gram8_run0 : Option (Grid 12) := box21513_15_gram8_run0Rows.map Grid.ofRows
private theorem box21513_15_gram8_run0_eq : (box21513_15_gram2_right.bind (run row21513Orientation.signs 3 0x205150415470)) = box21513_15_gram8_run0 := by decide +kernel

private theorem box21513_15_gram8_run : box21513_15_gram2_right.bind (run row21513Orientation.signs 3 0x205150415470) = box21513_15_gram8_run0 :=
  box21513_15_gram8_run0_eq

def box21513_15_gram8 : Tree 12 := .close 3 0x205150415470
private theorem box21513_15_gram8_checked : box21513_15_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram8_run (by decide +kernel)

def box21513_15_gram2 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box21513_15_gram3 box21513_15_gram8
private theorem box21513_15_gram2_checked : box21513_15_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram2_run box21513_15_gram2_left_eq box21513_15_gram2_right_eq box21513_15_gram3_checked box21513_15_gram8_checked

private theorem box21513_15_gram9_run : box21513_15_gram1_right.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram1_right :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram1_right

private def box21513_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram1_right 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box21513_15_gram9_left : Option (Grid 12) := box21513_15_gram9_leftRows.map Grid.ofRows
private theorem box21513_15_gram9_left_eq : splitChild? row21513Orientation.signs box21513_15_gram1_right 0 0 4 7 (-164743236225480) false = box21513_15_gram9_left := by decide +kernel

private def box21513_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram1_right 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box21513_15_gram9_right : Option (Grid 12) := box21513_15_gram9_rightRows.map Grid.ofRows
private theorem box21513_15_gram9_right_eq : splitChild? row21513Orientation.signs box21513_15_gram1_right 0 0 4 7 (-164743236225480) true = box21513_15_gram9_right := by decide +kernel

private def box21513_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram9_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_15_gram10_run0 : Option (Grid 12) := box21513_15_gram10_run0Rows.map Grid.ofRows
private theorem box21513_15_gram10_run0_eq : (box21513_15_gram9_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_15_gram10_run0 := by decide +kernel

private theorem box21513_15_gram10_run : box21513_15_gram9_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_15_gram10_run0 :=
  box21513_15_gram10_run0_eq

private def box21513_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram10_run0 0 0 0 7 (161947394966441) false).map Grid.toRows)
private def box21513_15_gram10_left : Option (Grid 12) := box21513_15_gram10_leftRows.map Grid.ofRows
private theorem box21513_15_gram10_left_eq : splitChild? row21513Orientation.signs box21513_15_gram10_run0 0 0 0 7 (161947394966441) false = box21513_15_gram10_left := by decide +kernel

private def box21513_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram10_run0 0 0 0 7 (161947394966441) true).map Grid.toRows)
private def box21513_15_gram10_right : Option (Grid 12) := box21513_15_gram10_rightRows.map Grid.ofRows
private theorem box21513_15_gram10_right_eq : splitChild? row21513Orientation.signs box21513_15_gram10_run0 0 0 0 7 (161947394966441) true = box21513_15_gram10_right := by decide +kernel

private theorem box21513_15_gram11_run : box21513_15_gram10_left.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram10_left :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram10_left

private def box21513_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram10_left 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box21513_15_gram11_left : Option (Grid 12) := box21513_15_gram11_leftRows.map Grid.ofRows
private theorem box21513_15_gram11_left_eq : splitChild? row21513Orientation.signs box21513_15_gram10_left 0 0 4 7 (-187221046937460) false = box21513_15_gram11_left := by decide +kernel

private def box21513_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram10_left 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box21513_15_gram11_right : Option (Grid 12) := box21513_15_gram11_rightRows.map Grid.ofRows
private theorem box21513_15_gram11_right_eq : splitChild? row21513Orientation.signs box21513_15_gram10_left 0 0 4 7 (-187221046937460) true = box21513_15_gram11_right := by decide +kernel

private def box21513_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram11_left.bind (run row21513Orientation.signs 17 0x90439372907292819071934191709174907270329281987173412170719491747140))).map Grid.toRows)
private def box21513_15_gram12_run0 : Option (Grid 12) := box21513_15_gram12_run0Rows.map Grid.ofRows
private theorem box21513_15_gram12_run0_eq : (box21513_15_gram11_left.bind (run row21513Orientation.signs 17 0x90439372907292819071934191709174907270329281987173412170719491747140)) = box21513_15_gram12_run0 := by decide +kernel

private theorem box21513_15_gram12_run : box21513_15_gram11_left.bind (run row21513Orientation.signs 17 0x90439372907292819071934191709174907270329281987173412170719491747140) = box21513_15_gram12_run0 :=
  box21513_15_gram12_run0_eq

def box21513_15_gram12 : Tree 12 := .close 17 0x90439372907292819071934191709174907270329281987173412170719491747140
private theorem box21513_15_gram12_checked : box21513_15_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram12_run (by decide +kernel)

private def box21513_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram11_right.bind (run row21513Orientation.signs 8 0x21402130214332404297928191747140))).map Grid.toRows)
private def box21513_15_gram13_run0 : Option (Grid 12) := box21513_15_gram13_run0Rows.map Grid.ofRows
private theorem box21513_15_gram13_run0_eq : (box21513_15_gram11_right.bind (run row21513Orientation.signs 8 0x21402130214332404297928191747140)) = box21513_15_gram13_run0 := by decide +kernel

private theorem box21513_15_gram13_run : box21513_15_gram11_right.bind (run row21513Orientation.signs 8 0x21402130214332404297928191747140) = box21513_15_gram13_run0 :=
  box21513_15_gram13_run0_eq

def box21513_15_gram13 : Tree 12 := .close 8 0x21402130214332404297928191747140
private theorem box21513_15_gram13_checked : box21513_15_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram13_run (by decide +kernel)

def box21513_15_gram11 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box21513_15_gram12 box21513_15_gram13
private theorem box21513_15_gram11_checked : box21513_15_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram11_run box21513_15_gram11_left_eq box21513_15_gram11_right_eq box21513_15_gram12_checked box21513_15_gram13_checked

private def box21513_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram10_right.bind (run row21513Orientation.signs 1 0x7210))).map Grid.toRows)
private def box21513_15_gram14_run0 : Option (Grid 12) := box21513_15_gram14_run0Rows.map Grid.ofRows
private theorem box21513_15_gram14_run0_eq : (box21513_15_gram10_right.bind (run row21513Orientation.signs 1 0x7210)) = box21513_15_gram14_run0 := by decide +kernel

private theorem box21513_15_gram14_run : box21513_15_gram10_right.bind (run row21513Orientation.signs 1 0x7210) = box21513_15_gram14_run0 :=
  box21513_15_gram14_run0_eq

def box21513_15_gram14 : Tree 12 := .close 1 0x7210
private theorem box21513_15_gram14_checked : box21513_15_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram14_run (by decide +kernel)

def box21513_15_gram10 : Tree 12 := .split 1 0x7194 0 7 (161947394966441) box21513_15_gram11 box21513_15_gram14
private theorem box21513_15_gram10_checked : box21513_15_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram10_run box21513_15_gram10_left_eq box21513_15_gram10_right_eq box21513_15_gram11_checked box21513_15_gram14_checked

private theorem box21513_15_gram15_run : box21513_15_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram9_right

private def box21513_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram9_right 0 0 0 7 (168210209923456) false).map Grid.toRows)
private def box21513_15_gram15_left : Option (Grid 12) := box21513_15_gram15_leftRows.map Grid.ofRows
private theorem box21513_15_gram15_left_eq : splitChild? row21513Orientation.signs box21513_15_gram9_right 0 0 0 7 (168210209923456) false = box21513_15_gram15_left := by decide +kernel

private def box21513_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram9_right 0 0 0 7 (168210209923456) true).map Grid.toRows)
private def box21513_15_gram15_right : Option (Grid 12) := box21513_15_gram15_rightRows.map Grid.ofRows
private theorem box21513_15_gram15_right_eq : splitChild? row21513Orientation.signs box21513_15_gram9_right 0 0 0 7 (168210209923456) true = box21513_15_gram15_right := by decide +kernel

private theorem box21513_15_gram16_run : box21513_15_gram15_left.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram15_left :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram15_left

private def box21513_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram15_left 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box21513_15_gram16_left : Option (Grid 12) := box21513_15_gram16_leftRows.map Grid.ofRows
private theorem box21513_15_gram16_left_eq : splitChild? row21513Orientation.signs box21513_15_gram15_left 0 0 4 7 (-142265425513501) false = box21513_15_gram16_left := by decide +kernel

private def box21513_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram15_left 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box21513_15_gram16_right : Option (Grid 12) := box21513_15_gram16_rightRows.map Grid.ofRows
private theorem box21513_15_gram16_right_eq : splitChild? row21513Orientation.signs box21513_15_gram15_left 0 0 4 7 (-142265425513501) true = box21513_15_gram16_right := by decide +kernel

private def box21513_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram16_left.bind (run row21513Orientation.signs 11 0x42104297214392313240429792819341917471947140))).map Grid.toRows)
private def box21513_15_gram17_run0 : Option (Grid 12) := box21513_15_gram17_run0Rows.map Grid.ofRows
private theorem box21513_15_gram17_run0_eq : (box21513_15_gram16_left.bind (run row21513Orientation.signs 11 0x42104297214392313240429792819341917471947140)) = box21513_15_gram17_run0 := by decide +kernel

private theorem box21513_15_gram17_run : box21513_15_gram16_left.bind (run row21513Orientation.signs 11 0x42104297214392313240429792819341917471947140) = box21513_15_gram17_run0 :=
  box21513_15_gram17_run0_eq

def box21513_15_gram17 : Tree 12 := .close 11 0x42104297214392313240429792819341917471947140
private theorem box21513_15_gram17_checked : box21513_15_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram17_run (by decide +kernel)

private def box21513_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram16_right.bind (run row21513Orientation.signs 7 0x4072704242704297928191747140))).map Grid.toRows)
private def box21513_15_gram18_run0 : Option (Grid 12) := box21513_15_gram18_run0Rows.map Grid.ofRows
private theorem box21513_15_gram18_run0_eq : (box21513_15_gram16_right.bind (run row21513Orientation.signs 7 0x4072704242704297928191747140)) = box21513_15_gram18_run0 := by decide +kernel

private theorem box21513_15_gram18_run : box21513_15_gram16_right.bind (run row21513Orientation.signs 7 0x4072704242704297928191747140) = box21513_15_gram18_run0 :=
  box21513_15_gram18_run0_eq

def box21513_15_gram18 : Tree 12 := .close 7 0x4072704242704297928191747140
private theorem box21513_15_gram18_checked : box21513_15_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram18_run (by decide +kernel)

def box21513_15_gram16 : Tree 12 := .split 0 0x0 4 7 (-142265425513501) box21513_15_gram17 box21513_15_gram18
private theorem box21513_15_gram16_checked : box21513_15_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram16_run box21513_15_gram16_left_eq box21513_15_gram16_right_eq box21513_15_gram17_checked box21513_15_gram18_checked

private def box21513_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram15_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_15_gram19_run0 : Option (Grid 12) := box21513_15_gram19_run0Rows.map Grid.ofRows
private theorem box21513_15_gram19_run0_eq : (box21513_15_gram15_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_15_gram19_run0 := by decide +kernel

private theorem box21513_15_gram19_run : box21513_15_gram15_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_15_gram19_run0 :=
  box21513_15_gram19_run0_eq

private def box21513_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram19_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box21513_15_gram19_left : Option (Grid 12) := box21513_15_gram19_leftRows.map Grid.ofRows
private theorem box21513_15_gram19_left_eq : splitChild? row21513Orientation.signs box21513_15_gram19_run0 0 0 4 7 (-142265425513501) false = box21513_15_gram19_left := by decide +kernel

private def box21513_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram19_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box21513_15_gram19_right : Option (Grid 12) := box21513_15_gram19_rightRows.map Grid.ofRows
private theorem box21513_15_gram19_right_eq : splitChild? row21513Orientation.signs box21513_15_gram19_run0 0 0 4 7 (-142265425513501) true = box21513_15_gram19_right := by decide +kernel

private def box21513_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram19_left.bind (run row21513Orientation.signs 24 0x421042972143923132402130321042979275957491742153753295715471734071407194937491747532703273407140))).map Grid.toRows)
private def box21513_15_gram20_run0 : Option (Grid 12) := box21513_15_gram20_run0Rows.map Grid.ofRows
private theorem box21513_15_gram20_run0_eq : (box21513_15_gram19_left.bind (run row21513Orientation.signs 24 0x421042972143923132402130321042979275957491742153753295715471734071407194937491747532703273407140)) = box21513_15_gram20_run0 := by decide +kernel

private theorem box21513_15_gram20_run : box21513_15_gram19_left.bind (run row21513Orientation.signs 24 0x421042972143923132402130321042979275957491742153753295715471734071407194937491747532703273407140) = box21513_15_gram20_run0 :=
  box21513_15_gram20_run0_eq

def box21513_15_gram20 : Tree 12 := .close 24 0x421042972143923132402130321042979275957491742153753295715471734071407194937491747532703273407140
private theorem box21513_15_gram20_checked : box21513_15_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram20_run (by decide +kernel)

private def box21513_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram19_right.bind (run row21513Orientation.signs 7 0x4021214042979281987191747140))).map Grid.toRows)
private def box21513_15_gram21_run0 : Option (Grid 12) := box21513_15_gram21_run0Rows.map Grid.ofRows
private theorem box21513_15_gram21_run0_eq : (box21513_15_gram19_right.bind (run row21513Orientation.signs 7 0x4021214042979281987191747140)) = box21513_15_gram21_run0 := by decide +kernel

private theorem box21513_15_gram21_run : box21513_15_gram19_right.bind (run row21513Orientation.signs 7 0x4021214042979281987191747140) = box21513_15_gram21_run0 :=
  box21513_15_gram21_run0_eq

def box21513_15_gram21 : Tree 12 := .close 7 0x4021214042979281987191747140
private theorem box21513_15_gram21_checked : box21513_15_gram21.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram21_run (by decide +kernel)

def box21513_15_gram19 : Tree 12 := .split 1 0x7320 4 7 (-142265425513501) box21513_15_gram20 box21513_15_gram21
private theorem box21513_15_gram19_checked : box21513_15_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram19_run box21513_15_gram19_left_eq box21513_15_gram19_right_eq box21513_15_gram20_checked box21513_15_gram21_checked

def box21513_15_gram15 : Tree 12 := .split 0 0x0 0 7 (168210209923456) box21513_15_gram16 box21513_15_gram19
private theorem box21513_15_gram15_checked : box21513_15_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram15_run box21513_15_gram15_left_eq box21513_15_gram15_right_eq box21513_15_gram16_checked box21513_15_gram19_checked

def box21513_15_gram9 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box21513_15_gram10 box21513_15_gram15
private theorem box21513_15_gram9_checked : box21513_15_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram9_run box21513_15_gram9_left_eq box21513_15_gram9_right_eq box21513_15_gram10_checked box21513_15_gram15_checked

def box21513_15_gram1 : Tree 12 := .split 16 0x5410421050212130321021533210213032102153213032102153321071942153 0 7 (126721562197473) box21513_15_gram2 box21513_15_gram9
private theorem box21513_15_gram1_checked : box21513_15_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram1_run box21513_15_gram1_left_eq box21513_15_gram1_right_eq box21513_15_gram2_checked box21513_15_gram9_checked

private def box21513_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram0_right.bind (run row21513Orientation.signs 6 0x705454105021213032102153))).map Grid.toRows)
private def box21513_15_gram22_run0 : Option (Grid 12) := box21513_15_gram22_run0Rows.map Grid.ofRows
private theorem box21513_15_gram22_run0_eq : (box21513_15_gram0_right.bind (run row21513Orientation.signs 6 0x705454105021213032102153)) = box21513_15_gram22_run0 := by decide +kernel

private theorem box21513_15_gram22_run : box21513_15_gram0_right.bind (run row21513Orientation.signs 6 0x705454105021213032102153) = box21513_15_gram22_run0 :=
  box21513_15_gram22_run0_eq

private def box21513_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram22_run0 0 0 0 7 (150570781367793) false).map Grid.toRows)
private def box21513_15_gram22_left : Option (Grid 12) := box21513_15_gram22_leftRows.map Grid.ofRows
private theorem box21513_15_gram22_left_eq : splitChild? row21513Orientation.signs box21513_15_gram22_run0 0 0 0 7 (150570781367793) false = box21513_15_gram22_left := by decide +kernel

private def box21513_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram22_run0 0 0 0 7 (150570781367793) true).map Grid.toRows)
private def box21513_15_gram22_right : Option (Grid 12) := box21513_15_gram22_rightRows.map Grid.ofRows
private theorem box21513_15_gram22_right_eq : splitChild? row21513Orientation.signs box21513_15_gram22_run0 0 0 0 7 (150570781367793) true = box21513_15_gram22_right := by decide +kernel

private def box21513_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram22_left.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_15_gram23_run0 : Option (Grid 12) := box21513_15_gram23_run0Rows.map Grid.ofRows
private theorem box21513_15_gram23_run0_eq : (box21513_15_gram22_left.bind (run row21513Orientation.signs 1 0x7540)) = box21513_15_gram23_run0 := by decide +kernel

private theorem box21513_15_gram23_run : box21513_15_gram22_left.bind (run row21513Orientation.signs 1 0x7540) = box21513_15_gram23_run0 :=
  box21513_15_gram23_run0_eq

def box21513_15_gram23 : Tree 12 := .close 1 0x7540
private theorem box21513_15_gram23_checked : box21513_15_gram23.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram23_run (by decide +kernel)

private theorem box21513_15_gram24_run : box21513_15_gram22_right.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram22_right :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram22_right

private def box21513_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram22_right 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box21513_15_gram24_left : Option (Grid 12) := box21513_15_gram24_leftRows.map Grid.ofRows
private theorem box21513_15_gram24_left_eq : splitChild? row21513Orientation.signs box21513_15_gram22_right 0 0 4 7 (-74831993377562) false = box21513_15_gram24_left := by decide +kernel

private def box21513_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram22_right 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box21513_15_gram24_right : Option (Grid 12) := box21513_15_gram24_rightRows.map Grid.ofRows
private theorem box21513_15_gram24_right_eq : splitChild? row21513Orientation.signs box21513_15_gram22_right 0 0 4 7 (-74831993377562) true = box21513_15_gram24_right := by decide +kernel

private theorem box21513_15_gram25_run : box21513_15_gram24_left.bind (run row21513Orientation.signs 0 0x0) = box21513_15_gram24_left :=
  run_from_zero row21513Orientation.signs 0 box21513_15_gram24_left

private def box21513_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram24_left 0 0 0 7 (180134819508616) false).map Grid.toRows)
private def box21513_15_gram25_left : Option (Grid 12) := box21513_15_gram25_leftRows.map Grid.ofRows
private theorem box21513_15_gram25_left_eq : splitChild? row21513Orientation.signs box21513_15_gram24_left 0 0 0 7 (180134819508616) false = box21513_15_gram25_left := by decide +kernel

private def box21513_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram24_left 0 0 0 7 (180134819508616) true).map Grid.toRows)
private def box21513_15_gram25_right : Option (Grid 12) := box21513_15_gram25_rightRows.map Grid.ofRows
private theorem box21513_15_gram25_right_eq : splitChild? row21513Orientation.signs box21513_15_gram24_left 0 0 0 7 (180134819508616) true = box21513_15_gram25_right := by decide +kernel

private def box21513_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram25_left.bind (run row21513Orientation.signs 11 0x72407420429742707420429792819174427071407120))).map Grid.toRows)
private def box21513_15_gram26_run0 : Option (Grid 12) := box21513_15_gram26_run0Rows.map Grid.ofRows
private theorem box21513_15_gram26_run0_eq : (box21513_15_gram25_left.bind (run row21513Orientation.signs 11 0x72407420429742707420429792819174427071407120)) = box21513_15_gram26_run0 := by decide +kernel

private theorem box21513_15_gram26_run : box21513_15_gram25_left.bind (run row21513Orientation.signs 11 0x72407420429742707420429792819174427071407120) = box21513_15_gram26_run0 :=
  box21513_15_gram26_run0_eq

def box21513_15_gram26 : Tree 12 := .close 11 0x72407420429742707420429792819174427071407120
private theorem box21513_15_gram26_checked : box21513_15_gram26.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram26_run (by decide +kernel)

private def box21513_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram25_right.bind (run row21513Orientation.signs 2 0x73207120))).map Grid.toRows)
private def box21513_15_gram27_run0 : Option (Grid 12) := box21513_15_gram27_run0Rows.map Grid.ofRows
private theorem box21513_15_gram27_run0_eq : (box21513_15_gram25_right.bind (run row21513Orientation.signs 2 0x73207120)) = box21513_15_gram27_run0 := by decide +kernel

private theorem box21513_15_gram27_run : box21513_15_gram25_right.bind (run row21513Orientation.signs 2 0x73207120) = box21513_15_gram27_run0 :=
  box21513_15_gram27_run0_eq

private def box21513_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram27_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box21513_15_gram27_left : Option (Grid 12) := box21513_15_gram27_leftRows.map Grid.ofRows
private theorem box21513_15_gram27_left_eq : splitChild? row21513Orientation.signs box21513_15_gram27_run0 0 0 4 7 (-97309804089542) false = box21513_15_gram27_left := by decide +kernel

private def box21513_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram27_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box21513_15_gram27_right : Option (Grid 12) := box21513_15_gram27_rightRows.map Grid.ofRows
private theorem box21513_15_gram27_right_eq : splitChild? row21513Orientation.signs box21513_15_gram27_run0 0 0 4 7 (-97309804089542) true = box21513_15_gram27_right := by decide +kernel

private def box21513_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram27_left.bind (run row21513Orientation.signs 7 0x5021214042979281917471947140))).map Grid.toRows)
private def box21513_15_gram28_run0 : Option (Grid 12) := box21513_15_gram28_run0Rows.map Grid.ofRows
private theorem box21513_15_gram28_run0_eq : (box21513_15_gram27_left.bind (run row21513Orientation.signs 7 0x5021214042979281917471947140)) = box21513_15_gram28_run0 := by decide +kernel

private theorem box21513_15_gram28_run : box21513_15_gram27_left.bind (run row21513Orientation.signs 7 0x5021214042979281917471947140) = box21513_15_gram28_run0 :=
  box21513_15_gram28_run0_eq

def box21513_15_gram28 : Tree 12 := .close 7 0x5021214042979281917471947140
private theorem box21513_15_gram28_checked : box21513_15_gram28.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram28_run (by decide +kernel)

private def box21513_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram27_right.bind (run row21513Orientation.signs 8 0x74204297923193749174427073407140))).map Grid.toRows)
private def box21513_15_gram29_run0 : Option (Grid 12) := box21513_15_gram29_run0Rows.map Grid.ofRows
private theorem box21513_15_gram29_run0_eq : (box21513_15_gram27_right.bind (run row21513Orientation.signs 8 0x74204297923193749174427073407140)) = box21513_15_gram29_run0 := by decide +kernel

private theorem box21513_15_gram29_run : box21513_15_gram27_right.bind (run row21513Orientation.signs 8 0x74204297923193749174427073407140) = box21513_15_gram29_run0 :=
  box21513_15_gram29_run0_eq

def box21513_15_gram29 : Tree 12 := .close 8 0x74204297923193749174427073407140
private theorem box21513_15_gram29_checked : box21513_15_gram29.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram29_run (by decide +kernel)

def box21513_15_gram27 : Tree 12 := .split 2 0x73207120 4 7 (-97309804089542) box21513_15_gram28 box21513_15_gram29
private theorem box21513_15_gram27_checked : box21513_15_gram27.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram27_run box21513_15_gram27_left_eq box21513_15_gram27_right_eq box21513_15_gram28_checked box21513_15_gram29_checked

def box21513_15_gram25 : Tree 12 := .split 0 0x0 0 7 (180134819508616) box21513_15_gram26 box21513_15_gram27
private theorem box21513_15_gram25_checked : box21513_15_gram25.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box21513_15_gram25_run box21513_15_gram25_left_eq box21513_15_gram25_right_eq box21513_15_gram26_checked box21513_15_gram27_checked

private def box21513_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram24_right.bind (run row21513Orientation.signs 3 0x735454105074))).map Grid.toRows)
private def box21513_15_gram30_run0 : Option (Grid 12) := box21513_15_gram30_run0Rows.map Grid.ofRows
private theorem box21513_15_gram30_run0_eq : (box21513_15_gram24_right.bind (run row21513Orientation.signs 3 0x735454105074)) = box21513_15_gram30_run0 := by decide +kernel

private theorem box21513_15_gram30_run : box21513_15_gram24_right.bind (run row21513Orientation.signs 3 0x735454105074) = box21513_15_gram30_run0 :=
  box21513_15_gram30_run0_eq

private def box21513_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram30_run0 0 0 0 7 (180134819508616) false).map Grid.toRows)
private def box21513_15_gram30_left : Option (Grid 12) := box21513_15_gram30_leftRows.map Grid.ofRows
private theorem box21513_15_gram30_left_eq : splitChild? row21513Orientation.signs box21513_15_gram30_run0 0 0 0 7 (180134819508616) false = box21513_15_gram30_left := by decide +kernel

private def box21513_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram30_run0 0 0 0 7 (180134819508616) true).map Grid.toRows)
private def box21513_15_gram30_right : Option (Grid 12) := box21513_15_gram30_rightRows.map Grid.ofRows
private theorem box21513_15_gram30_right_eq : splitChild? row21513Orientation.signs box21513_15_gram30_run0 0 0 0 7 (180134819508616) true = box21513_15_gram30_right := by decide +kernel

private def box21513_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram30_left.bind (run row21513Orientation.signs 8 0x70547453735270525341504154707540))).map Grid.toRows)
private def box21513_15_gram31_run0 : Option (Grid 12) := box21513_15_gram31_run0Rows.map Grid.ofRows
private theorem box21513_15_gram31_run0_eq : (box21513_15_gram30_left.bind (run row21513Orientation.signs 8 0x70547453735270525341504154707540)) = box21513_15_gram31_run0 := by decide +kernel

private theorem box21513_15_gram31_run : box21513_15_gram30_left.bind (run row21513Orientation.signs 8 0x70547453735270525341504154707540) = box21513_15_gram31_run0 :=
  box21513_15_gram31_run0_eq

def box21513_15_gram31 : Tree 12 := .close 8 0x70547453735270525341504154707540
private theorem box21513_15_gram31_checked : box21513_15_gram31.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram31_run (by decide +kernel)

private def box21513_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram30_right.bind (run row21513Orientation.signs 1 0x7130))).map Grid.toRows)
private def box21513_15_gram32_run0 : Option (Grid 12) := box21513_15_gram32_run0Rows.map Grid.ofRows
private theorem box21513_15_gram32_run0_eq : (box21513_15_gram30_right.bind (run row21513Orientation.signs 1 0x7130)) = box21513_15_gram32_run0 := by decide +kernel

private theorem box21513_15_gram32_run : box21513_15_gram30_right.bind (run row21513Orientation.signs 1 0x7130) = box21513_15_gram32_run0 :=
  box21513_15_gram32_run0_eq

private def box21513_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram32_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box21513_15_gram32_left : Option (Grid 12) := box21513_15_gram32_leftRows.map Grid.ofRows
private theorem box21513_15_gram32_left_eq : splitChild? row21513Orientation.signs box21513_15_gram32_run0 0 0 4 7 (-52354182665582) false = box21513_15_gram32_left := by decide +kernel

private def box21513_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram32_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box21513_15_gram32_right : Option (Grid 12) := box21513_15_gram32_rightRows.map Grid.ofRows
private theorem box21513_15_gram32_right_eq : splitChild? row21513Orientation.signs box21513_15_gram32_run0 0 0 4 7 (-52354182665582) true = box21513_15_gram32_right := by decide +kernel

private def box21513_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram32_left.bind (run row21513Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box21513_15_gram33_run0 : Option (Grid 12) := box21513_15_gram33_run0Rows.map Grid.ofRows
private theorem box21513_15_gram33_run0_eq : (box21513_15_gram32_left.bind (run row21513Orientation.signs 4 0x7420429792744270)) = box21513_15_gram33_run0 := by decide +kernel

private theorem box21513_15_gram33_run : box21513_15_gram32_left.bind (run row21513Orientation.signs 4 0x7420429792744270) = box21513_15_gram33_run0 :=
  box21513_15_gram33_run0_eq

def box21513_15_gram33 : Tree 12 := .close 4 0x7420429792744270
private theorem box21513_15_gram33_checked : box21513_15_gram33.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram33_run (by decide +kernel)

private def box21513_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram32_right.bind (run row21513Orientation.signs 4 0x5074547142977140))).map Grid.toRows)
private def box21513_15_gram34_run0 : Option (Grid 12) := box21513_15_gram34_run0Rows.map Grid.ofRows
private theorem box21513_15_gram34_run0_eq : (box21513_15_gram32_right.bind (run row21513Orientation.signs 4 0x5074547142977140)) = box21513_15_gram34_run0 := by decide +kernel

private theorem box21513_15_gram34_run : box21513_15_gram32_right.bind (run row21513Orientation.signs 4 0x5074547142977140) = box21513_15_gram34_run0 :=
  box21513_15_gram34_run0_eq

private def box21513_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram34_run0 0 0 0 7 (194916838579027) false).map Grid.toRows)
private def box21513_15_gram34_left : Option (Grid 12) := box21513_15_gram34_leftRows.map Grid.ofRows
private theorem box21513_15_gram34_left_eq : splitChild? row21513Orientation.signs box21513_15_gram34_run0 0 0 0 7 (194916838579027) false = box21513_15_gram34_left := by decide +kernel

private def box21513_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_15_gram34_run0 0 0 0 7 (194916838579027) true).map Grid.toRows)
private def box21513_15_gram34_right : Option (Grid 12) := box21513_15_gram34_rightRows.map Grid.ofRows
private theorem box21513_15_gram34_right_eq : splitChild? row21513Orientation.signs box21513_15_gram34_run0 0 0 0 7 (194916838579027) true = box21513_15_gram34_right := by decide +kernel

private def box21513_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram34_left.bind (run row21513Orientation.signs 3 0x754242707540))).map Grid.toRows)
private def box21513_15_gram35_run0 : Option (Grid 12) := box21513_15_gram35_run0Rows.map Grid.ofRows
private theorem box21513_15_gram35_run0_eq : (box21513_15_gram34_left.bind (run row21513Orientation.signs 3 0x754242707540)) = box21513_15_gram35_run0 := by decide +kernel

private theorem box21513_15_gram35_run : box21513_15_gram34_left.bind (run row21513Orientation.signs 3 0x754242707540) = box21513_15_gram35_run0 :=
  box21513_15_gram35_run0_eq

def box21513_15_gram35 : Tree 12 := .close 3 0x754242707540
private theorem box21513_15_gram35_checked : box21513_15_gram35.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box21513_15_gram35_run (by decide +kernel)

private def box21513_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_15_gram34_right.bind (run row21513Orientation.signs 5 0x74204297927474204270))).map Grid.toRows)
private def box21513_15_gram36_run0 : Option (Grid 12) := box21513_15_gram36_run0Rows.map Grid.ofRows
private theorem box21513_15_gram36_run0_eq : (box21513_15_gram34_right.bind (run row21513Orientation.signs 5 0x74204297927474204270)) = box21513_15_gram36_run0 := by decide +kernel

private theorem box21513_15_gram36_run : box21513_15_gram34_right.bind (run row21513Orientation.signs 5 0x74204297927474204270) = box21513_15_gram36_run0 :=
  box21513_15_gram36_run0_eq

def box21513_15_gram36 : Tree 12 := .close 5 0x74204297927474204270
private theorem box21513_15_gram36_checked : box21513_15_gram36.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box21513_15_gram36_run (by decide +kernel)

def box21513_15_gram34 : Tree 12 := .split 4 0x5074547142977140 0 7 (194916838579027) box21513_15_gram35 box21513_15_gram36
private theorem box21513_15_gram34_checked : box21513_15_gram34.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram34_run box21513_15_gram34_left_eq box21513_15_gram34_right_eq box21513_15_gram35_checked box21513_15_gram36_checked

def box21513_15_gram32 : Tree 12 := .split 1 0x7130 4 7 (-52354182665582) box21513_15_gram33 box21513_15_gram34
private theorem box21513_15_gram32_checked : box21513_15_gram32.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram32_run box21513_15_gram32_left_eq box21513_15_gram32_right_eq box21513_15_gram33_checked box21513_15_gram34_checked

def box21513_15_gram30 : Tree 12 := .split 3 0x735454105074 0 7 (180134819508616) box21513_15_gram31 box21513_15_gram32
private theorem box21513_15_gram30_checked : box21513_15_gram30.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram30_run box21513_15_gram30_left_eq box21513_15_gram30_right_eq box21513_15_gram31_checked box21513_15_gram32_checked

def box21513_15_gram24 : Tree 12 := .split 0 0x0 4 7 (-74831993377562) box21513_15_gram25 box21513_15_gram30
private theorem box21513_15_gram24_checked : box21513_15_gram24.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram24_run box21513_15_gram24_left_eq box21513_15_gram24_right_eq box21513_15_gram25_checked box21513_15_gram30_checked

def box21513_15_gram22 : Tree 12 := .split 6 0x705454105021213032102153 0 7 (150570781367793) box21513_15_gram23 box21513_15_gram24
private theorem box21513_15_gram22_checked : box21513_15_gram22.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_15_gram22_run box21513_15_gram22_left_eq box21513_15_gram22_right_eq box21513_15_gram23_checked box21513_15_gram24_checked

def box21513_15_gram0 : Tree 12 := .split 17 0x54324231213032102153213032102153423021303210215376827382708221303210 4 7 (-119787614801521) box21513_15_gram1 box21513_15_gram22
private theorem box21513_15_gram0_checked : box21513_15_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_15_start = true :=
  Tree.checkToFrom_split_eq box21513_15_gram0_run box21513_15_gram0_left_eq box21513_15_gram0_right_eq box21513_15_gram1_checked box21513_15_gram22_checked

def box21513_15 : CoherenceTree 12 := .box box21513_15_gram0

theorem box21513_15_checked : box21513_15.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21513_15_gram0)
    box21513_15_start_eq box21513_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
