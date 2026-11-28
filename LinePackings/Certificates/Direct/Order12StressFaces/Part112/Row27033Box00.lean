module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27033_0_start : Option (Grid 12) := box27033_0_startRows.map Grid.ofRows
private theorem box27033_0_start_eq : (some (angleStart row27033Pattern row27033Cuts (203787883138514, 204157319045446))) = box27033_0_start := by decide +kernel

private def box27033_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_start.bind (run row27033Orientation.signs 12 0x213032105491934150412130321092b7915476b254912130))).map Grid.toRows)
private def box27033_0_gram0_run0 : Option (Grid 12) := box27033_0_gram0_run0Rows.map Grid.ofRows
private theorem box27033_0_gram0_run0_eq : (box27033_0_start.bind (run row27033Orientation.signs 12 0x213032105491934150412130321092b7915476b254912130)) = box27033_0_gram0_run0 := by decide +kernel

private theorem box27033_0_gram0_run : box27033_0_start.bind (run row27033Orientation.signs 12 0x213032105491934150412130321092b7915476b254912130) = box27033_0_gram0_run0 :=
  box27033_0_gram0_run0_eq

private def box27033_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box27033_0_gram0_left : Option (Grid 12) := box27033_0_gram0_leftRows.map Grid.ofRows
private theorem box27033_0_gram0_left_eq : splitChild? row27033Orientation.signs box27033_0_gram0_run0 0 0 0 7 (108883598559678) false = box27033_0_gram0_left := by decide +kernel

private def box27033_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box27033_0_gram0_right : Option (Grid 12) := box27033_0_gram0_rightRows.map Grid.ofRows
private theorem box27033_0_gram0_right_eq : splitChild? row27033Orientation.signs box27033_0_gram0_run0 0 0 0 7 (108883598559678) true = box27033_0_gram0_right := by decide +kernel

private theorem box27033_0_gram1_run : box27033_0_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_0_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_0_gram0_left

private def box27033_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram0_left 0 0 4 7 (-111320701832466) false).map Grid.toRows)
private def box27033_0_gram1_left : Option (Grid 12) := box27033_0_gram1_leftRows.map Grid.ofRows
private theorem box27033_0_gram1_left_eq : splitChild? row27033Orientation.signs box27033_0_gram0_left 0 0 4 7 (-111320701832466) false = box27033_0_gram1_left := by decide +kernel

private def box27033_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram0_left 0 0 4 7 (-111320701832466) true).map Grid.toRows)
private def box27033_0_gram1_right : Option (Grid 12) := box27033_0_gram1_rightRows.map Grid.ofRows
private theorem box27033_0_gram1_right_eq : splitChild? row27033Orientation.signs box27033_0_gram0_left 0 0 4 7 (-111320701832466) true = box27033_0_gram1_right := by decide +kernel

private theorem box27033_0_gram2_run : box27033_0_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_0_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_0_gram1_left

private def box27033_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram1_left 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27033_0_gram2_left : Option (Grid 12) := box27033_0_gram2_leftRows.map Grid.ofRows
private theorem box27033_0_gram2_left_eq : splitChild? row27033Orientation.signs box27033_0_gram1_left 0 0 0 7 (61246738316794) false = box27033_0_gram2_left := by decide +kernel

private def box27033_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram1_left 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27033_0_gram2_right : Option (Grid 12) := box27033_0_gram2_rightRows.map Grid.ofRows
private theorem box27033_0_gram2_right_eq : splitChild? row27033Orientation.signs box27033_0_gram1_left 0 0 0 7 (61246738316794) true = box27033_0_gram2_right := by decide +kernel

private def box27033_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram2_left.bind (run row27033Orientation.signs 8 0x60727640607276406072764060727640))).map Grid.toRows)
private def box27033_0_gram3_run0 : Option (Grid 12) := box27033_0_gram3_run0Rows.map Grid.ofRows
private theorem box27033_0_gram3_run0_eq : (box27033_0_gram2_left.bind (run row27033Orientation.signs 8 0x60727640607276406072764060727640)) = box27033_0_gram3_run0 := by decide +kernel

private theorem box27033_0_gram3_run : box27033_0_gram2_left.bind (run row27033Orientation.signs 8 0x60727640607276406072764060727640) = box27033_0_gram3_run0 :=
  box27033_0_gram3_run0_eq

private def box27033_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram3_run0 0 0 4 7 (-157739010438956) false).map Grid.toRows)
private def box27033_0_gram3_left : Option (Grid 12) := box27033_0_gram3_leftRows.map Grid.ofRows
private theorem box27033_0_gram3_left_eq : splitChild? row27033Orientation.signs box27033_0_gram3_run0 0 0 4 7 (-157739010438956) false = box27033_0_gram3_left := by decide +kernel

private def box27033_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram3_run0 0 0 4 7 (-157739010438956) true).map Grid.toRows)
private def box27033_0_gram3_right : Option (Grid 12) := box27033_0_gram3_rightRows.map Grid.ofRows
private theorem box27033_0_gram3_right_eq : splitChild? row27033Orientation.signs box27033_0_gram3_run0 0 0 4 7 (-157739010438956) true = box27033_0_gram3_right := by decide +kernel

private def box27033_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram3_left.bind (run row27033Orientation.signs 9 0x607276406072764060727640607276404297))).map Grid.toRows)
private def box27033_0_gram4_run0 : Option (Grid 12) := box27033_0_gram4_run0Rows.map Grid.ofRows
private theorem box27033_0_gram4_run0_eq : (box27033_0_gram3_left.bind (run row27033Orientation.signs 9 0x607276406072764060727640607276404297)) = box27033_0_gram4_run0 := by decide +kernel

private theorem box27033_0_gram4_run : box27033_0_gram3_left.bind (run row27033Orientation.signs 9 0x607276406072764060727640607276404297) = box27033_0_gram4_run0 :=
  box27033_0_gram4_run0_eq

private def box27033_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram4_run0 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27033_0_gram4_left : Option (Grid 12) := box27033_0_gram4_leftRows.map Grid.ofRows
private theorem box27033_0_gram4_left_eq : splitChild? row27033Orientation.signs box27033_0_gram4_run0 0 0 0 7 (37428308195352) false = box27033_0_gram4_left := by decide +kernel

private def box27033_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram4_run0 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27033_0_gram4_right : Option (Grid 12) := box27033_0_gram4_rightRows.map Grid.ofRows
private theorem box27033_0_gram4_right_eq : splitChild? row27033Orientation.signs box27033_0_gram4_run0 0 0 0 7 (37428308195352) true = box27033_0_gram4_right := by decide +kernel

private def box27033_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram4_left.bind (run row27033Orientation.signs 13 0x642042b99276607550747562b47076407540b072b06260424270))).map Grid.toRows)
private def box27033_0_gram5_run0 : Option (Grid 12) := box27033_0_gram5_run0Rows.map Grid.ofRows
private theorem box27033_0_gram5_run0_eq : (box27033_0_gram4_left.bind (run row27033Orientation.signs 13 0x642042b99276607550747562b47076407540b072b06260424270)) = box27033_0_gram5_run0 := by decide +kernel

private theorem box27033_0_gram5_run : box27033_0_gram4_left.bind (run row27033Orientation.signs 13 0x642042b99276607550747562b47076407540b072b06260424270) = box27033_0_gram5_run0 :=
  box27033_0_gram5_run0_eq

def box27033_0_gram5 : Tree 12 := .close 13 0x642042b99276607550747562b47076407540b072b06260424270
private theorem box27033_0_gram5_checked : box27033_0_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27033_0_gram5_run (by decide +kernel)

private def box27033_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram4_right.bind (run row27033Orientation.signs 19 0x7361734163416170716076407140614071306310735460727560764061406072764073407320))).map Grid.toRows)
private def box27033_0_gram6_run0 : Option (Grid 12) := box27033_0_gram6_run0Rows.map Grid.ofRows
private theorem box27033_0_gram6_run0_eq : (box27033_0_gram4_right.bind (run row27033Orientation.signs 19 0x7361734163416170716076407140614071306310735460727560764061406072764073407320)) = box27033_0_gram6_run0 := by decide +kernel

private theorem box27033_0_gram6_run : box27033_0_gram4_right.bind (run row27033Orientation.signs 19 0x7361734163416170716076407140614071306310735460727560764061406072764073407320) = box27033_0_gram6_run0 :=
  box27033_0_gram6_run0_eq

def box27033_0_gram6 : Tree 12 := .close 19 0x7361734163416170716076407140614071306310735460727560764061406072764073407320
private theorem box27033_0_gram6_checked : box27033_0_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram6_run (by decide +kernel)

def box27033_0_gram4 : Tree 12 := .split 9 0x607276406072764060727640607276404297 0 7 (37428308195352) box27033_0_gram5 box27033_0_gram6
private theorem box27033_0_gram4_checked : box27033_0_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_0_gram4_run box27033_0_gram4_left_eq box27033_0_gram4_right_eq box27033_0_gram5_checked box27033_0_gram6_checked

private def box27033_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram3_right.bind (run row27033Orientation.signs 5 0x40766074706460727640))).map Grid.toRows)
private def box27033_0_gram7_run0 : Option (Grid 12) := box27033_0_gram7_run0Rows.map Grid.ofRows
private theorem box27033_0_gram7_run0_eq : (box27033_0_gram3_right.bind (run row27033Orientation.signs 5 0x40766074706460727640)) = box27033_0_gram7_run0 := by decide +kernel

private theorem box27033_0_gram7_run : box27033_0_gram3_right.bind (run row27033Orientation.signs 5 0x40766074706460727640) = box27033_0_gram7_run0 :=
  box27033_0_gram7_run0_eq

def box27033_0_gram7 : Tree 12 := .close 5 0x40766074706460727640
private theorem box27033_0_gram7_checked : box27033_0_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram7_run (by decide +kernel)

def box27033_0_gram3 : Tree 12 := .split 8 0x60727640607276406072764060727640 4 7 (-157739010438956) box27033_0_gram4 box27033_0_gram7
private theorem box27033_0_gram3_checked : box27033_0_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_0_gram3_run box27033_0_gram3_left_eq box27033_0_gram3_right_eq box27033_0_gram4_checked box27033_0_gram7_checked

private def box27033_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram2_right.bind (run row27033Orientation.signs 2 0x60727320))).map Grid.toRows)
private def box27033_0_gram8_run0 : Option (Grid 12) := box27033_0_gram8_run0Rows.map Grid.ofRows
private theorem box27033_0_gram8_run0_eq : (box27033_0_gram2_right.bind (run row27033Orientation.signs 2 0x60727320)) = box27033_0_gram8_run0 := by decide +kernel

private theorem box27033_0_gram8_run : box27033_0_gram2_right.bind (run row27033Orientation.signs 2 0x60727320) = box27033_0_gram8_run0 :=
  box27033_0_gram8_run0_eq

private def box27033_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram8_run0 0 0 4 7 (-157739010438956) false).map Grid.toRows)
private def box27033_0_gram8_left : Option (Grid 12) := box27033_0_gram8_leftRows.map Grid.ofRows
private theorem box27033_0_gram8_left_eq : splitChild? row27033Orientation.signs box27033_0_gram8_run0 0 0 4 7 (-157739010438956) false = box27033_0_gram8_left := by decide +kernel

private def box27033_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram8_run0 0 0 4 7 (-157739010438956) true).map Grid.toRows)
private def box27033_0_gram8_right : Option (Grid 12) := box27033_0_gram8_rightRows.map Grid.ofRows
private theorem box27033_0_gram8_right_eq : splitChild? row27033Orientation.signs box27033_0_gram8_run0 0 0 4 7 (-157739010438956) true = box27033_0_gram8_right := by decide +kernel

private def box27033_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram8_left.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_0_gram9_run0 : Option (Grid 12) := box27033_0_gram9_run0Rows.map Grid.ofRows
private theorem box27033_0_gram9_run0_eq : (box27033_0_gram8_left.bind (run row27033Orientation.signs 1 0x4297)) = box27033_0_gram9_run0 := by decide +kernel

private theorem box27033_0_gram9_run : box27033_0_gram8_left.bind (run row27033Orientation.signs 1 0x4297) = box27033_0_gram9_run0 :=
  box27033_0_gram9_run0_eq

private def box27033_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram9_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27033_0_gram9_left : Option (Grid 12) := box27033_0_gram9_leftRows.map Grid.ofRows
private theorem box27033_0_gram9_left_eq : splitChild? row27033Orientation.signs box27033_0_gram9_run0 0 0 0 7 (85065168438236) false = box27033_0_gram9_left := by decide +kernel

private def box27033_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram9_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27033_0_gram9_right : Option (Grid 12) := box27033_0_gram9_rightRows.map Grid.ofRows
private theorem box27033_0_gram9_right_eq : splitChild? row27033Orientation.signs box27033_0_gram9_run0 0 0 0 7 (85065168438236) true = box27033_0_gram9_right := by decide +kernel

private def box27033_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram9_left.bind (run row27033Orientation.signs 15 0x214021304210321042979276423121607640614021306072327076407340))).map Grid.toRows)
private def box27033_0_gram10_run0 : Option (Grid 12) := box27033_0_gram10_run0Rows.map Grid.ofRows
private theorem box27033_0_gram10_run0_eq : (box27033_0_gram9_left.bind (run row27033Orientation.signs 15 0x214021304210321042979276423121607640614021306072327076407340)) = box27033_0_gram10_run0 := by decide +kernel

private theorem box27033_0_gram10_run : box27033_0_gram9_left.bind (run row27033Orientation.signs 15 0x214021304210321042979276423121607640614021306072327076407340) = box27033_0_gram10_run0 :=
  box27033_0_gram10_run0_eq

def box27033_0_gram10 : Tree 12 := .close 15 0x214021304210321042979276423121607640614021306072327076407340
private theorem box27033_0_gram10_checked : box27033_0_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27033_0_gram10_run (by decide +kernel)

private def box27033_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram9_right.bind (run row27033Orientation.signs 16 0x312032b773949364216063406140632060727640604242314270327073407320))).map Grid.toRows)
private def box27033_0_gram11_run0 : Option (Grid 12) := box27033_0_gram11_run0Rows.map Grid.ofRows
private theorem box27033_0_gram11_run0_eq : (box27033_0_gram9_right.bind (run row27033Orientation.signs 16 0x312032b773949364216063406140632060727640604242314270327073407320)) = box27033_0_gram11_run0 := by decide +kernel

private theorem box27033_0_gram11_run : box27033_0_gram9_right.bind (run row27033Orientation.signs 16 0x312032b773949364216063406140632060727640604242314270327073407320) = box27033_0_gram11_run0 :=
  box27033_0_gram11_run0_eq

def box27033_0_gram11 : Tree 12 := .close 16 0x312032b773949364216063406140632060727640604242314270327073407320
private theorem box27033_0_gram11_checked : box27033_0_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram11_run (by decide +kernel)

def box27033_0_gram9 : Tree 12 := .split 1 0x4297 0 7 (85065168438236) box27033_0_gram10 box27033_0_gram11
private theorem box27033_0_gram9_checked : box27033_0_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27033_0_gram9_run box27033_0_gram9_left_eq box27033_0_gram9_right_eq box27033_0_gram10_checked box27033_0_gram11_checked

private def box27033_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram8_right.bind (run row27033Orientation.signs 10 0x7650764075405076607470645064607264707640))).map Grid.toRows)
private def box27033_0_gram12_run0 : Option (Grid 12) := box27033_0_gram12_run0Rows.map Grid.ofRows
private theorem box27033_0_gram12_run0_eq : (box27033_0_gram8_right.bind (run row27033Orientation.signs 10 0x7650764075405076607470645064607264707640)) = box27033_0_gram12_run0 := by decide +kernel

private theorem box27033_0_gram12_run : box27033_0_gram8_right.bind (run row27033Orientation.signs 10 0x7650764075405076607470645064607264707640) = box27033_0_gram12_run0 :=
  box27033_0_gram12_run0_eq

def box27033_0_gram12 : Tree 12 := .close 10 0x7650764075405076607470645064607264707640
private theorem box27033_0_gram12_checked : box27033_0_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram12_run (by decide +kernel)

def box27033_0_gram8 : Tree 12 := .split 2 0x60727320 4 7 (-157739010438956) box27033_0_gram9 box27033_0_gram12
private theorem box27033_0_gram8_checked : box27033_0_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_0_gram8_run box27033_0_gram8_left_eq box27033_0_gram8_right_eq box27033_0_gram9_checked box27033_0_gram12_checked

def box27033_0_gram2 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27033_0_gram3 box27033_0_gram8
private theorem box27033_0_gram2_checked : box27033_0_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_0_gram2_run box27033_0_gram2_left_eq box27033_0_gram2_right_eq box27033_0_gram3_checked box27033_0_gram8_checked

private def box27033_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram1_right.bind (run row27033Orientation.signs 4 0x7064607276406074))).map Grid.toRows)
private def box27033_0_gram13_run0 : Option (Grid 12) := box27033_0_gram13_run0Rows.map Grid.ofRows
private theorem box27033_0_gram13_run0_eq : (box27033_0_gram1_right.bind (run row27033Orientation.signs 4 0x7064607276406074)) = box27033_0_gram13_run0 := by decide +kernel

private theorem box27033_0_gram13_run : box27033_0_gram1_right.bind (run row27033Orientation.signs 4 0x7064607276406074) = box27033_0_gram13_run0 :=
  box27033_0_gram13_run0_eq

def box27033_0_gram13 : Tree 12 := .close 4 0x7064607276406074
private theorem box27033_0_gram13_checked : box27033_0_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram13_run (by decide +kernel)

def box27033_0_gram1 : Tree 12 := .split 0 0x0 4 7 (-111320701832466) box27033_0_gram2 box27033_0_gram13
private theorem box27033_0_gram1_checked : box27033_0_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_0_gram1_run box27033_0_gram1_left_eq box27033_0_gram1_right_eq box27033_0_gram2_checked box27033_0_gram13_checked

private def box27033_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram0_right.bind (run row27033Orientation.signs 13 0x914393419041914393419143936463406310b072b06261406072))).map Grid.toRows)
private def box27033_0_gram14_run0 : Option (Grid 12) := box27033_0_gram14_run0Rows.map Grid.ofRows
private theorem box27033_0_gram14_run0_eq : (box27033_0_gram0_right.bind (run row27033Orientation.signs 13 0x914393419041914393419143936463406310b072b06261406072)) = box27033_0_gram14_run0 := by decide +kernel

private theorem box27033_0_gram14_run : box27033_0_gram0_right.bind (run row27033Orientation.signs 13 0x914393419041914393419143936463406310b072b06261406072) = box27033_0_gram14_run0 :=
  box27033_0_gram14_run0_eq

private def box27033_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram14_run0 0 0 4 7 (-111320701832466) false).map Grid.toRows)
private def box27033_0_gram14_left : Option (Grid 12) := box27033_0_gram14_leftRows.map Grid.ofRows
private theorem box27033_0_gram14_left_eq : splitChild? row27033Orientation.signs box27033_0_gram14_run0 0 0 4 7 (-111320701832466) false = box27033_0_gram14_left := by decide +kernel

private def box27033_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram14_run0 0 0 4 7 (-111320701832466) true).map Grid.toRows)
private def box27033_0_gram14_right : Option (Grid 12) := box27033_0_gram14_rightRows.map Grid.ofRows
private theorem box27033_0_gram14_right_eq : splitChild? row27033Orientation.signs box27033_0_gram14_run0 0 0 4 7 (-111320701832466) true = box27033_0_gram14_right := by decide +kernel

private def box27033_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram14_left.bind (run row27033Orientation.signs 26 0x93419031914393419143934191439341914393419143934191439341914393419143934191439341914393417194736491439341))).map Grid.toRows)
private def box27033_0_gram15_run0 : Option (Grid 12) := box27033_0_gram15_run0Rows.map Grid.ofRows
private theorem box27033_0_gram15_run0_eq : (box27033_0_gram14_left.bind (run row27033Orientation.signs 26 0x93419031914393419143934191439341914393419143934191439341914393419143934191439341914393417194736491439341)) = box27033_0_gram15_run0 := by decide +kernel

private theorem box27033_0_gram15_run : box27033_0_gram14_left.bind (run row27033Orientation.signs 26 0x93419031914393419143934191439341914393419143934191439341914393419143934191439341914393417194736491439341) = box27033_0_gram15_run0 :=
  box27033_0_gram15_run0_eq

private def box27033_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram15_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27033_0_gram15_left : Option (Grid 12) := box27033_0_gram15_leftRows.map Grid.ofRows
private theorem box27033_0_gram15_left_eq : splitChild? row27033Orientation.signs box27033_0_gram15_run0 0 0 0 7 (156520458802562) false = box27033_0_gram15_left := by decide +kernel

private def box27033_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_0_gram15_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27033_0_gram15_right : Option (Grid 12) := box27033_0_gram15_rightRows.map Grid.ofRows
private theorem box27033_0_gram15_right_eq : splitChild? row27033Orientation.signs box27033_0_gram15_run0 0 0 0 7 (156520458802562) true = box27033_0_gram15_right := by decide +kernel

private def box27033_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram15_left.bind (run row27033Orientation.signs 28 0x9130931091439043907292b19341b1409140213093103210b096b194907292b19031b4902160b14091406140b194b072907260729031b490))).map Grid.toRows)
private def box27033_0_gram16_run0 : Option (Grid 12) := box27033_0_gram16_run0Rows.map Grid.ofRows
private theorem box27033_0_gram16_run0_eq : (box27033_0_gram15_left.bind (run row27033Orientation.signs 28 0x9130931091439043907292b19341b1409140213093103210b096b194907292b19031b4902160b14091406140b194b072907260729031b490)) = box27033_0_gram16_run0 := by decide +kernel

private theorem box27033_0_gram16_run : box27033_0_gram15_left.bind (run row27033Orientation.signs 28 0x9130931091439043907292b19341b1409140213093103210b096b194907292b19031b4902160b14091406140b194b072907260729031b490) = box27033_0_gram16_run0 :=
  box27033_0_gram16_run0_eq

def box27033_0_gram16 : Tree 12 := .close 28 0x9130931091439043907292b19341b1409140213093103210b096b194907292b19031b4902160b14091406140b194b072907260729031b490
private theorem box27033_0_gram16_checked : box27033_0_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27033_0_gram16_run (by decide +kernel)

private def box27033_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram15_right.bind (run row27033Orientation.signs 17 0x9173914373b271b29362b13292312130321063b921b7b194b3723270b14071307320))).map Grid.toRows)
private def box27033_0_gram17_run0 : Option (Grid 12) := box27033_0_gram17_run0Rows.map Grid.ofRows
private theorem box27033_0_gram17_run0_eq : (box27033_0_gram15_right.bind (run row27033Orientation.signs 17 0x9173914373b271b29362b13292312130321063b921b7b194b3723270b14071307320)) = box27033_0_gram17_run0 := by decide +kernel

private theorem box27033_0_gram17_run : box27033_0_gram15_right.bind (run row27033Orientation.signs 17 0x9173914373b271b29362b13292312130321063b921b7b194b3723270b14071307320) = box27033_0_gram17_run0 :=
  box27033_0_gram17_run0_eq

def box27033_0_gram17 : Tree 12 := .close 17 0x9173914373b271b29362b13292312130321063b921b7b194b3723270b14071307320
private theorem box27033_0_gram17_checked : box27033_0_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram17_run (by decide +kernel)

def box27033_0_gram15 : Tree 12 := .split 26 0x93419031914393419143934191439341914393419143934191439341914393419143934191439341914393417194736491439341 0 7 (156520458802562) box27033_0_gram16 box27033_0_gram17
private theorem box27033_0_gram15_checked : box27033_0_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27033_0_gram15_run box27033_0_gram15_left_eq box27033_0_gram15_right_eq box27033_0_gram16_checked box27033_0_gram17_checked

private def box27033_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_0_gram14_right.bind (run row27033Orientation.signs 13 0x76424231426021602130321021b7b194607271627640b1407140))).map Grid.toRows)
private def box27033_0_gram18_run0 : Option (Grid 12) := box27033_0_gram18_run0Rows.map Grid.ofRows
private theorem box27033_0_gram18_run0_eq : (box27033_0_gram14_right.bind (run row27033Orientation.signs 13 0x76424231426021602130321021b7b194607271627640b1407140)) = box27033_0_gram18_run0 := by decide +kernel

private theorem box27033_0_gram18_run : box27033_0_gram14_right.bind (run row27033Orientation.signs 13 0x76424231426021602130321021b7b194607271627640b1407140) = box27033_0_gram18_run0 :=
  box27033_0_gram18_run0_eq

def box27033_0_gram18 : Tree 12 := .close 13 0x76424231426021602130321021b7b194607271627640b1407140
private theorem box27033_0_gram18_checked : box27033_0_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_0_gram18_run (by decide +kernel)

def box27033_0_gram14 : Tree 12 := .split 13 0x914393419041914393419143936463406310b072b06261406072 4 7 (-111320701832466) box27033_0_gram15 box27033_0_gram18
private theorem box27033_0_gram14_checked : box27033_0_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_0_gram14_run box27033_0_gram14_left_eq box27033_0_gram14_right_eq box27033_0_gram15_checked box27033_0_gram18_checked

def box27033_0_gram0 : Tree 12 := .split 12 0x213032105491934150412130321092b7915476b254912130 0 7 (108883598559678) box27033_0_gram1 box27033_0_gram14
private theorem box27033_0_gram0_checked : box27033_0_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_0_start = true :=
  Tree.checkToFrom_split_eq box27033_0_gram0_run box27033_0_gram0_left_eq box27033_0_gram0_right_eq box27033_0_gram1_checked box27033_0_gram14_checked

def box27033_0 : CoherenceTree 12 := .box box27033_0_gram0

theorem box27033_0_checked : box27033_0.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27033_0_gram0)
    box27033_0_start_eq box27033_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
