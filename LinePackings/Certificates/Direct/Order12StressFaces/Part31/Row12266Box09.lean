module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12266_9_start : Option (Grid 12) := box12266_9_startRows.map Grid.ofRows
private theorem box12266_9_start_eq : (some (angleStart row12266Pattern row12266Cuts (207112806300908, 207482242207841))) = box12266_9_start := by decide +kernel

private def box12266_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_start.bind (run row12266Orientation.signs 9 0x32102130321021303210213032102130a7b2))).map Grid.toRows)
private def box12266_9_gram0_run0 : Option (Grid 12) := box12266_9_gram0_run0Rows.map Grid.ofRows
private theorem box12266_9_gram0_run0_eq : (box12266_9_start.bind (run row12266Orientation.signs 9 0x32102130321021303210213032102130a7b2)) = box12266_9_gram0_run0 := by decide +kernel

private theorem box12266_9_gram0_run : box12266_9_start.bind (run row12266Orientation.signs 9 0x32102130321021303210213032102130a7b2) = box12266_9_gram0_run0 :=
  box12266_9_gram0_run0_eq

private def box12266_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram0_run0 0 0 3 4 (115399824534877) false).map Grid.toRows)
private def box12266_9_gram0_left : Option (Grid 12) := box12266_9_gram0_leftRows.map Grid.ofRows
private theorem box12266_9_gram0_left_eq : splitChild? row12266Orientation.signs box12266_9_gram0_run0 0 0 3 4 (115399824534877) false = box12266_9_gram0_left := by decide +kernel

private def box12266_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram0_run0 0 0 3 4 (115399824534877) true).map Grid.toRows)
private def box12266_9_gram0_right : Option (Grid 12) := box12266_9_gram0_rightRows.map Grid.ofRows
private theorem box12266_9_gram0_right_eq : splitChild? row12266Orientation.signs box12266_9_gram0_run0 0 0 3 4 (115399824534877) true = box12266_9_gram0_right := by decide +kernel

private def box12266_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram0_left.bind (run row12266Orientation.signs 1 0x7431))).map Grid.toRows)
private def box12266_9_gram1_run0 : Option (Grid 12) := box12266_9_gram1_run0Rows.map Grid.ofRows
private theorem box12266_9_gram1_run0_eq : (box12266_9_gram0_left.bind (run row12266Orientation.signs 1 0x7431)) = box12266_9_gram1_run0 := by decide +kernel

private theorem box12266_9_gram1_run : box12266_9_gram0_left.bind (run row12266Orientation.signs 1 0x7431) = box12266_9_gram1_run0 :=
  box12266_9_gram1_run0_eq

private def box12266_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram1_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box12266_9_gram1_left : Option (Grid 12) := box12266_9_gram1_leftRows.map Grid.ofRows
private theorem box12266_9_gram1_left_eq : splitChild? row12266Orientation.signs box12266_9_gram1_run0 0 0 4 6 (-115399824534878) false = box12266_9_gram1_left := by decide +kernel

private def box12266_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram1_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box12266_9_gram1_right : Option (Grid 12) := box12266_9_gram1_rightRows.map Grid.ofRows
private theorem box12266_9_gram1_right_eq : splitChild? row12266Orientation.signs box12266_9_gram1_run0 0 0 4 6 (-115399824534878) true = box12266_9_gram1_right := by decide +kernel

private theorem box12266_9_gram2_run : box12266_9_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_9_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_9_gram1_left

private def box12266_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram1_left 0 0 3 6 (114872357371953) false).map Grid.toRows)
private def box12266_9_gram2_left : Option (Grid 12) := box12266_9_gram2_leftRows.map Grid.ofRows
private theorem box12266_9_gram2_left_eq : splitChild? row12266Orientation.signs box12266_9_gram1_left 0 0 3 6 (114872357371953) false = box12266_9_gram2_left := by decide +kernel

private def box12266_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram1_left 0 0 3 6 (114872357371953) true).map Grid.toRows)
private def box12266_9_gram2_right : Option (Grid 12) := box12266_9_gram2_rightRows.map Grid.ofRows
private theorem box12266_9_gram2_right_eq : splitChild? row12266Orientation.signs box12266_9_gram1_left 0 0 3 6 (114872357371953) true = box12266_9_gram2_right := by decide +kernel

private theorem box12266_9_gram3_run : box12266_9_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_9_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_9_gram2_left

private def box12266_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram2_left 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12266_9_gram3_left : Option (Grid 12) := box12266_9_gram3_leftRows.map Grid.ofRows
private theorem box12266_9_gram3_left_eq : splitChild? row12266Orientation.signs box12266_9_gram2_left 0 0 3 4 (69358615698395) false = box12266_9_gram3_left := by decide +kernel

private def box12266_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram2_left 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12266_9_gram3_right : Option (Grid 12) := box12266_9_gram3_rightRows.map Grid.ofRows
private theorem box12266_9_gram3_right_eq : splitChild? row12266Orientation.signs box12266_9_gram2_left 0 0 3 4 (69358615698395) true = box12266_9_gram3_right := by decide +kernel

private def box12266_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_9_gram4_run0 : Option (Grid 12) := box12266_9_gram4_run0Rows.map Grid.ofRows
private theorem box12266_9_gram4_run0_eq : (box12266_9_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_9_gram4_run0 := by decide +kernel

private theorem box12266_9_gram4_run : box12266_9_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_9_gram4_run0 :=
  box12266_9_gram4_run0_eq

private def box12266_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram4_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box12266_9_gram4_left : Option (Grid 12) := box12266_9_gram4_leftRows.map Grid.ofRows
private theorem box12266_9_gram4_left_eq : splitChild? row12266Orientation.signs box12266_9_gram4_run0 0 0 4 6 (-161441033371360) false = box12266_9_gram4_left := by decide +kernel

private def box12266_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram4_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box12266_9_gram4_right : Option (Grid 12) := box12266_9_gram4_rightRows.map Grid.ofRows
private theorem box12266_9_gram4_right_eq : splitChild? row12266Orientation.signs box12266_9_gram4_run0 0 0 4 6 (-161441033371360) true = box12266_9_gram4_right := by decide +kernel

private def box12266_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram4_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964))).map Grid.toRows)
private def box12266_9_gram5_run0 : Option (Grid 12) := box12266_9_gram5_run0Rows.map Grid.ofRows
private theorem box12266_9_gram5_run0_eq : (box12266_9_gram4_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964)) = box12266_9_gram5_run0 := by decide +kernel

private theorem box12266_9_gram5_run : box12266_9_gram4_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964) = box12266_9_gram5_run0 :=
  box12266_9_gram5_run0_eq

private def box12266_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram5_run0 0 0 3 6 (69094882116933) false).map Grid.toRows)
private def box12266_9_gram5_left : Option (Grid 12) := box12266_9_gram5_leftRows.map Grid.ofRows
private theorem box12266_9_gram5_left_eq : splitChild? row12266Orientation.signs box12266_9_gram5_run0 0 0 3 6 (69094882116933) false = box12266_9_gram5_left := by decide +kernel

private def box12266_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram5_run0 0 0 3 6 (69094882116933) true).map Grid.toRows)
private def box12266_9_gram5_right : Option (Grid 12) := box12266_9_gram5_rightRows.map Grid.ofRows
private theorem box12266_9_gram5_right_eq : splitChild? row12266Orientation.signs box12266_9_gram5_run0 0 0 3 6 (69094882116933) true = box12266_9_gram5_right := by decide +kernel

private def box12266_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_9_gram6_run0 : Option (Grid 12) := box12266_9_gram6_run0Rows.map Grid.ofRows
private theorem box12266_9_gram6_run0_eq : (box12266_9_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_9_gram6_run0 := by decide +kernel

private theorem box12266_9_gram6_run : box12266_9_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_9_gram6_run0 :=
  box12266_9_gram6_run0_eq

private def box12266_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram6_run0 0 0 3 4 (46338011280154) false).map Grid.toRows)
private def box12266_9_gram6_left : Option (Grid 12) := box12266_9_gram6_leftRows.map Grid.ofRows
private theorem box12266_9_gram6_left_eq : splitChild? row12266Orientation.signs box12266_9_gram6_run0 0 0 3 4 (46338011280154) false = box12266_9_gram6_left := by decide +kernel

private def box12266_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram6_run0 0 0 3 4 (46338011280154) true).map Grid.toRows)
private def box12266_9_gram6_right : Option (Grid 12) := box12266_9_gram6_rightRows.map Grid.ofRows
private theorem box12266_9_gram6_right_eq : splitChild? row12266Orientation.signs box12266_9_gram6_run0 0 0 3 4 (46338011280154) true = box12266_9_gram6_right := by decide +kernel

private def box12266_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram6_left.bind (run row12266Orientation.signs 7 0x63a4a36464a3a342a39493644263))).map Grid.toRows)
private def box12266_9_gram7_run0 : Option (Grid 12) := box12266_9_gram7_run0Rows.map Grid.ofRows
private theorem box12266_9_gram7_run0_eq : (box12266_9_gram6_left.bind (run row12266Orientation.signs 7 0x63a4a36464a3a342a39493644263)) = box12266_9_gram7_run0 := by decide +kernel

private theorem box12266_9_gram7_run : box12266_9_gram6_left.bind (run row12266Orientation.signs 7 0x63a4a36464a3a342a39493644263) = box12266_9_gram7_run0 :=
  box12266_9_gram7_run0_eq

def box12266_9_gram7 : Tree 12 := .close 7 0x63a4a36464a3a342a39493644263
private theorem box12266_9_gram7_checked : box12266_9_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram7_run (by decide +kernel)

private def box12266_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_9_gram8_run0 : Option (Grid 12) := box12266_9_gram8_run0Rows.map Grid.ofRows
private theorem box12266_9_gram8_run0_eq : (box12266_9_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031)) = box12266_9_gram8_run0 := by decide +kernel

private theorem box12266_9_gram8_run : box12266_9_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031) = box12266_9_gram8_run0 :=
  box12266_9_gram8_run0_eq

def box12266_9_gram8 : Tree 12 := .close 8 0x704374a6a796a9747430706360434031
private theorem box12266_9_gram8_checked : box12266_9_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram8_run (by decide +kernel)

def box12266_9_gram6 : Tree 12 := .split 1 0xa376 3 4 (46338011280154) box12266_9_gram7 box12266_9_gram8
private theorem box12266_9_gram6_checked : box12266_9_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram6_run box12266_9_gram6_left_eq box12266_9_gram6_right_eq box12266_9_gram7_checked box12266_9_gram8_checked

private def box12266_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_9_gram9_run0 : Option (Grid 12) := box12266_9_gram9_run0Rows.map Grid.ofRows
private theorem box12266_9_gram9_run0_eq : (box12266_9_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_9_gram9_run0 := by decide +kernel

private theorem box12266_9_gram9_run : box12266_9_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_9_gram9_run0 :=
  box12266_9_gram9_run0_eq

private def box12266_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram9_run0 0 0 3 4 (46338011280154) false).map Grid.toRows)
private def box12266_9_gram9_left : Option (Grid 12) := box12266_9_gram9_leftRows.map Grid.ofRows
private theorem box12266_9_gram9_left_eq : splitChild? row12266Orientation.signs box12266_9_gram9_run0 0 0 3 4 (46338011280154) false = box12266_9_gram9_left := by decide +kernel

private def box12266_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram9_run0 0 0 3 4 (46338011280154) true).map Grid.toRows)
private def box12266_9_gram9_right : Option (Grid 12) := box12266_9_gram9_rightRows.map Grid.ofRows
private theorem box12266_9_gram9_right_eq : splitChild? row12266Orientation.signs box12266_9_gram9_run0 0 0 3 4 (46338011280154) true = box12266_9_gram9_right := by decide +kernel

private def box12266_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram9_left.bind (run row12266Orientation.signs 6 0x43a6a37663a4a39493747431))).map Grid.toRows)
private def box12266_9_gram10_run0 : Option (Grid 12) := box12266_9_gram10_run0Rows.map Grid.ofRows
private theorem box12266_9_gram10_run0_eq : (box12266_9_gram9_left.bind (run row12266Orientation.signs 6 0x43a6a37663a4a39493747431)) = box12266_9_gram10_run0 := by decide +kernel

private theorem box12266_9_gram10_run : box12266_9_gram9_left.bind (run row12266Orientation.signs 6 0x43a6a37663a4a39493747431) = box12266_9_gram10_run0 :=
  box12266_9_gram10_run0_eq

def box12266_9_gram10 : Tree 12 := .close 6 0x43a6a37663a4a39493747431
private theorem box12266_9_gram10_checked : box12266_9_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram10_run (by decide +kernel)

private def box12266_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram9_right.bind (run row12266Orientation.signs 14 0x327663a472a3a243a34232404230427632a4726342633240a3944031))).map Grid.toRows)
private def box12266_9_gram11_run0 : Option (Grid 12) := box12266_9_gram11_run0Rows.map Grid.ofRows
private theorem box12266_9_gram11_run0_eq : (box12266_9_gram9_right.bind (run row12266Orientation.signs 14 0x327663a472a3a243a34232404230427632a4726342633240a3944031)) = box12266_9_gram11_run0 := by decide +kernel

private theorem box12266_9_gram11_run : box12266_9_gram9_right.bind (run row12266Orientation.signs 14 0x327663a472a3a243a34232404230427632a4726342633240a3944031) = box12266_9_gram11_run0 :=
  box12266_9_gram11_run0_eq

def box12266_9_gram11 : Tree 12 := .close 14 0x327663a472a3a243a34232404230427632a4726342633240a3944031
private theorem box12266_9_gram11_checked : box12266_9_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram11_run (by decide +kernel)

def box12266_9_gram9 : Tree 12 := .split 2 0x93a6a376 3 4 (46338011280154) box12266_9_gram10 box12266_9_gram11
private theorem box12266_9_gram9_checked : box12266_9_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram9_run box12266_9_gram9_left_eq box12266_9_gram9_right_eq box12266_9_gram10_checked box12266_9_gram11_checked

def box12266_9_gram5 : Tree 12 := .split 5 0x429674a692a6a796a964 3 6 (69094882116933) box12266_9_gram6 box12266_9_gram9
private theorem box12266_9_gram5_checked : box12266_9_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram5_run box12266_9_gram5_left_eq box12266_9_gram5_right_eq box12266_9_gram6_checked box12266_9_gram9_checked

private def box12266_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram4_right.bind (run row12266Orientation.signs 8 0xa79474a6a79474a6a79474a6a394a964))).map Grid.toRows)
private def box12266_9_gram12_run0 : Option (Grid 12) := box12266_9_gram12_run0Rows.map Grid.ofRows
private theorem box12266_9_gram12_run0_eq : (box12266_9_gram4_right.bind (run row12266Orientation.signs 8 0xa79474a6a79474a6a79474a6a394a964)) = box12266_9_gram12_run0 := by decide +kernel

private theorem box12266_9_gram12_run : box12266_9_gram4_right.bind (run row12266Orientation.signs 8 0xa79474a6a79474a6a79474a6a394a964) = box12266_9_gram12_run0 :=
  box12266_9_gram12_run0_eq

private def box12266_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram12_run0 0 0 3 6 (69094882116933) false).map Grid.toRows)
private def box12266_9_gram12_left : Option (Grid 12) := box12266_9_gram12_leftRows.map Grid.ofRows
private theorem box12266_9_gram12_left_eq : splitChild? row12266Orientation.signs box12266_9_gram12_run0 0 0 3 6 (69094882116933) false = box12266_9_gram12_left := by decide +kernel

private def box12266_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram12_run0 0 0 3 6 (69094882116933) true).map Grid.toRows)
private def box12266_9_gram12_right : Option (Grid 12) := box12266_9_gram12_rightRows.map Grid.ofRows
private theorem box12266_9_gram12_right_eq : splitChild? row12266Orientation.signs box12266_9_gram12_run0 0 0 3 6 (69094882116933) true = box12266_9_gram12_right := by decide +kernel

private def box12266_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram12_left.bind (run row12266Orientation.signs 11 0x31949374917474304310407374a6a794743070636043))).map Grid.toRows)
private def box12266_9_gram13_run0 : Option (Grid 12) := box12266_9_gram13_run0Rows.map Grid.ofRows
private theorem box12266_9_gram13_run0_eq : (box12266_9_gram12_left.bind (run row12266Orientation.signs 11 0x31949374917474304310407374a6a794743070636043)) = box12266_9_gram13_run0 := by decide +kernel

private theorem box12266_9_gram13_run : box12266_9_gram12_left.bind (run row12266Orientation.signs 11 0x31949374917474304310407374a6a794743070636043) = box12266_9_gram13_run0 :=
  box12266_9_gram13_run0_eq

def box12266_9_gram13 : Tree 12 := .close 11 0x31949374917474304310407374a6a794743070636043
private theorem box12266_9_gram13_checked : box12266_9_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram13_run (by decide +kernel)

private def box12266_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram12_right.bind (run row12266Orientation.signs 10 0x607370436043403143a6a37663a4a39493a6a376))).map Grid.toRows)
private def box12266_9_gram14_run0 : Option (Grid 12) := box12266_9_gram14_run0Rows.map Grid.ofRows
private theorem box12266_9_gram14_run0_eq : (box12266_9_gram12_right.bind (run row12266Orientation.signs 10 0x607370436043403143a6a37663a4a39493a6a376)) = box12266_9_gram14_run0 := by decide +kernel

private theorem box12266_9_gram14_run : box12266_9_gram12_right.bind (run row12266Orientation.signs 10 0x607370436043403143a6a37663a4a39493a6a376) = box12266_9_gram14_run0 :=
  box12266_9_gram14_run0_eq

def box12266_9_gram14 : Tree 12 := .close 10 0x607370436043403143a6a37663a4a39493a6a376
private theorem box12266_9_gram14_checked : box12266_9_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram14_run (by decide +kernel)

def box12266_9_gram12 : Tree 12 := .split 8 0xa79474a6a79474a6a79474a6a394a964 3 6 (69094882116933) box12266_9_gram13 box12266_9_gram14
private theorem box12266_9_gram12_checked : box12266_9_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram12_run box12266_9_gram12_left_eq box12266_9_gram12_right_eq box12266_9_gram13_checked box12266_9_gram14_checked

def box12266_9_gram4 : Tree 12 := .split 2 0x74314031 4 6 (-161441033371360) box12266_9_gram5 box12266_9_gram12
private theorem box12266_9_gram4_checked : box12266_9_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram4_run box12266_9_gram4_left_eq box12266_9_gram4_right_eq box12266_9_gram5_checked box12266_9_gram12_checked

private def box12266_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_9_gram15_run0 : Option (Grid 12) := box12266_9_gram15_run0Rows.map Grid.ofRows
private theorem box12266_9_gram15_run0_eq : (box12266_9_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_9_gram15_run0 := by decide +kernel

private theorem box12266_9_gram15_run : box12266_9_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_9_gram15_run0 :=
  box12266_9_gram15_run0_eq

private def box12266_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram15_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box12266_9_gram15_left : Option (Grid 12) := box12266_9_gram15_leftRows.map Grid.ofRows
private theorem box12266_9_gram15_left_eq : splitChild? row12266Orientation.signs box12266_9_gram15_run0 0 0 4 6 (-161441033371360) false = box12266_9_gram15_left := by decide +kernel

private def box12266_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram15_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box12266_9_gram15_right : Option (Grid 12) := box12266_9_gram15_rightRows.map Grid.ofRows
private theorem box12266_9_gram15_right_eq : splitChild? row12266Orientation.signs box12266_9_gram15_run0 0 0 4 6 (-161441033371360) true = box12266_9_gram15_right := by decide +kernel

private def box12266_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram15_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a6a796a964))).map Grid.toRows)
private def box12266_9_gram16_run0 : Option (Grid 12) := box12266_9_gram16_run0Rows.map Grid.ofRows
private theorem box12266_9_gram16_run0_eq : (box12266_9_gram15_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a6a796a964)) = box12266_9_gram16_run0 := by decide +kernel

private theorem box12266_9_gram16_run : box12266_9_gram15_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a6a796a964) = box12266_9_gram16_run0 :=
  box12266_9_gram16_run0_eq

private def box12266_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram16_run0 0 0 3 6 (69094882116933) false).map Grid.toRows)
private def box12266_9_gram16_left : Option (Grid 12) := box12266_9_gram16_leftRows.map Grid.ofRows
private theorem box12266_9_gram16_left_eq : splitChild? row12266Orientation.signs box12266_9_gram16_run0 0 0 3 6 (69094882116933) false = box12266_9_gram16_left := by decide +kernel

private def box12266_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram16_run0 0 0 3 6 (69094882116933) true).map Grid.toRows)
private def box12266_9_gram16_right : Option (Grid 12) := box12266_9_gram16_rightRows.map Grid.ofRows
private theorem box12266_9_gram16_right_eq : splitChild? row12266Orientation.signs box12266_9_gram16_run0 0 0 3 6 (69094882116933) true = box12266_9_gram16_right := by decide +kernel

private theorem box12266_9_gram17_run : box12266_9_gram16_left.bind (run row12266Orientation.signs 0 0x0) = box12266_9_gram16_left :=
  run_from_zero row12266Orientation.signs 0 box12266_9_gram16_left

private def box12266_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram16_left 0 0 3 4 (92379220116636) false).map Grid.toRows)
private def box12266_9_gram17_left : Option (Grid 12) := box12266_9_gram17_leftRows.map Grid.ofRows
private theorem box12266_9_gram17_left_eq : splitChild? row12266Orientation.signs box12266_9_gram16_left 0 0 3 4 (92379220116636) false = box12266_9_gram17_left := by decide +kernel

private def box12266_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram16_left 0 0 3 4 (92379220116636) true).map Grid.toRows)
private def box12266_9_gram17_right : Option (Grid 12) := box12266_9_gram17_rightRows.map Grid.ofRows
private theorem box12266_9_gram17_right_eq : splitChild? row12266Orientation.signs box12266_9_gram16_left 0 0 3 4 (92379220116636) true = box12266_9_gram17_right := by decide +kernel

private def box12266_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram17_left.bind (run row12266Orientation.signs 32 0x6094907460737043906274a69274a74274a672634263a74260324231a7213240a140213072634263a042423132402130a076426342313240743021304263706360436032904140313240))).map Grid.toRows)
private def box12266_9_gram18_run0 : Option (Grid 12) := box12266_9_gram18_run0Rows.map Grid.ofRows
private theorem box12266_9_gram18_run0_eq : (box12266_9_gram17_left.bind (run row12266Orientation.signs 32 0x6094907460737043906274a69274a74274a672634263a74260324231a7213240a140213072634263a042423132402130a076426342313240743021304263706360436032904140313240)) = box12266_9_gram18_run0 := by decide +kernel

private def box12266_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram18_run0.bind (run row12266Orientation.signs 5 0x60949074607370439062))).map Grid.toRows)
private def box12266_9_gram18_run32 : Option (Grid 12) := box12266_9_gram18_run32Rows.map Grid.ofRows
private theorem box12266_9_gram18_run32_eq : (box12266_9_gram18_run0.bind (run row12266Orientation.signs 5 0x60949074607370439062)) = box12266_9_gram18_run32 := by decide +kernel

private theorem box12266_9_gram18_run : box12266_9_gram17_left.bind (run row12266Orientation.signs 37 0x6094907460737043906274a69274a74274a672634263a74260324231a7213240a140213072634263a042423132402130a076426342313240743021304263706360436032904140313240) = box12266_9_gram18_run32 :=
  run_from_eq row12266Orientation.signs 32 5 0x6094907460737043906274a69274a74274a672634263a74260324231a7213240a140213072634263a042423132402130a076426342313240743021304263706360436032904140313240 box12266_9_gram18_run0_eq (box12266_9_gram18_run32_eq)

def box12266_9_gram18 : Tree 12 := .close 37 0x6094907460737043906274a69274a74274a672634263a74260324231a7213240a140213072634263a042423132402130a076426342313240743021304263706360436032904140313240
private theorem box12266_9_gram18_checked : box12266_9_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram18_run (by decide +kernel)

private def box12266_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram17_right.bind (run row12266Orientation.signs 32 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130431074a6a0767263426342314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240431042314031))).map Grid.toRows)
private def box12266_9_gram19_run0 : Option (Grid 12) := box12266_9_gram19_run0Rows.map Grid.ofRows
private theorem box12266_9_gram19_run0_eq : (box12266_9_gram17_right.bind (run row12266Orientation.signs 32 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130431074a6a0767263426342314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240431042314031)) = box12266_9_gram19_run0 := by decide +kernel

private def box12266_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram19_run0.bind (run row12266Orientation.signs 25 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130))).map Grid.toRows)
private def box12266_9_gram19_run32 : Option (Grid 12) := box12266_9_gram19_run32Rows.map Grid.ofRows
private theorem box12266_9_gram19_run32_eq : (box12266_9_gram19_run0.bind (run row12266Orientation.signs 25 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130)) = box12266_9_gram19_run32 := by decide +kernel

private theorem box12266_9_gram19_run : box12266_9_gram17_right.bind (run row12266Orientation.signs 57 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130431074a6a0767263426342314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240431042314031) = box12266_9_gram19_run32 :=
  run_from_eq row12266Orientation.signs 32 25 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130431074a6a0767263426342314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240431042314031 box12266_9_gram19_run0_eq (box12266_9_gram19_run32_eq)

def box12266_9_gram19 : Tree 12 := .close 57 0x704374a670949062a742603242314031324074302130431074a64296927472634263604342314031a7213240a14074302130431074a6a0767263426342314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240431042314031
private theorem box12266_9_gram19_checked : box12266_9_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram19_run (by decide +kernel)

def box12266_9_gram17 : Tree 12 := .split 0 0x0 3 4 (92379220116636) box12266_9_gram18 box12266_9_gram19
private theorem box12266_9_gram17_checked : box12266_9_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram17_run box12266_9_gram17_left_eq box12266_9_gram17_right_eq box12266_9_gram18_checked box12266_9_gram19_checked

private def box12266_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram16_right.bind (run row12266Orientation.signs 13 0x4231213032404231213032404231324093a6a396a37642767263))).map Grid.toRows)
private def box12266_9_gram20_run0 : Option (Grid 12) := box12266_9_gram20_run0Rows.map Grid.ofRows
private theorem box12266_9_gram20_run0_eq : (box12266_9_gram16_right.bind (run row12266Orientation.signs 13 0x4231213032404231213032404231324093a6a396a37642767263)) = box12266_9_gram20_run0 := by decide +kernel

private theorem box12266_9_gram20_run : box12266_9_gram16_right.bind (run row12266Orientation.signs 13 0x4231213032404231213032404231324093a6a396a37642767263) = box12266_9_gram20_run0 :=
  box12266_9_gram20_run0_eq

private def box12266_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram20_run0 0 0 3 4 (92379220116636) false).map Grid.toRows)
private def box12266_9_gram20_left : Option (Grid 12) := box12266_9_gram20_leftRows.map Grid.ofRows
private theorem box12266_9_gram20_left_eq : splitChild? row12266Orientation.signs box12266_9_gram20_run0 0 0 3 4 (92379220116636) false = box12266_9_gram20_left := by decide +kernel

private def box12266_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram20_run0 0 0 3 4 (92379220116636) true).map Grid.toRows)
private def box12266_9_gram20_right : Option (Grid 12) := box12266_9_gram20_rightRows.map Grid.ofRows
private theorem box12266_9_gram20_right_eq : splitChild? row12266Orientation.signs box12266_9_gram20_run0 0 0 3 4 (92379220116636) true = box12266_9_gram20_right := by decide +kernel

private def box12266_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram20_left.bind (run row12266Orientation.signs 17 0xa34232404296a376927442a3a73274324231324021307263a3427431423140313240))).map Grid.toRows)
private def box12266_9_gram21_run0 : Option (Grid 12) := box12266_9_gram21_run0Rows.map Grid.ofRows
private theorem box12266_9_gram21_run0_eq : (box12266_9_gram20_left.bind (run row12266Orientation.signs 17 0xa34232404296a376927442a3a73274324231324021307263a3427431423140313240)) = box12266_9_gram21_run0 := by decide +kernel

private theorem box12266_9_gram21_run : box12266_9_gram20_left.bind (run row12266Orientation.signs 17 0xa34232404296a376927442a3a73274324231324021307263a3427431423140313240) = box12266_9_gram21_run0 :=
  box12266_9_gram21_run0_eq

def box12266_9_gram21 : Tree 12 := .close 17 0xa34232404296a376927442a3a73274324231324021307263a3427431423140313240
private theorem box12266_9_gram21_checked : box12266_9_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram21_run (by decide +kernel)

private def box12266_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram20_right.bind (run row12266Orientation.signs 22 0x3276729442a3a243a34274323240431074a64296a37672639243a73242314031324043107263a34242314031))).map Grid.toRows)
private def box12266_9_gram22_run0 : Option (Grid 12) := box12266_9_gram22_run0Rows.map Grid.ofRows
private theorem box12266_9_gram22_run0_eq : (box12266_9_gram20_right.bind (run row12266Orientation.signs 22 0x3276729442a3a243a34274323240431074a64296a37672639243a73242314031324043107263a34242314031)) = box12266_9_gram22_run0 := by decide +kernel

private theorem box12266_9_gram22_run : box12266_9_gram20_right.bind (run row12266Orientation.signs 22 0x3276729442a3a243a34274323240431074a64296a37672639243a73242314031324043107263a34242314031) = box12266_9_gram22_run0 :=
  box12266_9_gram22_run0_eq

def box12266_9_gram22 : Tree 12 := .close 22 0x3276729442a3a243a34274323240431074a64296a37672639243a73242314031324043107263a34242314031
private theorem box12266_9_gram22_checked : box12266_9_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram22_run (by decide +kernel)

def box12266_9_gram20 : Tree 12 := .split 13 0x4231213032404231213032404231324093a6a396a37642767263 3 4 (92379220116636) box12266_9_gram21 box12266_9_gram22
private theorem box12266_9_gram20_checked : box12266_9_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram20_run box12266_9_gram20_left_eq box12266_9_gram20_right_eq box12266_9_gram21_checked box12266_9_gram22_checked

def box12266_9_gram16 : Tree 12 := .split 7 0x21303240429674a692a6a796a964 3 6 (69094882116933) box12266_9_gram17 box12266_9_gram20
private theorem box12266_9_gram16_checked : box12266_9_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram16_run box12266_9_gram16_left_eq box12266_9_gram16_right_eq box12266_9_gram17_checked box12266_9_gram20_checked

private def box12266_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram15_right.bind (run row12266Orientation.signs 3 0x74a64296a964))).map Grid.toRows)
private def box12266_9_gram23_run0 : Option (Grid 12) := box12266_9_gram23_run0Rows.map Grid.ofRows
private theorem box12266_9_gram23_run0_eq : (box12266_9_gram15_right.bind (run row12266Orientation.signs 3 0x74a64296a964)) = box12266_9_gram23_run0 := by decide +kernel

private theorem box12266_9_gram23_run : box12266_9_gram15_right.bind (run row12266Orientation.signs 3 0x74a64296a964) = box12266_9_gram23_run0 :=
  box12266_9_gram23_run0_eq

private def box12266_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram23_run0 0 0 3 6 (69094882116933) false).map Grid.toRows)
private def box12266_9_gram23_left : Option (Grid 12) := box12266_9_gram23_leftRows.map Grid.ofRows
private theorem box12266_9_gram23_left_eq : splitChild? row12266Orientation.signs box12266_9_gram23_run0 0 0 3 6 (69094882116933) false = box12266_9_gram23_left := by decide +kernel

private def box12266_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram23_run0 0 0 3 6 (69094882116933) true).map Grid.toRows)
private def box12266_9_gram23_right : Option (Grid 12) := box12266_9_gram23_rightRows.map Grid.ofRows
private theorem box12266_9_gram23_right_eq : splitChild? row12266Orientation.signs box12266_9_gram23_run0 0 0 3 6 (69094882116933) true = box12266_9_gram23_right := by decide +kernel

private def box12266_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram23_left.bind (run row12266Orientation.signs 8 0x70646073704374a6a794743070636043))).map Grid.toRows)
private def box12266_9_gram24_run0 : Option (Grid 12) := box12266_9_gram24_run0Rows.map Grid.ofRows
private theorem box12266_9_gram24_run0_eq : (box12266_9_gram23_left.bind (run row12266Orientation.signs 8 0x70646073704374a6a794743070636043)) = box12266_9_gram24_run0 := by decide +kernel

private theorem box12266_9_gram24_run : box12266_9_gram23_left.bind (run row12266Orientation.signs 8 0x70646073704374a6a794743070636043) = box12266_9_gram24_run0 :=
  box12266_9_gram24_run0_eq

def box12266_9_gram24 : Tree 12 := .close 8 0x70646073704374a6a794743070636043
private theorem box12266_9_gram24_checked : box12266_9_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram24_run (by decide +kernel)

private theorem box12266_9_gram25_run : box12266_9_gram23_right.bind (run row12266Orientation.signs 0 0x0) = box12266_9_gram23_right :=
  run_from_zero row12266Orientation.signs 0 box12266_9_gram23_right

private def box12266_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram23_right 0 0 3 4 (92379220116636) false).map Grid.toRows)
private def box12266_9_gram25_left : Option (Grid 12) := box12266_9_gram25_leftRows.map Grid.ofRows
private theorem box12266_9_gram25_left_eq : splitChild? row12266Orientation.signs box12266_9_gram23_right 0 0 3 4 (92379220116636) false = box12266_9_gram25_left := by decide +kernel

private def box12266_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram23_right 0 0 3 4 (92379220116636) true).map Grid.toRows)
private def box12266_9_gram25_right : Option (Grid 12) := box12266_9_gram25_rightRows.map Grid.ofRows
private theorem box12266_9_gram25_right_eq : splitChild? row12266Orientation.signs box12266_9_gram23_right 0 0 3 4 (92379220116636) true = box12266_9_gram25_right := by decide +kernel

private def box12266_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram25_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_9_gram26_run0 : Option (Grid 12) := box12266_9_gram26_run0Rows.map Grid.ofRows
private theorem box12266_9_gram26_run0_eq : (box12266_9_gram25_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_9_gram26_run0 := by decide +kernel

private theorem box12266_9_gram26_run : box12266_9_gram25_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_9_gram26_run0 :=
  box12266_9_gram26_run0_eq

private def box12266_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram26_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box12266_9_gram26_left : Option (Grid 12) := box12266_9_gram26_leftRows.map Grid.ofRows
private theorem box12266_9_gram26_left_eq : splitChild? row12266Orientation.signs box12266_9_gram26_run0 0 0 4 6 (-138420428953119) false = box12266_9_gram26_left := by decide +kernel

private def box12266_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram26_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box12266_9_gram26_right : Option (Grid 12) := box12266_9_gram26_rightRows.map Grid.ofRows
private theorem box12266_9_gram26_right_eq : splitChild? row12266Orientation.signs box12266_9_gram26_run0 0 0 4 6 (-138420428953119) true = box12266_9_gram26_right := by decide +kernel

private def box12266_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram26_left.bind (run row12266Orientation.signs 12 0x4032423132707240324042637043324074a6a7964296a964))).map Grid.toRows)
private def box12266_9_gram27_run0 : Option (Grid 12) := box12266_9_gram27_run0Rows.map Grid.ofRows
private theorem box12266_9_gram27_run0_eq : (box12266_9_gram26_left.bind (run row12266Orientation.signs 12 0x4032423132707240324042637043324074a6a7964296a964)) = box12266_9_gram27_run0 := by decide +kernel

private theorem box12266_9_gram27_run : box12266_9_gram26_left.bind (run row12266Orientation.signs 12 0x4032423132707240324042637043324074a6a7964296a964) = box12266_9_gram27_run0 :=
  box12266_9_gram27_run0_eq

def box12266_9_gram27 : Tree 12 := .close 12 0x4032423132707240324042637043324074a6a7964296a964
private theorem box12266_9_gram27_checked : box12266_9_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram27_run (by decide +kernel)

private def box12266_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram26_right.bind (run row12266Orientation.signs 7 0x70637043634074a6a794a9646043))).map Grid.toRows)
private def box12266_9_gram28_run0 : Option (Grid 12) := box12266_9_gram28_run0Rows.map Grid.ofRows
private theorem box12266_9_gram28_run0_eq : (box12266_9_gram26_right.bind (run row12266Orientation.signs 7 0x70637043634074a6a794a9646043)) = box12266_9_gram28_run0 := by decide +kernel

private theorem box12266_9_gram28_run : box12266_9_gram26_right.bind (run row12266Orientation.signs 7 0x70637043634074a6a794a9646043) = box12266_9_gram28_run0 :=
  box12266_9_gram28_run0_eq

def box12266_9_gram28 : Tree 12 := .close 7 0x70637043634074a6a794a9646043
private theorem box12266_9_gram28_checked : box12266_9_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram28_run (by decide +kernel)

def box12266_9_gram26 : Tree 12 := .split 3 0x421074314031 4 6 (-138420428953119) box12266_9_gram27 box12266_9_gram28
private theorem box12266_9_gram26_checked : box12266_9_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram26_run box12266_9_gram26_left_eq box12266_9_gram26_right_eq box12266_9_gram27_checked box12266_9_gram28_checked

private def box12266_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram25_right.bind (run row12266Orientation.signs 30 0xa376a794a3427432423132402130429692a47263426342313240213042969276726342313240421040314310403143104031431040314310a3944031))).map Grid.toRows)
private def box12266_9_gram29_run0 : Option (Grid 12) := box12266_9_gram29_run0Rows.map Grid.ofRows
private theorem box12266_9_gram29_run0_eq : (box12266_9_gram25_right.bind (run row12266Orientation.signs 30 0xa376a794a3427432423132402130429692a47263426342313240213042969276726342313240421040314310403143104031431040314310a3944031)) = box12266_9_gram29_run0 := by decide +kernel

private theorem box12266_9_gram29_run : box12266_9_gram25_right.bind (run row12266Orientation.signs 30 0xa376a794a3427432423132402130429692a47263426342313240213042969276726342313240421040314310403143104031431040314310a3944031) = box12266_9_gram29_run0 :=
  box12266_9_gram29_run0_eq

def box12266_9_gram29 : Tree 12 := .close 30 0xa376a794a3427432423132402130429692a47263426342313240213042969276726342313240421040314310403143104031431040314310a3944031
private theorem box12266_9_gram29_checked : box12266_9_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram29_run (by decide +kernel)

def box12266_9_gram25 : Tree 12 := .split 0 0x0 3 4 (92379220116636) box12266_9_gram26 box12266_9_gram29
private theorem box12266_9_gram25_checked : box12266_9_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram25_run box12266_9_gram25_left_eq box12266_9_gram25_right_eq box12266_9_gram26_checked box12266_9_gram29_checked

def box12266_9_gram23 : Tree 12 := .split 3 0x74a64296a964 3 6 (69094882116933) box12266_9_gram24 box12266_9_gram25
private theorem box12266_9_gram23_checked : box12266_9_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram23_run box12266_9_gram23_left_eq box12266_9_gram23_right_eq box12266_9_gram24_checked box12266_9_gram25_checked

def box12266_9_gram15 : Tree 12 := .split 1 0x4031 4 6 (-161441033371360) box12266_9_gram16 box12266_9_gram23
private theorem box12266_9_gram15_checked : box12266_9_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram15_run box12266_9_gram15_left_eq box12266_9_gram15_right_eq box12266_9_gram16_checked box12266_9_gram23_checked

def box12266_9_gram3 : Tree 12 := .split 0 0x0 3 4 (69358615698395) box12266_9_gram4 box12266_9_gram15
private theorem box12266_9_gram3_checked : box12266_9_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram3_run box12266_9_gram3_left_eq box12266_9_gram3_right_eq box12266_9_gram4_checked box12266_9_gram15_checked

private def box12266_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram2_right.bind (run row12266Orientation.signs 2 0x93766083))).map Grid.toRows)
private def box12266_9_gram30_run0 : Option (Grid 12) := box12266_9_gram30_run0Rows.map Grid.ofRows
private theorem box12266_9_gram30_run0_eq : (box12266_9_gram2_right.bind (run row12266Orientation.signs 2 0x93766083)) = box12266_9_gram30_run0 := by decide +kernel

private theorem box12266_9_gram30_run : box12266_9_gram2_right.bind (run row12266Orientation.signs 2 0x93766083) = box12266_9_gram30_run0 :=
  box12266_9_gram30_run0_eq

private def box12266_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram30_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12266_9_gram30_left : Option (Grid 12) := box12266_9_gram30_leftRows.map Grid.ofRows
private theorem box12266_9_gram30_left_eq : splitChild? row12266Orientation.signs box12266_9_gram30_run0 0 0 3 4 (69358615698395) false = box12266_9_gram30_left := by decide +kernel

private def box12266_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram30_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12266_9_gram30_right : Option (Grid 12) := box12266_9_gram30_rightRows.map Grid.ofRows
private theorem box12266_9_gram30_right_eq : splitChild? row12266Orientation.signs box12266_9_gram30_run0 0 0 3 4 (69358615698395) true = box12266_9_gram30_right := by decide +kernel

private def box12266_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram30_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_9_gram31_run0 : Option (Grid 12) := box12266_9_gram31_run0Rows.map Grid.ofRows
private theorem box12266_9_gram31_run0_eq : (box12266_9_gram30_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_9_gram31_run0 := by decide +kernel

private theorem box12266_9_gram31_run : box12266_9_gram30_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_9_gram31_run0 :=
  box12266_9_gram31_run0_eq

private def box12266_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram31_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box12266_9_gram31_left : Option (Grid 12) := box12266_9_gram31_leftRows.map Grid.ofRows
private theorem box12266_9_gram31_left_eq : splitChild? row12266Orientation.signs box12266_9_gram31_run0 0 0 4 6 (-161441033371360) false = box12266_9_gram31_left := by decide +kernel

private def box12266_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram31_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box12266_9_gram31_right : Option (Grid 12) := box12266_9_gram31_rightRows.map Grid.ofRows
private theorem box12266_9_gram31_right_eq : splitChild? row12266Orientation.signs box12266_9_gram31_run0 0 0 4 6 (-161441033371360) true = box12266_9_gram31_right := by decide +kernel

private def box12266_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram31_left.bind (run row12266Orientation.signs 6 0xa394429674a692a6a796a964))).map Grid.toRows)
private def box12266_9_gram32_run0 : Option (Grid 12) := box12266_9_gram32_run0Rows.map Grid.ofRows
private theorem box12266_9_gram32_run0_eq : (box12266_9_gram31_left.bind (run row12266Orientation.signs 6 0xa394429674a692a6a796a964)) = box12266_9_gram32_run0 := by decide +kernel

private theorem box12266_9_gram32_run : box12266_9_gram31_left.bind (run row12266Orientation.signs 6 0xa394429674a692a6a796a964) = box12266_9_gram32_run0 :=
  box12266_9_gram32_run0_eq

private def box12266_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram32_run0 0 0 3 6 (155516381147369) false).map Grid.toRows)
private def box12266_9_gram32_left : Option (Grid 12) := box12266_9_gram32_leftRows.map Grid.ofRows
private theorem box12266_9_gram32_left_eq : splitChild? row12266Orientation.signs box12266_9_gram32_run0 0 0 3 6 (155516381147369) false = box12266_9_gram32_left := by decide +kernel

private def box12266_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram32_run0 0 0 3 6 (155516381147369) true).map Grid.toRows)
private def box12266_9_gram32_right : Option (Grid 12) := box12266_9_gram32_rightRows.map Grid.ofRows
private theorem box12266_9_gram32_right_eq : splitChild? row12266Orientation.signs box12266_9_gram32_run0 0 0 3 6 (155516381147369) true = box12266_9_gram32_right := by decide +kernel

private def box12266_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram32_left.bind (run row12266Orientation.signs 26 0x42717241742142302130321032a974a693a64296a37692a3a7937263a943a3422130a396429632a492a3a94393a6a37642767263))).map Grid.toRows)
private def box12266_9_gram33_run0 : Option (Grid 12) := box12266_9_gram33_run0Rows.map Grid.ofRows
private theorem box12266_9_gram33_run0_eq : (box12266_9_gram32_left.bind (run row12266Orientation.signs 26 0x42717241742142302130321032a974a693a64296a37692a3a7937263a943a3422130a396429632a492a3a94393a6a37642767263)) = box12266_9_gram33_run0 := by decide +kernel

private theorem box12266_9_gram33_run : box12266_9_gram32_left.bind (run row12266Orientation.signs 26 0x42717241742142302130321032a974a693a64296a37692a3a7937263a943a3422130a396429632a492a3a94393a6a37642767263) = box12266_9_gram33_run0 :=
  box12266_9_gram33_run0_eq

def box12266_9_gram33 : Tree 12 := .close 26 0x42717241742142302130321032a974a693a64296a37692a3a7937263a943a3422130a396429632a492a3a94393a6a37642767263
private theorem box12266_9_gram33_checked : box12266_9_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram33_run (by decide +kernel)

private def box12266_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram32_right.bind (run row12266Orientation.signs 9 0xa396a3766394a974a793749393a6a396a376))).map Grid.toRows)
private def box12266_9_gram34_run0 : Option (Grid 12) := box12266_9_gram34_run0Rows.map Grid.ofRows
private theorem box12266_9_gram34_run0_eq : (box12266_9_gram32_right.bind (run row12266Orientation.signs 9 0xa396a3766394a974a793749393a6a396a376)) = box12266_9_gram34_run0 := by decide +kernel

private theorem box12266_9_gram34_run : box12266_9_gram32_right.bind (run row12266Orientation.signs 9 0xa396a3766394a974a793749393a6a396a376) = box12266_9_gram34_run0 :=
  box12266_9_gram34_run0_eq

def box12266_9_gram34 : Tree 12 := .close 9 0xa396a3766394a974a793749393a6a396a376
private theorem box12266_9_gram34_checked : box12266_9_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram34_run (by decide +kernel)

def box12266_9_gram32 : Tree 12 := .split 6 0xa394429674a692a6a796a964 3 6 (155516381147369) box12266_9_gram33 box12266_9_gram34
private theorem box12266_9_gram32_checked : box12266_9_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram32_run box12266_9_gram32_left_eq box12266_9_gram32_right_eq box12266_9_gram33_checked box12266_9_gram34_checked

private def box12266_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram31_right.bind (run row12266Orientation.signs 14 0xa394a194914374a693a6a376a794a39474a6a79474a6a79474a6a964))).map Grid.toRows)
private def box12266_9_gram35_run0 : Option (Grid 12) := box12266_9_gram35_run0Rows.map Grid.ofRows
private theorem box12266_9_gram35_run0_eq : (box12266_9_gram31_right.bind (run row12266Orientation.signs 14 0xa394a194914374a693a6a376a794a39474a6a79474a6a79474a6a964)) = box12266_9_gram35_run0 := by decide +kernel

private theorem box12266_9_gram35_run : box12266_9_gram31_right.bind (run row12266Orientation.signs 14 0xa394a194914374a693a6a376a794a39474a6a79474a6a79474a6a964) = box12266_9_gram35_run0 :=
  box12266_9_gram35_run0_eq

private def box12266_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram35_run0 0 0 3 6 (160649832626973) false).map Grid.toRows)
private def box12266_9_gram35_left : Option (Grid 12) := box12266_9_gram35_leftRows.map Grid.ofRows
private theorem box12266_9_gram35_left_eq : splitChild? row12266Orientation.signs box12266_9_gram35_run0 0 0 3 6 (160649832626973) false = box12266_9_gram35_left := by decide +kernel

private def box12266_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram35_run0 0 0 3 6 (160649832626973) true).map Grid.toRows)
private def box12266_9_gram35_right : Option (Grid 12) := box12266_9_gram35_rightRows.map Grid.ofRows
private theorem box12266_9_gram35_right_eq : splitChild? row12266Orientation.signs box12266_9_gram35_run0 0 0 3 6 (160649832626973) true = box12266_9_gram35_right := by decide +kernel

private def box12266_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram35_left.bind (run row12266Orientation.signs 7 0xa37663a4a794a394a96464a3a376))).map Grid.toRows)
private def box12266_9_gram36_run0 : Option (Grid 12) := box12266_9_gram36_run0Rows.map Grid.ofRows
private theorem box12266_9_gram36_run0_eq : (box12266_9_gram35_left.bind (run row12266Orientation.signs 7 0xa37663a4a794a394a96464a3a376)) = box12266_9_gram36_run0 := by decide +kernel

private theorem box12266_9_gram36_run : box12266_9_gram35_left.bind (run row12266Orientation.signs 7 0xa37663a4a794a394a96464a3a376) = box12266_9_gram36_run0 :=
  box12266_9_gram36_run0_eq

def box12266_9_gram36 : Tree 12 := .close 7 0xa37663a4a794a394a96464a3a376
private theorem box12266_9_gram36_checked : box12266_9_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram36_run (by decide +kernel)

private def box12266_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram35_right.bind (run row12266Orientation.signs 25 0x904390729062927172614031723021303210439774a693a6a394914370434071a7216130213093a632767083608387637063))).map Grid.toRows)
private def box12266_9_gram37_run0 : Option (Grid 12) := box12266_9_gram37_run0Rows.map Grid.ofRows
private theorem box12266_9_gram37_run0_eq : (box12266_9_gram35_right.bind (run row12266Orientation.signs 25 0x904390729062927172614031723021303210439774a693a6a394914370434071a7216130213093a632767083608387637063)) = box12266_9_gram37_run0 := by decide +kernel

private theorem box12266_9_gram37_run : box12266_9_gram35_right.bind (run row12266Orientation.signs 25 0x904390729062927172614031723021303210439774a693a6a394914370434071a7216130213093a632767083608387637063) = box12266_9_gram37_run0 :=
  box12266_9_gram37_run0_eq

def box12266_9_gram37 : Tree 12 := .close 25 0x904390729062927172614031723021303210439774a693a6a394914370434071a7216130213093a632767083608387637063
private theorem box12266_9_gram37_checked : box12266_9_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram37_run (by decide +kernel)

def box12266_9_gram35 : Tree 12 := .split 14 0xa394a194914374a693a6a376a794a39474a6a79474a6a79474a6a964 3 6 (160649832626973) box12266_9_gram36 box12266_9_gram37
private theorem box12266_9_gram35_checked : box12266_9_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram35_run box12266_9_gram35_left_eq box12266_9_gram35_right_eq box12266_9_gram36_checked box12266_9_gram37_checked

def box12266_9_gram31 : Tree 12 := .split 2 0x74314031 4 6 (-161441033371360) box12266_9_gram32 box12266_9_gram35
private theorem box12266_9_gram31_checked : box12266_9_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram31_run box12266_9_gram31_left_eq box12266_9_gram31_right_eq box12266_9_gram32_checked box12266_9_gram35_checked

private def box12266_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram30_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_9_gram38_run0 : Option (Grid 12) := box12266_9_gram38_run0Rows.map Grid.ofRows
private theorem box12266_9_gram38_run0_eq : (box12266_9_gram30_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_9_gram38_run0 := by decide +kernel

private theorem box12266_9_gram38_run : box12266_9_gram30_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_9_gram38_run0 :=
  box12266_9_gram38_run0_eq

private def box12266_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram38_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box12266_9_gram38_left : Option (Grid 12) := box12266_9_gram38_leftRows.map Grid.ofRows
private theorem box12266_9_gram38_left_eq : splitChild? row12266Orientation.signs box12266_9_gram38_run0 0 0 4 6 (-161441033371360) false = box12266_9_gram38_left := by decide +kernel

private def box12266_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram38_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box12266_9_gram38_right : Option (Grid 12) := box12266_9_gram38_rightRows.map Grid.ofRows
private theorem box12266_9_gram38_right_eq : splitChild? row12266Orientation.signs box12266_9_gram38_run0 0 0 4 6 (-161441033371360) true = box12266_9_gram38_right := by decide +kernel

private def box12266_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram38_left.bind (run row12266Orientation.signs 17 0x4231324042312130324042313240213042633240429692a642a6a796a3966394a964))).map Grid.toRows)
private def box12266_9_gram39_run0 : Option (Grid 12) := box12266_9_gram39_run0Rows.map Grid.ofRows
private theorem box12266_9_gram39_run0_eq : (box12266_9_gram38_left.bind (run row12266Orientation.signs 17 0x4231324042312130324042313240213042633240429692a642a6a796a3966394a964)) = box12266_9_gram39_run0 := by decide +kernel

private theorem box12266_9_gram39_run : box12266_9_gram38_left.bind (run row12266Orientation.signs 17 0x4231324042312130324042313240213042633240429692a642a6a796a3966394a964) = box12266_9_gram39_run0 :=
  box12266_9_gram39_run0_eq

private def box12266_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram39_run0 0 0 3 6 (151405387498163) false).map Grid.toRows)
private def box12266_9_gram39_left : Option (Grid 12) := box12266_9_gram39_leftRows.map Grid.ofRows
private theorem box12266_9_gram39_left_eq : splitChild? row12266Orientation.signs box12266_9_gram39_run0 0 0 3 6 (151405387498163) false = box12266_9_gram39_left := by decide +kernel

private def box12266_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram39_run0 0 0 3 6 (151405387498163) true).map Grid.toRows)
private def box12266_9_gram39_right : Option (Grid 12) := box12266_9_gram39_rightRows.map Grid.ofRows
private theorem box12266_9_gram39_right_eq : splitChild? row12266Orientation.signs box12266_9_gram39_run0 0 0 3 6 (151405387498163) true = box12266_9_gram39_right := by decide +kernel

private def box12266_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram39_left.bind (run row12266Orientation.signs 30 0x329442a3a293a94393a243a2a34242713240213074a693a64296a37692a34263a73274323240742093a64296a376927672637063a342423132402130))).map Grid.toRows)
private def box12266_9_gram40_run0 : Option (Grid 12) := box12266_9_gram40_run0Rows.map Grid.ofRows
private theorem box12266_9_gram40_run0_eq : (box12266_9_gram39_left.bind (run row12266Orientation.signs 30 0x329442a3a293a94393a243a2a34242713240213074a693a64296a37692a34263a73274323240742093a64296a376927672637063a342423132402130)) = box12266_9_gram40_run0 := by decide +kernel

private theorem box12266_9_gram40_run : box12266_9_gram39_left.bind (run row12266Orientation.signs 30 0x329442a3a293a94393a243a2a34242713240213074a693a64296a37692a34263a73274323240742093a64296a376927672637063a342423132402130) = box12266_9_gram40_run0 :=
  box12266_9_gram40_run0_eq

def box12266_9_gram40 : Tree 12 := .close 30 0x329442a3a293a94393a243a2a34242713240213074a693a64296a37692a34263a73274323240742093a64296a376927672637063a342423132402130
private theorem box12266_9_gram40_checked : box12266_9_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram40_run (by decide +kernel)

private def box12266_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram39_right.bind (run row12266Orientation.signs 11 0x934292714231324042302130432093a6a37632767263))).map Grid.toRows)
private def box12266_9_gram41_run0 : Option (Grid 12) := box12266_9_gram41_run0Rows.map Grid.ofRows
private theorem box12266_9_gram41_run0_eq : (box12266_9_gram39_right.bind (run row12266Orientation.signs 11 0x934292714231324042302130432093a6a37632767263)) = box12266_9_gram41_run0 := by decide +kernel

private theorem box12266_9_gram41_run : box12266_9_gram39_right.bind (run row12266Orientation.signs 11 0x934292714231324042302130432093a6a37632767263) = box12266_9_gram41_run0 :=
  box12266_9_gram41_run0_eq

def box12266_9_gram41 : Tree 12 := .close 11 0x934292714231324042302130432093a6a37632767263
private theorem box12266_9_gram41_checked : box12266_9_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram41_run (by decide +kernel)

def box12266_9_gram39 : Tree 12 := .split 17 0x4231324042312130324042313240213042633240429692a642a6a796a3966394a964 3 6 (151405387498163) box12266_9_gram40 box12266_9_gram41
private theorem box12266_9_gram39_checked : box12266_9_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram39_run box12266_9_gram39_left_eq box12266_9_gram39_right_eq box12266_9_gram40_checked box12266_9_gram41_checked

private def box12266_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram38_right.bind (run row12266Orientation.signs 3 0x914374a6a964))).map Grid.toRows)
private def box12266_9_gram42_run0 : Option (Grid 12) := box12266_9_gram42_run0Rows.map Grid.ofRows
private theorem box12266_9_gram42_run0_eq : (box12266_9_gram38_right.bind (run row12266Orientation.signs 3 0x914374a6a964)) = box12266_9_gram42_run0 := by decide +kernel

private theorem box12266_9_gram42_run : box12266_9_gram38_right.bind (run row12266Orientation.signs 3 0x914374a6a964) = box12266_9_gram42_run0 :=
  box12266_9_gram42_run0_eq

private def box12266_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram42_run0 0 0 3 6 (160649832626973) false).map Grid.toRows)
private def box12266_9_gram42_left : Option (Grid 12) := box12266_9_gram42_leftRows.map Grid.ofRows
private theorem box12266_9_gram42_left_eq : splitChild? row12266Orientation.signs box12266_9_gram42_run0 0 0 3 6 (160649832626973) false = box12266_9_gram42_left := by decide +kernel

private def box12266_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram42_run0 0 0 3 6 (160649832626973) true).map Grid.toRows)
private def box12266_9_gram42_right : Option (Grid 12) := box12266_9_gram42_rightRows.map Grid.ofRows
private theorem box12266_9_gram42_right_eq : splitChild? row12266Orientation.signs box12266_9_gram42_run0 0 0 3 6 (160649832626973) true = box12266_9_gram42_right := by decide +kernel

private def box12266_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram42_left.bind (run row12266Orientation.signs 5 0x904193a6a394a3767263))).map Grid.toRows)
private def box12266_9_gram43_run0 : Option (Grid 12) := box12266_9_gram43_run0Rows.map Grid.ofRows
private theorem box12266_9_gram43_run0_eq : (box12266_9_gram42_left.bind (run row12266Orientation.signs 5 0x904193a6a394a3767263)) = box12266_9_gram43_run0 := by decide +kernel

private theorem box12266_9_gram43_run : box12266_9_gram42_left.bind (run row12266Orientation.signs 5 0x904193a6a394a3767263) = box12266_9_gram43_run0 :=
  box12266_9_gram43_run0_eq

private def box12266_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram43_run0 0 0 3 4 (92379220116636) false).map Grid.toRows)
private def box12266_9_gram43_left : Option (Grid 12) := box12266_9_gram43_leftRows.map Grid.ofRows
private theorem box12266_9_gram43_left_eq : splitChild? row12266Orientation.signs box12266_9_gram43_run0 0 0 3 4 (92379220116636) false = box12266_9_gram43_left := by decide +kernel

private def box12266_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram43_run0 0 0 3 4 (92379220116636) true).map Grid.toRows)
private def box12266_9_gram43_right : Option (Grid 12) := box12266_9_gram43_rightRows.map Grid.ofRows
private theorem box12266_9_gram43_right_eq : splitChild? row12266Orientation.signs box12266_9_gram43_run0 0 0 3 4 (92379220116636) true = box12266_9_gram43_right := by decide +kernel

private def box12266_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram43_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_9_gram44_run0 : Option (Grid 12) := box12266_9_gram44_run0Rows.map Grid.ofRows
private theorem box12266_9_gram44_run0_eq : (box12266_9_gram43_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_9_gram44_run0 := by decide +kernel

private theorem box12266_9_gram44_run : box12266_9_gram43_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_9_gram44_run0 :=
  box12266_9_gram44_run0_eq

private def box12266_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram44_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box12266_9_gram44_left : Option (Grid 12) := box12266_9_gram44_leftRows.map Grid.ofRows
private theorem box12266_9_gram44_left_eq : splitChild? row12266Orientation.signs box12266_9_gram44_run0 0 0 4 6 (-138420428953119) false = box12266_9_gram44_left := by decide +kernel

private def box12266_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram44_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box12266_9_gram44_right : Option (Grid 12) := box12266_9_gram44_rightRows.map Grid.ofRows
private theorem box12266_9_gram44_right_eq : splitChild? row12266Orientation.signs box12266_9_gram44_run0 0 0 4 6 (-138420428953119) true = box12266_9_gram44_right := by decide +kernel

private def box12266_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram44_left.bind (run row12266Orientation.signs 11 0x74204296427672637043324074a692a6a7964296a964))).map Grid.toRows)
private def box12266_9_gram45_run0 : Option (Grid 12) := box12266_9_gram45_run0Rows.map Grid.ofRows
private theorem box12266_9_gram45_run0_eq : (box12266_9_gram44_left.bind (run row12266Orientation.signs 11 0x74204296427672637043324074a692a6a7964296a964)) = box12266_9_gram45_run0 := by decide +kernel

private theorem box12266_9_gram45_run : box12266_9_gram44_left.bind (run row12266Orientation.signs 11 0x74204296427672637043324074a692a6a7964296a964) = box12266_9_gram45_run0 :=
  box12266_9_gram45_run0_eq

def box12266_9_gram45 : Tree 12 := .close 11 0x74204296427672637043324074a692a6a7964296a964
private theorem box12266_9_gram45_checked : box12266_9_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram45_run (by decide +kernel)

private def box12266_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram44_right.bind (run row12266Orientation.signs 20 0x402142702170724021407420429692a37093726390437043324074a693a64296a376a794a394a964))).map Grid.toRows)
private def box12266_9_gram46_run0 : Option (Grid 12) := box12266_9_gram46_run0Rows.map Grid.ofRows
private theorem box12266_9_gram46_run0_eq : (box12266_9_gram44_right.bind (run row12266Orientation.signs 20 0x402142702170724021407420429692a37093726390437043324074a693a64296a376a794a394a964)) = box12266_9_gram46_run0 := by decide +kernel

private theorem box12266_9_gram46_run : box12266_9_gram44_right.bind (run row12266Orientation.signs 20 0x402142702170724021407420429692a37093726390437043324074a693a64296a376a794a394a964) = box12266_9_gram46_run0 :=
  box12266_9_gram46_run0_eq

def box12266_9_gram46 : Tree 12 := .close 20 0x402142702170724021407420429692a37093726390437043324074a693a64296a376a794a394a964
private theorem box12266_9_gram46_checked : box12266_9_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram46_run (by decide +kernel)

def box12266_9_gram44 : Tree 12 := .split 3 0x421074314031 4 6 (-138420428953119) box12266_9_gram45 box12266_9_gram46
private theorem box12266_9_gram44_checked : box12266_9_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram44_run box12266_9_gram44_left_eq box12266_9_gram44_right_eq box12266_9_gram45_checked box12266_9_gram46_checked

private def box12266_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram43_right.bind (run row12266Orientation.signs 24 0x74327240324074a642967042a73274329271423140313240213042969276a39472633240431042104296927191434031))).map Grid.toRows)
private def box12266_9_gram47_run0 : Option (Grid 12) := box12266_9_gram47_run0Rows.map Grid.ofRows
private theorem box12266_9_gram47_run0_eq : (box12266_9_gram43_right.bind (run row12266Orientation.signs 24 0x74327240324074a642967042a73274329271423140313240213042969276a39472633240431042104296927191434031)) = box12266_9_gram47_run0 := by decide +kernel

private theorem box12266_9_gram47_run : box12266_9_gram43_right.bind (run row12266Orientation.signs 24 0x74327240324074a642967042a73274329271423140313240213042969276a39472633240431042104296927191434031) = box12266_9_gram47_run0 :=
  box12266_9_gram47_run0_eq

def box12266_9_gram47 : Tree 12 := .close 24 0x74327240324074a642967042a73274329271423140313240213042969276a39472633240431042104296927191434031
private theorem box12266_9_gram47_checked : box12266_9_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram47_run (by decide +kernel)

def box12266_9_gram43 : Tree 12 := .split 5 0x904193a6a394a3767263 3 4 (92379220116636) box12266_9_gram44 box12266_9_gram47
private theorem box12266_9_gram43_checked : box12266_9_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram43_run box12266_9_gram43_left_eq box12266_9_gram43_right_eq box12266_9_gram44_checked box12266_9_gram47_checked

private def box12266_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram42_right.bind (run row12266Orientation.signs 5 0x43204296927121303276))).map Grid.toRows)
private def box12266_9_gram48_run0 : Option (Grid 12) := box12266_9_gram48_run0Rows.map Grid.ofRows
private theorem box12266_9_gram48_run0_eq : (box12266_9_gram42_right.bind (run row12266Orientation.signs 5 0x43204296927121303276)) = box12266_9_gram48_run0 := by decide +kernel

private theorem box12266_9_gram48_run : box12266_9_gram42_right.bind (run row12266Orientation.signs 5 0x43204296927121303276) = box12266_9_gram48_run0 :=
  box12266_9_gram48_run0_eq

def box12266_9_gram48 : Tree 12 := .close 5 0x43204296927121303276
private theorem box12266_9_gram48_checked : box12266_9_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram48_run (by decide +kernel)

def box12266_9_gram42 : Tree 12 := .split 3 0x914374a6a964 3 6 (160649832626973) box12266_9_gram43 box12266_9_gram48
private theorem box12266_9_gram42_checked : box12266_9_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram42_run box12266_9_gram42_left_eq box12266_9_gram42_right_eq box12266_9_gram43_checked box12266_9_gram48_checked

def box12266_9_gram38 : Tree 12 := .split 1 0x4031 4 6 (-161441033371360) box12266_9_gram39 box12266_9_gram42
private theorem box12266_9_gram38_checked : box12266_9_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram38_run box12266_9_gram38_left_eq box12266_9_gram38_right_eq box12266_9_gram39_checked box12266_9_gram42_checked

def box12266_9_gram30 : Tree 12 := .split 2 0x93766083 3 4 (69358615698395) box12266_9_gram31 box12266_9_gram38
private theorem box12266_9_gram30_checked : box12266_9_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram30_run box12266_9_gram30_left_eq box12266_9_gram30_right_eq box12266_9_gram31_checked box12266_9_gram38_checked

def box12266_9_gram2 : Tree 12 := .split 0 0x0 3 6 (114872357371953) box12266_9_gram3 box12266_9_gram30
private theorem box12266_9_gram2_checked : box12266_9_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram2_run box12266_9_gram2_left_eq box12266_9_gram2_right_eq box12266_9_gram3_checked box12266_9_gram30_checked

private def box12266_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram1_right.bind (run row12266Orientation.signs 1 0x7496))).map Grid.toRows)
private def box12266_9_gram49_run0 : Option (Grid 12) := box12266_9_gram49_run0Rows.map Grid.ofRows
private theorem box12266_9_gram49_run0_eq : (box12266_9_gram1_right.bind (run row12266Orientation.signs 1 0x7496)) = box12266_9_gram49_run0 := by decide +kernel

private theorem box12266_9_gram49_run : box12266_9_gram1_right.bind (run row12266Orientation.signs 1 0x7496) = box12266_9_gram49_run0 :=
  box12266_9_gram49_run0_eq

private def box12266_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram49_run0 0 0 3 6 (114872357371953) false).map Grid.toRows)
private def box12266_9_gram49_left : Option (Grid 12) := box12266_9_gram49_leftRows.map Grid.ofRows
private theorem box12266_9_gram49_left_eq : splitChild? row12266Orientation.signs box12266_9_gram49_run0 0 0 3 6 (114872357371953) false = box12266_9_gram49_left := by decide +kernel

private def box12266_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram49_run0 0 0 3 6 (114872357371953) true).map Grid.toRows)
private def box12266_9_gram49_right : Option (Grid 12) := box12266_9_gram49_rightRows.map Grid.ofRows
private theorem box12266_9_gram49_right_eq : splitChild? row12266Orientation.signs box12266_9_gram49_run0 0 0 3 6 (114872357371953) true = box12266_9_gram49_right := by decide +kernel

private theorem box12266_9_gram50_run : box12266_9_gram49_left.bind (run row12266Orientation.signs 0 0x0) = box12266_9_gram49_left :=
  run_from_zero row12266Orientation.signs 0 box12266_9_gram49_left

private def box12266_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram49_left 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box12266_9_gram50_left : Option (Grid 12) := box12266_9_gram50_leftRows.map Grid.ofRows
private theorem box12266_9_gram50_left_eq : splitChild? row12266Orientation.signs box12266_9_gram49_left 0 0 4 6 (-69358615698396) false = box12266_9_gram50_left := by decide +kernel

private def box12266_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram49_left 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box12266_9_gram50_right : Option (Grid 12) := box12266_9_gram50_rightRows.map Grid.ofRows
private theorem box12266_9_gram50_right_eq : splitChild? row12266Orientation.signs box12266_9_gram49_left 0 0 4 6 (-69358615698396) true = box12266_9_gram50_right := by decide +kernel

private def box12266_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram50_left.bind (run row12266Orientation.signs 3 0x42a691a4a964))).map Grid.toRows)
private def box12266_9_gram51_run0 : Option (Grid 12) := box12266_9_gram51_run0Rows.map Grid.ofRows
private theorem box12266_9_gram51_run0_eq : (box12266_9_gram50_left.bind (run row12266Orientation.signs 3 0x42a691a4a964)) = box12266_9_gram51_run0 := by decide +kernel

private theorem box12266_9_gram51_run : box12266_9_gram50_left.bind (run row12266Orientation.signs 3 0x42a691a4a964) = box12266_9_gram51_run0 :=
  box12266_9_gram51_run0_eq

private def box12266_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram51_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12266_9_gram51_left : Option (Grid 12) := box12266_9_gram51_leftRows.map Grid.ofRows
private theorem box12266_9_gram51_left_eq : splitChild? row12266Orientation.signs box12266_9_gram51_run0 0 0 3 4 (69358615698395) false = box12266_9_gram51_left := by decide +kernel

private def box12266_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram51_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12266_9_gram51_right : Option (Grid 12) := box12266_9_gram51_rightRows.map Grid.ofRows
private theorem box12266_9_gram51_right_eq : splitChild? row12266Orientation.signs box12266_9_gram51_run0 0 0 3 4 (69358615698395) true = box12266_9_gram51_right := by decide +kernel

private def box12266_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram51_left.bind (run row12266Orientation.signs 6 0x74939341917474a6a7947431))).map Grid.toRows)
private def box12266_9_gram52_run0 : Option (Grid 12) := box12266_9_gram52_run0Rows.map Grid.ofRows
private theorem box12266_9_gram52_run0_eq : (box12266_9_gram51_left.bind (run row12266Orientation.signs 6 0x74939341917474a6a7947431)) = box12266_9_gram52_run0 := by decide +kernel

private theorem box12266_9_gram52_run : box12266_9_gram51_left.bind (run row12266Orientation.signs 6 0x74939341917474a6a7947431) = box12266_9_gram52_run0 :=
  box12266_9_gram52_run0_eq

def box12266_9_gram52 : Tree 12 := .close 6 0x74939341917474a6a7947431
private theorem box12266_9_gram52_checked : box12266_9_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram52_run (by decide +kernel)

private def box12266_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram51_right.bind (run row12266Orientation.signs 3 0x324042104031))).map Grid.toRows)
private def box12266_9_gram53_run0 : Option (Grid 12) := box12266_9_gram53_run0Rows.map Grid.ofRows
private theorem box12266_9_gram53_run0_eq : (box12266_9_gram51_right.bind (run row12266Orientation.signs 3 0x324042104031)) = box12266_9_gram53_run0 := by decide +kernel

private theorem box12266_9_gram53_run : box12266_9_gram51_right.bind (run row12266Orientation.signs 3 0x324042104031) = box12266_9_gram53_run0 :=
  box12266_9_gram53_run0_eq

private def box12266_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram53_run0 0 0 3 6 (69094882116933) false).map Grid.toRows)
private def box12266_9_gram53_left : Option (Grid 12) := box12266_9_gram53_leftRows.map Grid.ofRows
private theorem box12266_9_gram53_left_eq : splitChild? row12266Orientation.signs box12266_9_gram53_run0 0 0 3 6 (69094882116933) false = box12266_9_gram53_left := by decide +kernel

private def box12266_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram53_run0 0 0 3 6 (69094882116933) true).map Grid.toRows)
private def box12266_9_gram53_right : Option (Grid 12) := box12266_9_gram53_rightRows.map Grid.ofRows
private theorem box12266_9_gram53_right_eq : splitChild? row12266Orientation.signs box12266_9_gram53_run0 0 0 3 6 (69094882116933) true = box12266_9_gram53_right := by decide +kernel

private def box12266_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram53_left.bind (run row12266Orientation.signs 2 0x43204263))).map Grid.toRows)
private def box12266_9_gram54_run0 : Option (Grid 12) := box12266_9_gram54_run0Rows.map Grid.ofRows
private theorem box12266_9_gram54_run0_eq : (box12266_9_gram53_left.bind (run row12266Orientation.signs 2 0x43204263)) = box12266_9_gram54_run0 := by decide +kernel

private theorem box12266_9_gram54_run : box12266_9_gram53_left.bind (run row12266Orientation.signs 2 0x43204263) = box12266_9_gram54_run0 :=
  box12266_9_gram54_run0_eq

def box12266_9_gram54 : Tree 12 := .close 2 0x43204263
private theorem box12266_9_gram54_checked : box12266_9_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram54_run (by decide +kernel)

private def box12266_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram53_right.bind (run row12266Orientation.signs 6 0x436063406430432042636043))).map Grid.toRows)
private def box12266_9_gram55_run0 : Option (Grid 12) := box12266_9_gram55_run0Rows.map Grid.ofRows
private theorem box12266_9_gram55_run0_eq : (box12266_9_gram53_right.bind (run row12266Orientation.signs 6 0x436063406430432042636043)) = box12266_9_gram55_run0 := by decide +kernel

private theorem box12266_9_gram55_run : box12266_9_gram53_right.bind (run row12266Orientation.signs 6 0x436063406430432042636043) = box12266_9_gram55_run0 :=
  box12266_9_gram55_run0_eq

def box12266_9_gram55 : Tree 12 := .close 6 0x436063406430432042636043
private theorem box12266_9_gram55_checked : box12266_9_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram55_run (by decide +kernel)

def box12266_9_gram53 : Tree 12 := .split 3 0x324042104031 3 6 (69094882116933) box12266_9_gram54 box12266_9_gram55
private theorem box12266_9_gram53_checked : box12266_9_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram53_run box12266_9_gram53_left_eq box12266_9_gram53_right_eq box12266_9_gram54_checked box12266_9_gram55_checked

def box12266_9_gram51 : Tree 12 := .split 3 0x42a691a4a964 3 4 (69358615698395) box12266_9_gram52 box12266_9_gram53
private theorem box12266_9_gram51_checked : box12266_9_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram51_run box12266_9_gram51_left_eq box12266_9_gram51_right_eq box12266_9_gram52_checked box12266_9_gram53_checked

private def box12266_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram50_right.bind (run row12266Orientation.signs 1 0x7496))).map Grid.toRows)
private def box12266_9_gram56_run0 : Option (Grid 12) := box12266_9_gram56_run0Rows.map Grid.ofRows
private theorem box12266_9_gram56_run0_eq : (box12266_9_gram50_right.bind (run row12266Orientation.signs 1 0x7496)) = box12266_9_gram56_run0 := by decide +kernel

private theorem box12266_9_gram56_run : box12266_9_gram50_right.bind (run row12266Orientation.signs 1 0x7496) = box12266_9_gram56_run0 :=
  box12266_9_gram56_run0_eq

private def box12266_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram56_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12266_9_gram56_left : Option (Grid 12) := box12266_9_gram56_leftRows.map Grid.ofRows
private theorem box12266_9_gram56_left_eq : splitChild? row12266Orientation.signs box12266_9_gram56_run0 0 0 3 4 (69358615698395) false = box12266_9_gram56_left := by decide +kernel

private def box12266_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram56_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12266_9_gram56_right : Option (Grid 12) := box12266_9_gram56_rightRows.map Grid.ofRows
private theorem box12266_9_gram56_right_eq : splitChild? row12266Orientation.signs box12266_9_gram56_run0 0 0 3 4 (69358615698395) true = box12266_9_gram56_right := by decide +kernel

private def box12266_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram56_left.bind (run row12266Orientation.signs 5 0x60737043604374314031))).map Grid.toRows)
private def box12266_9_gram57_run0 : Option (Grid 12) := box12266_9_gram57_run0Rows.map Grid.ofRows
private theorem box12266_9_gram57_run0_eq : (box12266_9_gram56_left.bind (run row12266Orientation.signs 5 0x60737043604374314031)) = box12266_9_gram57_run0 := by decide +kernel

private theorem box12266_9_gram57_run : box12266_9_gram56_left.bind (run row12266Orientation.signs 5 0x60737043604374314031) = box12266_9_gram57_run0 :=
  box12266_9_gram57_run0_eq

def box12266_9_gram57 : Tree 12 := .close 5 0x60737043604374314031
private theorem box12266_9_gram57_checked : box12266_9_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram57_run (by decide +kernel)

private def box12266_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram56_right.bind (run row12266Orientation.signs 6 0x307670646073704360434031))).map Grid.toRows)
private def box12266_9_gram58_run0 : Option (Grid 12) := box12266_9_gram58_run0Rows.map Grid.ofRows
private theorem box12266_9_gram58_run0_eq : (box12266_9_gram56_right.bind (run row12266Orientation.signs 6 0x307670646073704360434031)) = box12266_9_gram58_run0 := by decide +kernel

private theorem box12266_9_gram58_run : box12266_9_gram56_right.bind (run row12266Orientation.signs 6 0x307670646073704360434031) = box12266_9_gram58_run0 :=
  box12266_9_gram58_run0_eq

def box12266_9_gram58 : Tree 12 := .close 6 0x307670646073704360434031
private theorem box12266_9_gram58_checked : box12266_9_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram58_run (by decide +kernel)

def box12266_9_gram56 : Tree 12 := .split 1 0x7496 3 4 (69358615698395) box12266_9_gram57 box12266_9_gram58
private theorem box12266_9_gram56_checked : box12266_9_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram56_run box12266_9_gram56_left_eq box12266_9_gram56_right_eq box12266_9_gram57_checked box12266_9_gram58_checked

def box12266_9_gram50 : Tree 12 := .split 0 0x0 4 6 (-69358615698396) box12266_9_gram51 box12266_9_gram56
private theorem box12266_9_gram50_checked : box12266_9_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram50_run box12266_9_gram50_left_eq box12266_9_gram50_right_eq box12266_9_gram51_checked box12266_9_gram56_checked

private def box12266_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram49_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_9_gram59_run0 : Option (Grid 12) := box12266_9_gram59_run0Rows.map Grid.ofRows
private theorem box12266_9_gram59_run0_eq : (box12266_9_gram49_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_9_gram59_run0 := by decide +kernel

private theorem box12266_9_gram59_run : box12266_9_gram49_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_9_gram59_run0 :=
  box12266_9_gram59_run0_eq

private def box12266_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram59_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box12266_9_gram59_left : Option (Grid 12) := box12266_9_gram59_leftRows.map Grid.ofRows
private theorem box12266_9_gram59_left_eq : splitChild? row12266Orientation.signs box12266_9_gram59_run0 0 0 4 6 (-69358615698396) false = box12266_9_gram59_left := by decide +kernel

private def box12266_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram59_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box12266_9_gram59_right : Option (Grid 12) := box12266_9_gram59_rightRows.map Grid.ofRows
private theorem box12266_9_gram59_right_eq : splitChild? row12266Orientation.signs box12266_9_gram59_run0 0 0 4 6 (-69358615698396) true = box12266_9_gram59_right := by decide +kernel

private def box12266_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram59_left.bind (run row12266Orientation.signs 3 0x42a691a4a964))).map Grid.toRows)
private def box12266_9_gram60_run0 : Option (Grid 12) := box12266_9_gram60_run0Rows.map Grid.ofRows
private theorem box12266_9_gram60_run0_eq : (box12266_9_gram59_left.bind (run row12266Orientation.signs 3 0x42a691a4a964)) = box12266_9_gram60_run0 := by decide +kernel

private theorem box12266_9_gram60_run : box12266_9_gram59_left.bind (run row12266Orientation.signs 3 0x42a691a4a964) = box12266_9_gram60_run0 :=
  box12266_9_gram60_run0_eq

private def box12266_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram60_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12266_9_gram60_left : Option (Grid 12) := box12266_9_gram60_leftRows.map Grid.ofRows
private theorem box12266_9_gram60_left_eq : splitChild? row12266Orientation.signs box12266_9_gram60_run0 0 0 3 4 (69358615698395) false = box12266_9_gram60_left := by decide +kernel

private def box12266_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram60_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12266_9_gram60_right : Option (Grid 12) := box12266_9_gram60_rightRows.map Grid.ofRows
private theorem box12266_9_gram60_right_eq : splitChild? row12266Orientation.signs box12266_9_gram60_run0 0 0 3 4 (69358615698395) true = box12266_9_gram60_right := by decide +kernel

private def box12266_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram60_left.bind (run row12266Orientation.signs 7 0x309693a4637474a6a376a7947431))).map Grid.toRows)
private def box12266_9_gram61_run0 : Option (Grid 12) := box12266_9_gram61_run0Rows.map Grid.ofRows
private theorem box12266_9_gram61_run0_eq : (box12266_9_gram60_left.bind (run row12266Orientation.signs 7 0x309693a4637474a6a376a7947431)) = box12266_9_gram61_run0 := by decide +kernel

private theorem box12266_9_gram61_run : box12266_9_gram60_left.bind (run row12266Orientation.signs 7 0x309693a4637474a6a376a7947431) = box12266_9_gram61_run0 :=
  box12266_9_gram61_run0_eq

def box12266_9_gram61 : Tree 12 := .close 7 0x309693a4637474a6a376a7947431
private theorem box12266_9_gram61_checked : box12266_9_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram61_run (by decide +kernel)

private def box12266_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram60_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031))).map Grid.toRows)
private def box12266_9_gram62_run0 : Option (Grid 12) := box12266_9_gram62_run0Rows.map Grid.ofRows
private theorem box12266_9_gram62_run0_eq : (box12266_9_gram60_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031)) = box12266_9_gram62_run0 := by decide +kernel

private theorem box12266_9_gram62_run : box12266_9_gram60_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031) = box12266_9_gram62_run0 :=
  box12266_9_gram62_run0_eq

private def box12266_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram62_run0 0 0 3 6 (160649832626973) false).map Grid.toRows)
private def box12266_9_gram62_left : Option (Grid 12) := box12266_9_gram62_leftRows.map Grid.ofRows
private theorem box12266_9_gram62_left_eq : splitChild? row12266Orientation.signs box12266_9_gram62_run0 0 0 3 6 (160649832626973) false = box12266_9_gram62_left := by decide +kernel

private def box12266_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram62_run0 0 0 3 6 (160649832626973) true).map Grid.toRows)
private def box12266_9_gram62_right : Option (Grid 12) := box12266_9_gram62_rightRows.map Grid.ofRows
private theorem box12266_9_gram62_right_eq : splitChild? row12266Orientation.signs box12266_9_gram62_run0 0 0 3 6 (160649832626973) true = box12266_9_gram62_right := by decide +kernel

private def box12266_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram62_left.bind (run row12266Orientation.signs 32 0x60424271726121707240742061204210219774a64296927661949174607472637043a73232402130742074a6429692767263a732324042104296a3769276726370632130))).map Grid.toRows)
private def box12266_9_gram63_run0 : Option (Grid 12) := box12266_9_gram63_run0Rows.map Grid.ofRows
private theorem box12266_9_gram63_run0_eq : (box12266_9_gram62_left.bind (run row12266Orientation.signs 32 0x60424271726121707240742061204210219774a64296927661949174607472637043a73232402130742074a6429692767263a732324042104296a3769276726370632130)) = box12266_9_gram63_run0 := by decide +kernel

private def box12266_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram63_run0.bind (run row12266Orientation.signs 2 0x60424271))).map Grid.toRows)
private def box12266_9_gram63_run32 : Option (Grid 12) := box12266_9_gram63_run32Rows.map Grid.ofRows
private theorem box12266_9_gram63_run32_eq : (box12266_9_gram63_run0.bind (run row12266Orientation.signs 2 0x60424271)) = box12266_9_gram63_run32 := by decide +kernel

private theorem box12266_9_gram63_run : box12266_9_gram62_left.bind (run row12266Orientation.signs 34 0x60424271726121707240742061204210219774a64296927661949174607472637043a73232402130742074a6429692767263a732324042104296a3769276726370632130) = box12266_9_gram63_run32 :=
  run_from_eq row12266Orientation.signs 32 2 0x60424271726121707240742061204210219774a64296927661949174607472637043a73232402130742074a6429692767263a732324042104296a3769276726370632130 box12266_9_gram63_run0_eq (box12266_9_gram63_run32_eq)

def box12266_9_gram63 : Tree 12 := .close 34 0x60424271726121707240742061204210219774a64296927661949174607472637043a73232402130742074a6429692767263a732324042104296a3769276726370632130
private theorem box12266_9_gram63_checked : box12266_9_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram63_run (by decide +kernel)

private def box12266_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram62_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_9_gram64_run0 : Option (Grid 12) := box12266_9_gram64_run0Rows.map Grid.ofRows
private theorem box12266_9_gram64_run0_eq : (box12266_9_gram62_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_9_gram64_run0 := by decide +kernel

private theorem box12266_9_gram64_run : box12266_9_gram62_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_9_gram64_run0 :=
  box12266_9_gram64_run0_eq

def box12266_9_gram64 : Tree 12 := .close 2 0x43203276
private theorem box12266_9_gram64_checked : box12266_9_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram64_run (by decide +kernel)

def box12266_9_gram62 : Tree 12 := .split 10 0x32404210213032404210213032404210a3944031 3 6 (160649832626973) box12266_9_gram63 box12266_9_gram64
private theorem box12266_9_gram62_checked : box12266_9_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram62_run box12266_9_gram62_left_eq box12266_9_gram62_right_eq box12266_9_gram63_checked box12266_9_gram64_checked

def box12266_9_gram60 : Tree 12 := .split 3 0x42a691a4a964 3 4 (69358615698395) box12266_9_gram61 box12266_9_gram62
private theorem box12266_9_gram60_checked : box12266_9_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram60_run box12266_9_gram60_left_eq box12266_9_gram60_right_eq box12266_9_gram61_checked box12266_9_gram62_checked

private def box12266_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram59_right.bind (run row12266Orientation.signs 1 0x7496))).map Grid.toRows)
private def box12266_9_gram65_run0 : Option (Grid 12) := box12266_9_gram65_run0Rows.map Grid.ofRows
private theorem box12266_9_gram65_run0_eq : (box12266_9_gram59_right.bind (run row12266Orientation.signs 1 0x7496)) = box12266_9_gram65_run0 := by decide +kernel

private theorem box12266_9_gram65_run : box12266_9_gram59_right.bind (run row12266Orientation.signs 1 0x7496) = box12266_9_gram65_run0 :=
  box12266_9_gram65_run0_eq

private def box12266_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram65_run0 0 0 3 4 (69358615698395) false).map Grid.toRows)
private def box12266_9_gram65_left : Option (Grid 12) := box12266_9_gram65_leftRows.map Grid.ofRows
private theorem box12266_9_gram65_left_eq : splitChild? row12266Orientation.signs box12266_9_gram65_run0 0 0 3 4 (69358615698395) false = box12266_9_gram65_left := by decide +kernel

private def box12266_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_9_gram65_run0 0 0 3 4 (69358615698395) true).map Grid.toRows)
private def box12266_9_gram65_right : Option (Grid 12) := box12266_9_gram65_rightRows.map Grid.ofRows
private theorem box12266_9_gram65_right_eq : splitChild? row12266Orientation.signs box12266_9_gram65_run0 0 0 3 4 (69358615698395) true = box12266_9_gram65_right := by decide +kernel

private def box12266_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram65_left.bind (run row12266Orientation.signs 2 0x64737431))).map Grid.toRows)
private def box12266_9_gram66_run0 : Option (Grid 12) := box12266_9_gram66_run0Rows.map Grid.ofRows
private theorem box12266_9_gram66_run0_eq : (box12266_9_gram65_left.bind (run row12266Orientation.signs 2 0x64737431)) = box12266_9_gram66_run0 := by decide +kernel

private theorem box12266_9_gram66_run : box12266_9_gram65_left.bind (run row12266Orientation.signs 2 0x64737431) = box12266_9_gram66_run0 :=
  box12266_9_gram66_run0_eq

def box12266_9_gram66 : Tree 12 := .close 2 0x64737431
private theorem box12266_9_gram66_checked : box12266_9_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box12266_9_gram66_run (by decide +kernel)

private def box12266_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram65_right.bind (run row12266Orientation.signs 11 0x4032423132707240324021404320421042a670434031))).map Grid.toRows)
private def box12266_9_gram67_run0 : Option (Grid 12) := box12266_9_gram67_run0Rows.map Grid.ofRows
private theorem box12266_9_gram67_run0_eq : (box12266_9_gram65_right.bind (run row12266Orientation.signs 11 0x4032423132707240324021404320421042a670434031)) = box12266_9_gram67_run0 := by decide +kernel

private theorem box12266_9_gram67_run : box12266_9_gram65_right.bind (run row12266Orientation.signs 11 0x4032423132707240324021404320421042a670434031) = box12266_9_gram67_run0 :=
  box12266_9_gram67_run0_eq

def box12266_9_gram67 : Tree 12 := .close 11 0x4032423132707240324021404320421042a670434031
private theorem box12266_9_gram67_checked : box12266_9_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram67_run (by decide +kernel)

def box12266_9_gram65 : Tree 12 := .split 1 0x7496 3 4 (69358615698395) box12266_9_gram66 box12266_9_gram67
private theorem box12266_9_gram65_checked : box12266_9_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram65_run box12266_9_gram65_left_eq box12266_9_gram65_right_eq box12266_9_gram66_checked box12266_9_gram67_checked

def box12266_9_gram59 : Tree 12 := .split 1 0x9376 4 6 (-69358615698396) box12266_9_gram60 box12266_9_gram65
private theorem box12266_9_gram59_checked : box12266_9_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram59_run box12266_9_gram59_left_eq box12266_9_gram59_right_eq box12266_9_gram60_checked box12266_9_gram65_checked

def box12266_9_gram49 : Tree 12 := .split 1 0x7496 3 6 (114872357371953) box12266_9_gram50 box12266_9_gram59
private theorem box12266_9_gram49_checked : box12266_9_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_9_gram49_run box12266_9_gram49_left_eq box12266_9_gram49_right_eq box12266_9_gram50_checked box12266_9_gram59_checked

def box12266_9_gram1 : Tree 12 := .split 1 0x7431 4 6 (-115399824534878) box12266_9_gram2 box12266_9_gram49
private theorem box12266_9_gram1_checked : box12266_9_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_9_gram1_run box12266_9_gram1_left_eq box12266_9_gram1_right_eq box12266_9_gram2_checked box12266_9_gram49_checked

private def box12266_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_9_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_9_gram68_run0 : Option (Grid 12) := box12266_9_gram68_run0Rows.map Grid.ofRows
private theorem box12266_9_gram68_run0_eq : (box12266_9_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_9_gram68_run0 := by decide +kernel

private theorem box12266_9_gram68_run : box12266_9_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_9_gram68_run0 :=
  box12266_9_gram68_run0_eq

def box12266_9_gram68 : Tree 12 := .close 1 0x3041
private theorem box12266_9_gram68_checked : box12266_9_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_9_gram68_run (by decide +kernel)

def box12266_9_gram0 : Tree 12 := .split 9 0x32102130321021303210213032102130a7b2 3 4 (115399824534877) box12266_9_gram1 box12266_9_gram68
private theorem box12266_9_gram0_checked : box12266_9_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_9_start = true :=
  Tree.checkToFrom_split_eq box12266_9_gram0_run box12266_9_gram0_left_eq box12266_9_gram0_right_eq box12266_9_gram1_checked box12266_9_gram68_checked

def box12266_9 : CoherenceTree 12 := .box box12266_9_gram0

theorem box12266_9_checked : box12266_9.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12266_9_gram0)
    box12266_9_start_eq box12266_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
