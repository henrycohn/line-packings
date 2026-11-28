module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30308_6_start : Option (Grid 12) := box30308_6_startRows.map Grid.ofRows
private theorem box30308_6_start_eq : (some (angleStart row30308Pattern row30308Cuts (206004498580110, 206373934487043))) = box30308_6_start := by decide +kernel

private def box30308_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_start.bind (run row30308Orientation.signs 3 0xa27691a46572))).map Grid.toRows)
private def box30308_6_gram0_run0 : Option (Grid 12) := box30308_6_gram0_run0Rows.map Grid.ofRows
private theorem box30308_6_gram0_run0_eq : (box30308_6_start.bind (run row30308Orientation.signs 3 0xa27691a46572)) = box30308_6_gram0_run0 := by decide +kernel

private theorem box30308_6_gram0_run : box30308_6_start.bind (run row30308Orientation.signs 3 0xa27691a46572) = box30308_6_gram0_run0 :=
  box30308_6_gram0_run0_eq

private def box30308_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram0_run0 0 0 7 11 (112182478822456) false).map Grid.toRows)
private def box30308_6_gram0_left : Option (Grid 12) := box30308_6_gram0_leftRows.map Grid.ofRows
private theorem box30308_6_gram0_left_eq : splitChild? row30308Orientation.signs box30308_6_gram0_run0 0 0 7 11 (112182478822456) false = box30308_6_gram0_left := by decide +kernel

private def box30308_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram0_run0 0 0 7 11 (112182478822456) true).map Grid.toRows)
private def box30308_6_gram0_right : Option (Grid 12) := box30308_6_gram0_rightRows.map Grid.ofRows
private theorem box30308_6_gram0_right_eq : splitChild? row30308Orientation.signs box30308_6_gram0_run0 0 0 7 11 (112182478822456) true = box30308_6_gram0_right := by decide +kernel

private def box30308_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_6_gram1_run0 : Option (Grid 12) := box30308_6_gram1_run0Rows.map Grid.ofRows
private theorem box30308_6_gram1_run0_eq : (box30308_6_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_6_gram1_run0 := by decide +kernel

private theorem box30308_6_gram1_run : box30308_6_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_6_gram1_run0 :=
  box30308_6_gram1_run0_eq

private def box30308_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram1_run0 0 0 10 11 (115447380884958) false).map Grid.toRows)
private def box30308_6_gram1_left : Option (Grid 12) := box30308_6_gram1_leftRows.map Grid.ofRows
private theorem box30308_6_gram1_left_eq : splitChild? row30308Orientation.signs box30308_6_gram1_run0 0 0 10 11 (115447380884958) false = box30308_6_gram1_left := by decide +kernel

private def box30308_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram1_run0 0 0 10 11 (115447380884958) true).map Grid.toRows)
private def box30308_6_gram1_right : Option (Grid 12) := box30308_6_gram1_rightRows.map Grid.ofRows
private theorem box30308_6_gram1_right_eq : splitChild? row30308Orientation.signs box30308_6_gram1_run0 0 0 10 11 (115447380884958) true = box30308_6_gram1_right := by decide +kernel

private def box30308_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8))).map Grid.toRows)
private def box30308_6_gram2_run0 : Option (Grid 12) := box30308_6_gram2_run0Rows.map Grid.ofRows
private theorem box30308_6_gram2_run0_eq : (box30308_6_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8)) = box30308_6_gram2_run0 := by decide +kernel

private theorem box30308_6_gram2_run : box30308_6_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8) = box30308_6_gram2_run0 :=
  box30308_6_gram2_run0_eq

private def box30308_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram2_run0 0 0 7 11 (66123293454217) false).map Grid.toRows)
private def box30308_6_gram2_left : Option (Grid 12) := box30308_6_gram2_leftRows.map Grid.ofRows
private theorem box30308_6_gram2_left_eq : splitChild? row30308Orientation.signs box30308_6_gram2_run0 0 0 7 11 (66123293454217) false = box30308_6_gram2_left := by decide +kernel

private def box30308_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram2_run0 0 0 7 11 (66123293454217) true).map Grid.toRows)
private def box30308_6_gram2_right : Option (Grid 12) := box30308_6_gram2_rightRows.map Grid.ofRows
private theorem box30308_6_gram2_right_eq : splitChild? row30308Orientation.signs box30308_6_gram2_run0 0 0 7 11 (66123293454217) true = box30308_6_gram2_right := by decide +kernel

private def box30308_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram2_left.bind (run row30308Orientation.signs 2 0x32b7b276))).map Grid.toRows)
private def box30308_6_gram3_run0 : Option (Grid 12) := box30308_6_gram3_run0Rows.map Grid.ofRows
private theorem box30308_6_gram3_run0_eq : (box30308_6_gram2_left.bind (run row30308Orientation.signs 2 0x32b7b276)) = box30308_6_gram3_run0 := by decide +kernel

private theorem box30308_6_gram3_run : box30308_6_gram2_left.bind (run row30308Orientation.signs 2 0x32b7b276) = box30308_6_gram3_run0 :=
  box30308_6_gram3_run0_eq

private def box30308_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram3_run0 0 0 10 11 (69984104083915) false).map Grid.toRows)
private def box30308_6_gram3_left : Option (Grid 12) := box30308_6_gram3_leftRows.map Grid.ofRows
private theorem box30308_6_gram3_left_eq : splitChild? row30308Orientation.signs box30308_6_gram3_run0 0 0 10 11 (69984104083915) false = box30308_6_gram3_left := by decide +kernel

private def box30308_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram3_run0 0 0 10 11 (69984104083915) true).map Grid.toRows)
private def box30308_6_gram3_right : Option (Grid 12) := box30308_6_gram3_rightRows.map Grid.ofRows
private theorem box30308_6_gram3_right_eq : splitChild? row30308Orientation.signs box30308_6_gram3_run0 0 0 10 11 (69984104083915) true = box30308_6_gram3_right := by decide +kernel

private def box30308_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram3_left.bind (run row30308Orientation.signs 6 0x43baa4b943b9b4a9a3b8b4a8))).map Grid.toRows)
private def box30308_6_gram4_run0 : Option (Grid 12) := box30308_6_gram4_run0Rows.map Grid.ofRows
private theorem box30308_6_gram4_run0_eq : (box30308_6_gram3_left.bind (run row30308Orientation.signs 6 0x43baa4b943b9b4a9a3b8b4a8)) = box30308_6_gram4_run0 := by decide +kernel

private theorem box30308_6_gram4_run : box30308_6_gram3_left.bind (run row30308Orientation.signs 6 0x43baa4b943b9b4a9a3b8b4a8) = box30308_6_gram4_run0 :=
  box30308_6_gram4_run0_eq

def box30308_6_gram4 : Tree 12 := .close 6 0x43baa4b943b9b4a9a3b8b4a8
private theorem box30308_6_gram4_checked : box30308_6_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_6_gram4_run (by decide +kernel)

private def box30308_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram3_right.bind (run row30308Orientation.signs 13 0xb3212130321021b3b17371b231b221303120321031ba21baa3b7))).map Grid.toRows)
private def box30308_6_gram5_run0 : Option (Grid 12) := box30308_6_gram5_run0Rows.map Grid.ofRows
private theorem box30308_6_gram5_run0_eq : (box30308_6_gram3_right.bind (run row30308Orientation.signs 13 0xb3212130321021b3b17371b231b221303120321031ba21baa3b7)) = box30308_6_gram5_run0 := by decide +kernel

private theorem box30308_6_gram5_run : box30308_6_gram3_right.bind (run row30308Orientation.signs 13 0xb3212130321021b3b17371b231b221303120321031ba21baa3b7) = box30308_6_gram5_run0 :=
  box30308_6_gram5_run0_eq

def box30308_6_gram5 : Tree 12 := .close 13 0xb3212130321021b3b17371b231b221303120321031ba21baa3b7
private theorem box30308_6_gram5_checked : box30308_6_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30308_6_gram5_run (by decide +kernel)

def box30308_6_gram3 : Tree 12 := .split 2 0x32b7b276 10 11 (69984104083915) box30308_6_gram4 box30308_6_gram5
private theorem box30308_6_gram3_checked : box30308_6_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_6_gram3_run box30308_6_gram3_left_eq box30308_6_gram3_right_eq box30308_6_gram4_checked box30308_6_gram5_checked

private def box30308_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram2_right.bind (run row30308Orientation.signs 10 0x619792767194ba93957374b996b793b7b597b573))).map Grid.toRows)
private def box30308_6_gram6_run0 : Option (Grid 12) := box30308_6_gram6_run0Rows.map Grid.ofRows
private theorem box30308_6_gram6_run0_eq : (box30308_6_gram2_right.bind (run row30308Orientation.signs 10 0x619792767194ba93957374b996b793b7b597b573)) = box30308_6_gram6_run0 := by decide +kernel

private theorem box30308_6_gram6_run : box30308_6_gram2_right.bind (run row30308Orientation.signs 10 0x619792767194ba93957374b996b793b7b597b573) = box30308_6_gram6_run0 :=
  box30308_6_gram6_run0_eq

private def box30308_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram6_run0 0 0 10 11 (73137460333408) false).map Grid.toRows)
private def box30308_6_gram6_left : Option (Grid 12) := box30308_6_gram6_leftRows.map Grid.ofRows
private theorem box30308_6_gram6_left_eq : splitChild? row30308Orientation.signs box30308_6_gram6_run0 0 0 10 11 (73137460333408) false = box30308_6_gram6_left := by decide +kernel

private def box30308_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram6_run0 0 0 10 11 (73137460333408) true).map Grid.toRows)
private def box30308_6_gram6_right : Option (Grid 12) := box30308_6_gram6_rightRows.map Grid.ofRows
private theorem box30308_6_gram6_right_eq : splitChild? row30308Orientation.signs box30308_6_gram6_run0 0 0 10 11 (73137460333408) true = box30308_6_gram6_right := by decide +kernel

private def box30308_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram6_left.bind (run row30308Orientation.signs 8 0x43baa4b9a3b943b9b4a9b3a9b4a8a9b3))).map Grid.toRows)
private def box30308_6_gram7_run0 : Option (Grid 12) := box30308_6_gram7_run0Rows.map Grid.ofRows
private theorem box30308_6_gram7_run0_eq : (box30308_6_gram6_left.bind (run row30308Orientation.signs 8 0x43baa4b9a3b943b9b4a9b3a9b4a8a9b3)) = box30308_6_gram7_run0 := by decide +kernel

private theorem box30308_6_gram7_run : box30308_6_gram6_left.bind (run row30308Orientation.signs 8 0x43baa4b9a3b943b9b4a9b3a9b4a8a9b3) = box30308_6_gram7_run0 :=
  box30308_6_gram7_run0_eq

def box30308_6_gram7 : Tree 12 := .close 8 0x43baa4b9a3b943b9b4a9b3a9b4a8a9b3
private theorem box30308_6_gram7_checked : box30308_6_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30308_6_gram7_run (by decide +kernel)

private def box30308_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram6_right.bind (run row30308Orientation.signs 2 0x86ba21ba))).map Grid.toRows)
private def box30308_6_gram8_run0 : Option (Grid 12) := box30308_6_gram8_run0Rows.map Grid.ofRows
private theorem box30308_6_gram8_run0_eq : (box30308_6_gram6_right.bind (run row30308Orientation.signs 2 0x86ba21ba)) = box30308_6_gram8_run0 := by decide +kernel

private theorem box30308_6_gram8_run : box30308_6_gram6_right.bind (run row30308Orientation.signs 2 0x86ba21ba) = box30308_6_gram8_run0 :=
  box30308_6_gram8_run0_eq

private def box30308_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram8_run0 0 0 7 11 (89152886138336) false).map Grid.toRows)
private def box30308_6_gram8_left : Option (Grid 12) := box30308_6_gram8_leftRows.map Grid.ofRows
private theorem box30308_6_gram8_left_eq : splitChild? row30308Orientation.signs box30308_6_gram8_run0 0 0 7 11 (89152886138336) false = box30308_6_gram8_left := by decide +kernel

private def box30308_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram8_run0 0 0 7 11 (89152886138336) true).map Grid.toRows)
private def box30308_6_gram8_right : Option (Grid 12) := box30308_6_gram8_rightRows.map Grid.ofRows
private theorem box30308_6_gram8_right_eq : splitChild? row30308Orientation.signs box30308_6_gram8_run0 0 0 7 11 (89152886138336) true = box30308_6_gram8_right := by decide +kernel

private def box30308_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram8_left.bind (run row30308Orientation.signs 13 0x107371626152213061a931a9619732b521ba96b793b7b597b276))).map Grid.toRows)
private def box30308_6_gram9_run0 : Option (Grid 12) := box30308_6_gram9_run0Rows.map Grid.ofRows
private theorem box30308_6_gram9_run0_eq : (box30308_6_gram8_left.bind (run row30308Orientation.signs 13 0x107371626152213061a931a9619732b521ba96b793b7b597b276)) = box30308_6_gram9_run0 := by decide +kernel

private theorem box30308_6_gram9_run : box30308_6_gram8_left.bind (run row30308Orientation.signs 13 0x107371626152213061a931a9619732b521ba96b793b7b597b276) = box30308_6_gram9_run0 :=
  box30308_6_gram9_run0_eq

def box30308_6_gram9 : Tree 12 := .close 13 0x107371626152213061a931a9619732b521ba96b793b7b597b276
private theorem box30308_6_gram9_checked : box30308_6_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30308_6_gram9_run (by decide +kernel)

private def box30308_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram8_right.bind (run row30308Orientation.signs 31 0x632121303120321063a931a931b721b7b1976197917632b5b1a57195917596b3b573615263a921a965b896b795b7a3b793b763b792b7b597b39795b3b573))).map Grid.toRows)
private def box30308_6_gram10_run0 : Option (Grid 12) := box30308_6_gram10_run0Rows.map Grid.ofRows
private theorem box30308_6_gram10_run0_eq : (box30308_6_gram8_right.bind (run row30308Orientation.signs 31 0x632121303120321063a931a931b721b7b1976197917632b5b1a57195917596b3b573615263a921a965b896b795b7a3b793b763b792b7b597b39795b3b573)) = box30308_6_gram10_run0 := by decide +kernel

private theorem box30308_6_gram10_run : box30308_6_gram8_right.bind (run row30308Orientation.signs 31 0x632121303120321063a931a931b721b7b1976197917632b5b1a57195917596b3b573615263a921a965b896b795b7a3b793b763b792b7b597b39795b3b573) = box30308_6_gram10_run0 :=
  box30308_6_gram10_run0_eq

def box30308_6_gram10 : Tree 12 := .close 31 0x632121303120321063a931a931b721b7b1976197917632b5b1a57195917596b3b573615263a921a965b896b795b7a3b793b763b792b7b597b39795b3b573
private theorem box30308_6_gram10_checked : box30308_6_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30308_6_gram10_run (by decide +kernel)

def box30308_6_gram8 : Tree 12 := .split 2 0x86ba21ba 7 11 (89152886138336) box30308_6_gram9 box30308_6_gram10
private theorem box30308_6_gram8_checked : box30308_6_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30308_6_gram8_run box30308_6_gram8_left_eq box30308_6_gram8_right_eq box30308_6_gram9_checked box30308_6_gram10_checked

def box30308_6_gram6 : Tree 12 := .split 10 0x619792767194ba93957374b996b793b7b597b573 10 11 (73137460333408) box30308_6_gram7 box30308_6_gram8
private theorem box30308_6_gram6_checked : box30308_6_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_6_gram6_run box30308_6_gram6_left_eq box30308_6_gram6_right_eq box30308_6_gram7_checked box30308_6_gram8_checked

def box30308_6_gram2 : Tree 12 := .split 4 0xb194a3b8b4a8b1a8 7 11 (66123293454217) box30308_6_gram3 box30308_6_gram6
private theorem box30308_6_gram2_checked : box30308_6_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_6_gram2_run box30308_6_gram2_left_eq box30308_6_gram2_right_eq box30308_6_gram3_checked box30308_6_gram6_checked

private def box30308_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6))).map Grid.toRows)
private def box30308_6_gram11_run0 : Option (Grid 12) := box30308_6_gram11_run0Rows.map Grid.ofRows
private theorem box30308_6_gram11_run0_eq : (box30308_6_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6)) = box30308_6_gram11_run0 := by decide +kernel

private theorem box30308_6_gram11_run : box30308_6_gram1_right.bind (run row30308Orientation.signs 3 0xb194b4a9a2b6) = box30308_6_gram11_run0 :=
  box30308_6_gram11_run0_eq

private def box30308_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram11_run0 0 0 7 11 (66123293454217) false).map Grid.toRows)
private def box30308_6_gram11_left : Option (Grid 12) := box30308_6_gram11_leftRows.map Grid.ofRows
private theorem box30308_6_gram11_left_eq : splitChild? row30308Orientation.signs box30308_6_gram11_run0 0 0 7 11 (66123293454217) false = box30308_6_gram11_left := by decide +kernel

private def box30308_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram11_run0 0 0 7 11 (66123293454217) true).map Grid.toRows)
private def box30308_6_gram11_right : Option (Grid 12) := box30308_6_gram11_rightRows.map Grid.ofRows
private theorem box30308_6_gram11_right_eq : splitChild? row30308Orientation.signs box30308_6_gram11_run0 0 0 7 11 (66123293454217) true = box30308_6_gram11_right := by decide +kernel

private def box30308_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram11_left.bind (run row30308Orientation.signs 4 0x3270706363b7b276))).map Grid.toRows)
private def box30308_6_gram12_run0 : Option (Grid 12) := box30308_6_gram12_run0Rows.map Grid.ofRows
private theorem box30308_6_gram12_run0_eq : (box30308_6_gram11_left.bind (run row30308Orientation.signs 4 0x3270706363b7b276)) = box30308_6_gram12_run0 := by decide +kernel

private theorem box30308_6_gram12_run : box30308_6_gram11_left.bind (run row30308Orientation.signs 4 0x3270706363b7b276) = box30308_6_gram12_run0 :=
  box30308_6_gram12_run0_eq

private def box30308_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram12_run0 0 0 10 11 (160910657686000) false).map Grid.toRows)
private def box30308_6_gram12_left : Option (Grid 12) := box30308_6_gram12_leftRows.map Grid.ofRows
private theorem box30308_6_gram12_left_eq : splitChild? row30308Orientation.signs box30308_6_gram12_run0 0 0 10 11 (160910657686000) false = box30308_6_gram12_left := by decide +kernel

private def box30308_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram12_run0 0 0 10 11 (160910657686000) true).map Grid.toRows)
private def box30308_6_gram12_right : Option (Grid 12) := box30308_6_gram12_rightRows.map Grid.ofRows
private theorem box30308_6_gram12_right_eq : splitChild? row30308Orientation.signs box30308_6_gram12_run0 0 0 10 11 (160910657686000) true = box30308_6_gram12_right := by decide +kernel

private theorem box30308_6_gram13_run : box30308_6_gram12_left.bind (run row30308Orientation.signs 0 0x0) = box30308_6_gram12_left :=
  run_from_zero row30308Orientation.signs 0 box30308_6_gram12_left

private def box30308_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram12_left 0 0 7 11 (43093700770097) false).map Grid.toRows)
private def box30308_6_gram13_left : Option (Grid 12) := box30308_6_gram13_leftRows.map Grid.ofRows
private theorem box30308_6_gram13_left_eq : splitChild? row30308Orientation.signs box30308_6_gram12_left 0 0 7 11 (43093700770097) false = box30308_6_gram13_left := by decide +kernel

private def box30308_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram12_left 0 0 7 11 (43093700770097) true).map Grid.toRows)
private def box30308_6_gram13_right : Option (Grid 12) := box30308_6_gram13_rightRows.map Grid.ofRows
private theorem box30308_6_gram13_right_eq : splitChild? row30308Orientation.signs box30308_6_gram12_left 0 0 7 11 (43093700770097) true = box30308_6_gram13_right := by decide +kernel

private def box30308_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram13_left.bind (run row30308Orientation.signs 31 0xb19491b3b49391636152b13293a13120b3a821b3a391b1203120b07621b370b3b06360323270b1203120b06370632153603296b793b763b732b7b276b073))).map Grid.toRows)
private def box30308_6_gram14_run0 : Option (Grid 12) := box30308_6_gram14_run0Rows.map Grid.ofRows
private theorem box30308_6_gram14_run0_eq : (box30308_6_gram13_left.bind (run row30308Orientation.signs 31 0xb19491b3b49391636152b13293a13120b3a821b3a391b1203120b07621b370b3b06360323270b1203120b06370632153603296b793b763b732b7b276b073)) = box30308_6_gram14_run0 := by decide +kernel

private theorem box30308_6_gram14_run : box30308_6_gram13_left.bind (run row30308Orientation.signs 31 0xb19491b3b49391636152b13293a13120b3a821b3a391b1203120b07621b370b3b06360323270b1203120b06370632153603296b793b763b732b7b276b073) = box30308_6_gram14_run0 :=
  box30308_6_gram14_run0_eq

def box30308_6_gram14 : Tree 12 := .close 31 0xb19491b3b49391636152b13293a13120b3a821b3a391b1203120b07621b370b3b06360323270b1203120b06370632153603296b793b763b732b7b276b073
private theorem box30308_6_gram14_checked : box30308_6_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box30308_6_gram14_run (by decide +kernel)

private def box30308_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram13_right.bind (run row30308Orientation.signs 14 0x9132923121303120321031a921a993b732b79276b3a896b7a3b792b7))).map Grid.toRows)
private def box30308_6_gram15_run0 : Option (Grid 12) := box30308_6_gram15_run0Rows.map Grid.ofRows
private theorem box30308_6_gram15_run0_eq : (box30308_6_gram13_right.bind (run row30308Orientation.signs 14 0x9132923121303120321031a921a993b732b79276b3a896b7a3b792b7)) = box30308_6_gram15_run0 := by decide +kernel

private theorem box30308_6_gram15_run : box30308_6_gram13_right.bind (run row30308Orientation.signs 14 0x9132923121303120321031a921a993b732b79276b3a896b7a3b792b7) = box30308_6_gram15_run0 :=
  box30308_6_gram15_run0_eq

def box30308_6_gram15 : Tree 12 := .close 14 0x9132923121303120321031a921a993b732b79276b3a896b7a3b792b7
private theorem box30308_6_gram15_checked : box30308_6_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box30308_6_gram15_run (by decide +kernel)

def box30308_6_gram13 : Tree 12 := .split 0 0x0 7 11 (43093700770097) box30308_6_gram14 box30308_6_gram15
private theorem box30308_6_gram13_checked : box30308_6_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box30308_6_gram13_run box30308_6_gram13_left_eq box30308_6_gram13_right_eq box30308_6_gram14_checked box30308_6_gram15_checked

private def box30308_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram12_right.bind (run row30308Orientation.signs 2 0xb194b4a9))).map Grid.toRows)
private def box30308_6_gram16_run0 : Option (Grid 12) := box30308_6_gram16_run0Rows.map Grid.ofRows
private theorem box30308_6_gram16_run0_eq : (box30308_6_gram12_right.bind (run row30308Orientation.signs 2 0xb194b4a9)) = box30308_6_gram16_run0 := by decide +kernel

private theorem box30308_6_gram16_run : box30308_6_gram12_right.bind (run row30308Orientation.signs 2 0xb194b4a9) = box30308_6_gram16_run0 :=
  box30308_6_gram16_run0_eq

private def box30308_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram16_run0 0 0 7 11 (43093700770097) false).map Grid.toRows)
private def box30308_6_gram16_left : Option (Grid 12) := box30308_6_gram16_leftRows.map Grid.ofRows
private theorem box30308_6_gram16_left_eq : splitChild? row30308Orientation.signs box30308_6_gram16_run0 0 0 7 11 (43093700770097) false = box30308_6_gram16_left := by decide +kernel

private def box30308_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram16_run0 0 0 7 11 (43093700770097) true).map Grid.toRows)
private def box30308_6_gram16_right : Option (Grid 12) := box30308_6_gram16_rightRows.map Grid.ofRows
private theorem box30308_6_gram16_right_eq : splitChild? row30308Orientation.signs box30308_6_gram16_run0 0 0 7 11 (43093700770097) true = box30308_6_gram16_right := by decide +kernel

private def box30308_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram16_left.bind (run row30308Orientation.signs 21 0xb1a6b19461939163615293a1312091a421b365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276))).map Grid.toRows)
private def box30308_6_gram17_run0 : Option (Grid 12) := box30308_6_gram17_run0Rows.map Grid.ofRows
private theorem box30308_6_gram17_run0_eq : (box30308_6_gram16_left.bind (run row30308Orientation.signs 21 0xb1a6b19461939163615293a1312091a421b365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276)) = box30308_6_gram17_run0 := by decide +kernel

private theorem box30308_6_gram17_run : box30308_6_gram16_left.bind (run row30308Orientation.signs 21 0xb1a6b19461939163615293a1312091a421b365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276) = box30308_6_gram17_run0 :=
  box30308_6_gram17_run0_eq

def box30308_6_gram17 : Tree 12 := .close 21 0xb1a6b19461939163615293a1312091a421b365a23120b1a921a9a9b796b793b763b792b732b7a2b6b276
private theorem box30308_6_gram17_checked : box30308_6_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box30308_6_gram17_run (by decide +kernel)

private def box30308_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram16_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_6_gram18_run0 : Option (Grid 12) := box30308_6_gram18_run0Rows.map Grid.ofRows
private theorem box30308_6_gram18_run0_eq : (box30308_6_gram16_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_6_gram18_run0 := by decide +kernel

private theorem box30308_6_gram18_run : box30308_6_gram16_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_6_gram18_run0 :=
  box30308_6_gram18_run0_eq

def box30308_6_gram18 : Tree 12 := .close 1 0xb0a7
private theorem box30308_6_gram18_checked : box30308_6_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box30308_6_gram18_run (by decide +kernel)

def box30308_6_gram16 : Tree 12 := .split 2 0xb194b4a9 7 11 (43093700770097) box30308_6_gram17 box30308_6_gram18
private theorem box30308_6_gram16_checked : box30308_6_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box30308_6_gram16_run box30308_6_gram16_left_eq box30308_6_gram16_right_eq box30308_6_gram17_checked box30308_6_gram18_checked

def box30308_6_gram12 : Tree 12 := .split 4 0x3270706363b7b276 10 11 (160910657686000) box30308_6_gram13 box30308_6_gram16
private theorem box30308_6_gram12_checked : box30308_6_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box30308_6_gram12_run box30308_6_gram12_left_eq box30308_6_gram12_right_eq box30308_6_gram13_checked box30308_6_gram16_checked

private def box30308_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram11_right.bind (run row30308Orientation.signs 18 0x63a886b7b59795b3875331a993b753a7b597b573957386bab3a8a3b793b763b7b2a6ba76))).map Grid.toRows)
private def box30308_6_gram19_run0 : Option (Grid 12) := box30308_6_gram19_run0Rows.map Grid.ofRows
private theorem box30308_6_gram19_run0_eq : (box30308_6_gram11_right.bind (run row30308Orientation.signs 18 0x63a886b7b59795b3875331a993b753a7b597b573957386bab3a8a3b793b763b7b2a6ba76)) = box30308_6_gram19_run0 := by decide +kernel

private theorem box30308_6_gram19_run : box30308_6_gram11_right.bind (run row30308Orientation.signs 18 0x63a886b7b59795b3875331a993b753a7b597b573957386bab3a8a3b793b763b7b2a6ba76) = box30308_6_gram19_run0 :=
  box30308_6_gram19_run0_eq

private def box30308_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram19_run0 0 0 10 11 (145615214437013) false).map Grid.toRows)
private def box30308_6_gram19_left : Option (Grid 12) := box30308_6_gram19_leftRows.map Grid.ofRows
private theorem box30308_6_gram19_left_eq : splitChild? row30308Orientation.signs box30308_6_gram19_run0 0 0 10 11 (145615214437013) false = box30308_6_gram19_left := by decide +kernel

private def box30308_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_6_gram19_run0 0 0 10 11 (145615214437013) true).map Grid.toRows)
private def box30308_6_gram19_right : Option (Grid 12) := box30308_6_gram19_rightRows.map Grid.ofRows
private theorem box30308_6_gram19_right_eq : splitChild? row30308Orientation.signs box30308_6_gram19_run0 0 0 10 11 (145615214437013) true = box30308_6_gram19_right := by decide +kernel

private def box30308_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram19_left.bind (run row30308Orientation.signs 27 0x613232b12130321031b961a9b1a6b1a56193637261523120321031a921a963a893b792b76197927632b596b365b371b386ba63bab3a8))).map Grid.toRows)
private def box30308_6_gram20_run0 : Option (Grid 12) := box30308_6_gram20_run0Rows.map Grid.ofRows
private theorem box30308_6_gram20_run0_eq : (box30308_6_gram19_left.bind (run row30308Orientation.signs 27 0x613232b12130321031b961a9b1a6b1a56193637261523120321031a921a963a893b792b76197927632b596b365b371b386ba63bab3a8)) = box30308_6_gram20_run0 := by decide +kernel

private theorem box30308_6_gram20_run : box30308_6_gram19_left.bind (run row30308Orientation.signs 27 0x613232b12130321031b961a9b1a6b1a56193637261523120321031a921a963a893b792b76197927632b596b365b371b386ba63bab3a8) = box30308_6_gram20_run0 :=
  box30308_6_gram20_run0_eq

def box30308_6_gram20 : Tree 12 := .close 27 0x613232b12130321031b961a9b1a6b1a56193637261523120321031a921a963a893b792b76197927632b596b365b371b386ba63bab3a8
private theorem box30308_6_gram20_checked : box30308_6_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box30308_6_gram20_run (by decide +kernel)

private def box30308_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram19_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_6_gram21_run0 : Option (Grid 12) := box30308_6_gram21_run0Rows.map Grid.ofRows
private theorem box30308_6_gram21_run0_eq : (box30308_6_gram19_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_6_gram21_run0 := by decide +kernel

private theorem box30308_6_gram21_run : box30308_6_gram19_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_6_gram21_run0 :=
  box30308_6_gram21_run0_eq

def box30308_6_gram21 : Tree 12 := .close 1 0xb0a7
private theorem box30308_6_gram21_checked : box30308_6_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box30308_6_gram21_run (by decide +kernel)

def box30308_6_gram19 : Tree 12 := .split 18 0x63a886b7b59795b3875331a993b753a7b597b573957386bab3a8a3b793b763b7b2a6ba76 10 11 (145615214437013) box30308_6_gram20 box30308_6_gram21
private theorem box30308_6_gram19_checked : box30308_6_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box30308_6_gram19_run box30308_6_gram19_left_eq box30308_6_gram19_right_eq box30308_6_gram20_checked box30308_6_gram21_checked

def box30308_6_gram11 : Tree 12 := .split 3 0xb194b4a9a2b6 7 11 (66123293454217) box30308_6_gram12 box30308_6_gram19
private theorem box30308_6_gram11_checked : box30308_6_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_6_gram11_run box30308_6_gram11_left_eq box30308_6_gram11_right_eq box30308_6_gram12_checked box30308_6_gram19_checked

def box30308_6_gram1 : Tree 12 := .split 1 0xb276 10 11 (115447380884958) box30308_6_gram2 box30308_6_gram11
private theorem box30308_6_gram1_checked : box30308_6_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_6_gram1_run box30308_6_gram1_left_eq box30308_6_gram1_right_eq box30308_6_gram2_checked box30308_6_gram11_checked

private def box30308_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_6_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_6_gram22_run0 : Option (Grid 12) := box30308_6_gram22_run0Rows.map Grid.ofRows
private theorem box30308_6_gram22_run0_eq : (box30308_6_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_6_gram22_run0 := by decide +kernel

private theorem box30308_6_gram22_run : box30308_6_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_6_gram22_run0 :=
  box30308_6_gram22_run0_eq

def box30308_6_gram22 : Tree 12 := .close 1 0xb397
private theorem box30308_6_gram22_checked : box30308_6_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_6_gram22_run (by decide +kernel)

def box30308_6_gram0 : Tree 12 := .split 3 0xa27691a46572 7 11 (112182478822456) box30308_6_gram1 box30308_6_gram22
private theorem box30308_6_gram0_checked : box30308_6_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_6_start = true :=
  Tree.checkToFrom_split_eq box30308_6_gram0_run box30308_6_gram0_left_eq box30308_6_gram0_right_eq box30308_6_gram1_checked box30308_6_gram22_checked

def box30308_6 : CoherenceTree 12 := .box box30308_6_gram0

theorem box30308_6_checked : box30308_6.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30308_6_gram0)
    box30308_6_start_eq box30308_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
