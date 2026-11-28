module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12271_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12271_7_start : Option (Grid 12) := box12271_7_startRows.map Grid.ofRows
private theorem box12271_7_start_eq : (some (angleStart row12271Pattern row12271Cuts (206373934487043, 206743370393976))) = box12271_7_start := by decide +kernel

private def box12271_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_start.bind (run row12271Orientation.signs 12 0xb2852130321082b5b2852130321082b5b285b3a882b5b285))).map Grid.toRows)
private def box12271_7_gram0_run0 : Option (Grid 12) := box12271_7_gram0_run0Rows.map Grid.ofRows
private theorem box12271_7_gram0_run0_eq : (box12271_7_start.bind (run row12271Orientation.signs 12 0xb2852130321082b5b2852130321082b5b285b3a882b5b285)) = box12271_7_gram0_run0 := by decide +kernel

private theorem box12271_7_gram0_run : box12271_7_start.bind (run row12271Orientation.signs 12 0xb2852130321082b5b2852130321082b5b285b3a882b5b285) = box12271_7_gram0_run0 :=
  box12271_7_gram0_run0_eq

private def box12271_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram0_run0 0 0 0 11 (14704459909183) false).map Grid.toRows)
private def box12271_7_gram0_left : Option (Grid 12) := box12271_7_gram0_leftRows.map Grid.ofRows
private theorem box12271_7_gram0_left_eq : splitChild? row12271Orientation.signs box12271_7_gram0_run0 0 0 0 11 (14704459909183) false = box12271_7_gram0_left := by decide +kernel

private def box12271_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram0_run0 0 0 0 11 (14704459909183) true).map Grid.toRows)
private def box12271_7_gram0_right : Option (Grid 12) := box12271_7_gram0_rightRows.map Grid.ofRows
private theorem box12271_7_gram0_right_eq : splitChild? row12271Orientation.signs box12271_7_gram0_run0 0 0 0 11 (14704459909183) true = box12271_7_gram0_right := by decide +kernel

private theorem box12271_7_gram1_run : box12271_7_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram0_left

private def box12271_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram0_left 0 0 0 11 (-81314995333214) false).map Grid.toRows)
private def box12271_7_gram1_left : Option (Grid 12) := box12271_7_gram1_leftRows.map Grid.ofRows
private theorem box12271_7_gram1_left_eq : splitChild? row12271Orientation.signs box12271_7_gram0_left 0 0 0 11 (-81314995333214) false = box12271_7_gram1_left := by decide +kernel

private def box12271_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram0_left 0 0 0 11 (-81314995333214) true).map Grid.toRows)
private def box12271_7_gram1_right : Option (Grid 12) := box12271_7_gram1_rightRows.map Grid.ofRows
private theorem box12271_7_gram1_right_eq : splitChild? row12271Orientation.signs box12271_7_gram0_left 0 0 0 11 (-81314995333214) true = box12271_7_gram1_right := by decide +kernel

private theorem box12271_7_gram2_run : box12271_7_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram1_left

private def box12271_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram1_left 0 0 3 11 (-141544653471657) false).map Grid.toRows)
private def box12271_7_gram2_left : Option (Grid 12) := box12271_7_gram2_leftRows.map Grid.ofRows
private theorem box12271_7_gram2_left_eq : splitChild? row12271Orientation.signs box12271_7_gram1_left 0 0 3 11 (-141544653471657) false = box12271_7_gram2_left := by decide +kernel

private def box12271_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram1_left 0 0 3 11 (-141544653471657) true).map Grid.toRows)
private def box12271_7_gram2_right : Option (Grid 12) := box12271_7_gram2_rightRows.map Grid.ofRows
private theorem box12271_7_gram2_right_eq : splitChild? row12271Orientation.signs box12271_7_gram1_left 0 0 3 11 (-141544653471657) true = box12271_7_gram2_right := by decide +kernel

private def box12271_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram2_left.bind (run row12271Orientation.signs 5 0x5173875353b8b183b073))).map Grid.toRows)
private def box12271_7_gram3_run0 : Option (Grid 12) := box12271_7_gram3_run0Rows.map Grid.ofRows
private theorem box12271_7_gram3_run0_eq : (box12271_7_gram2_left.bind (run row12271Orientation.signs 5 0x5173875353b8b183b073)) = box12271_7_gram3_run0 := by decide +kernel

private theorem box12271_7_gram3_run : box12271_7_gram2_left.bind (run row12271Orientation.signs 5 0x5173875353b8b183b073) = box12271_7_gram3_run0 :=
  box12271_7_gram3_run0_eq

private def box12271_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram3_run0 0 0 0 11 (-125454783258022) false).map Grid.toRows)
private def box12271_7_gram3_left : Option (Grid 12) := box12271_7_gram3_leftRows.map Grid.ofRows
private theorem box12271_7_gram3_left_eq : splitChild? row12271Orientation.signs box12271_7_gram3_run0 0 0 0 11 (-125454783258022) false = box12271_7_gram3_left := by decide +kernel

private def box12271_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram3_run0 0 0 0 11 (-125454783258022) true).map Grid.toRows)
private def box12271_7_gram3_right : Option (Grid 12) := box12271_7_gram3_rightRows.map Grid.ofRows
private theorem box12271_7_gram3_right_eq : splitChild? row12271Orientation.signs box12271_7_gram3_run0 0 0 0 11 (-125454783258022) true = box12271_7_gram3_right := by decide +kernel

private def box12271_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130))).map Grid.toRows)
private def box12271_7_gram4_run0 : Option (Grid 12) := box12271_7_gram4_run0Rows.map Grid.ofRows
private theorem box12271_7_gram4_run0_eq : (box12271_7_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130)) = box12271_7_gram4_run0 := by decide +kernel

private theorem box12271_7_gram4_run : box12271_7_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130) = box12271_7_gram4_run0 :=
  box12271_7_gram4_run0_eq

def box12271_7_gram4 : Tree 12 := .close 5 0xb073705350b2b210b130
private theorem box12271_7_gram4_checked : box12271_7_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram4_run (by decide +kernel)

private def box12271_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram3_right.bind (run row12271Orientation.signs 4 0x50b2b21050b8b130))).map Grid.toRows)
private def box12271_7_gram5_run0 : Option (Grid 12) := box12271_7_gram5_run0Rows.map Grid.ofRows
private theorem box12271_7_gram5_run0_eq : (box12271_7_gram3_right.bind (run row12271Orientation.signs 4 0x50b2b21050b8b130)) = box12271_7_gram5_run0 := by decide +kernel

private theorem box12271_7_gram5_run : box12271_7_gram3_right.bind (run row12271Orientation.signs 4 0x50b2b21050b8b130) = box12271_7_gram5_run0 :=
  box12271_7_gram5_run0_eq

private def box12271_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram5_run0 0 0 3 11 (-174144011932817) false).map Grid.toRows)
private def box12271_7_gram5_left : Option (Grid 12) := box12271_7_gram5_leftRows.map Grid.ofRows
private theorem box12271_7_gram5_left_eq : splitChild? row12271Orientation.signs box12271_7_gram5_run0 0 0 3 11 (-174144011932817) false = box12271_7_gram5_left := by decide +kernel

private def box12271_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram5_run0 0 0 3 11 (-174144011932817) true).map Grid.toRows)
private def box12271_7_gram5_right : Option (Grid 12) := box12271_7_gram5_rightRows.map Grid.ofRows
private theorem box12271_7_gram5_right_eq : splitChild? row12271Orientation.signs box12271_7_gram5_run0 0 0 3 11 (-174144011932817) true = box12271_7_gram5_right := by decide +kernel

private def box12271_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram5_left.bind (run row12271Orientation.signs 4 0xb07370b8708587b3))).map Grid.toRows)
private def box12271_7_gram6_run0 : Option (Grid 12) := box12271_7_gram6_run0Rows.map Grid.ofRows
private theorem box12271_7_gram6_run0_eq : (box12271_7_gram5_left.bind (run row12271Orientation.signs 4 0xb07370b8708587b3)) = box12271_7_gram6_run0 := by decide +kernel

private theorem box12271_7_gram6_run : box12271_7_gram5_left.bind (run row12271Orientation.signs 4 0xb07370b8708587b3) = box12271_7_gram6_run0 :=
  box12271_7_gram6_run0_eq

def box12271_7_gram6 : Tree 12 := .close 4 0xb07370b8708587b3
private theorem box12271_7_gram6_checked : box12271_7_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram6_run (by decide +kernel)

private def box12271_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram5_right.bind (run row12271Orientation.signs 6 0xb0737051513053b851b0b130))).map Grid.toRows)
private def box12271_7_gram7_run0 : Option (Grid 12) := box12271_7_gram7_run0Rows.map Grid.ofRows
private theorem box12271_7_gram7_run0_eq : (box12271_7_gram5_right.bind (run row12271Orientation.signs 6 0xb0737051513053b851b0b130)) = box12271_7_gram7_run0 := by decide +kernel

private theorem box12271_7_gram7_run : box12271_7_gram5_right.bind (run row12271Orientation.signs 6 0xb0737051513053b851b0b130) = box12271_7_gram7_run0 :=
  box12271_7_gram7_run0_eq

def box12271_7_gram7 : Tree 12 := .close 6 0xb0737051513053b851b0b130
private theorem box12271_7_gram7_checked : box12271_7_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram7_run (by decide +kernel)

def box12271_7_gram5 : Tree 12 := .split 4 0x50b2b21050b8b130 3 11 (-174144011932817) box12271_7_gram6 box12271_7_gram7
private theorem box12271_7_gram5_checked : box12271_7_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram5_run box12271_7_gram5_left_eq box12271_7_gram5_right_eq box12271_7_gram6_checked box12271_7_gram7_checked

def box12271_7_gram3 : Tree 12 := .split 5 0x5173875353b8b183b073 0 11 (-125454783258022) box12271_7_gram4 box12271_7_gram5
private theorem box12271_7_gram3_checked : box12271_7_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram3_run box12271_7_gram3_left_eq box12271_7_gram3_right_eq box12271_7_gram4_checked box12271_7_gram5_checked

private def box12271_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram2_right.bind (run row12271Orientation.signs 19 0x705350b2706253b860b3b253725360b2b320b210321053b821b0b380b13063b863b7b083b173))).map Grid.toRows)
private def box12271_7_gram8_run0 : Option (Grid 12) := box12271_7_gram8_run0Rows.map Grid.ofRows
private theorem box12271_7_gram8_run0_eq : (box12271_7_gram2_right.bind (run row12271Orientation.signs 19 0x705350b2706253b860b3b253725360b2b320b210321053b821b0b380b13063b863b7b083b173)) = box12271_7_gram8_run0 := by decide +kernel

private theorem box12271_7_gram8_run : box12271_7_gram2_right.bind (run row12271Orientation.signs 19 0x705350b2706253b860b3b253725360b2b320b210321053b821b0b380b13063b863b7b083b173) = box12271_7_gram8_run0 :=
  box12271_7_gram8_run0_eq

def box12271_7_gram8 : Tree 12 := .close 19 0x705350b2706253b860b3b253725360b2b320b210321053b821b0b380b13063b863b7b083b173
private theorem box12271_7_gram8_checked : box12271_7_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram8_run (by decide +kernel)

def box12271_7_gram2 : Tree 12 := .split 0 0x0 3 11 (-141544653471657) box12271_7_gram3 box12271_7_gram8
private theorem box12271_7_gram2_checked : box12271_7_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram2_run box12271_7_gram2_left_eq box12271_7_gram2_right_eq box12271_7_gram3_checked box12271_7_gram8_checked

private theorem box12271_7_gram9_run : box12271_7_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram1_right

private def box12271_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram1_right 0 0 3 11 (-128729686645062) false).map Grid.toRows)
private def box12271_7_gram9_left : Option (Grid 12) := box12271_7_gram9_leftRows.map Grid.ofRows
private theorem box12271_7_gram9_left_eq : splitChild? row12271Orientation.signs box12271_7_gram1_right 0 0 3 11 (-128729686645062) false = box12271_7_gram9_left := by decide +kernel

private def box12271_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram1_right 0 0 3 11 (-128729686645062) true).map Grid.toRows)
private def box12271_7_gram9_right : Option (Grid 12) := box12271_7_gram9_rightRows.map Grid.ofRows
private theorem box12271_7_gram9_right_eq : splitChild? row12271Orientation.signs box12271_7_gram1_right 0 0 3 11 (-128729686645062) true = box12271_7_gram9_right := by decide +kernel

private def box12271_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram9_left.bind (run row12271Orientation.signs 2 0x875353b8))).map Grid.toRows)
private def box12271_7_gram10_run0 : Option (Grid 12) := box12271_7_gram10_run0Rows.map Grid.ofRows
private theorem box12271_7_gram10_run0_eq : (box12271_7_gram9_left.bind (run row12271Orientation.signs 2 0x875353b8)) = box12271_7_gram10_run0 := by decide +kernel

private theorem box12271_7_gram10_run : box12271_7_gram9_left.bind (run row12271Orientation.signs 2 0x875353b8) = box12271_7_gram10_run0 :=
  box12271_7_gram10_run0_eq

private def box12271_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram10_run0 0 0 0 11 (-33305267712016) false).map Grid.toRows)
private def box12271_7_gram10_left : Option (Grid 12) := box12271_7_gram10_leftRows.map Grid.ofRows
private theorem box12271_7_gram10_left_eq : splitChild? row12271Orientation.signs box12271_7_gram10_run0 0 0 0 11 (-33305267712016) false = box12271_7_gram10_left := by decide +kernel

private def box12271_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram10_run0 0 0 0 11 (-33305267712016) true).map Grid.toRows)
private def box12271_7_gram10_right : Option (Grid 12) := box12271_7_gram10_rightRows.map Grid.ofRows
private theorem box12271_7_gram10_right_eq : splitChild? row12271Orientation.signs box12271_7_gram10_run0 0 0 0 11 (-33305267712016) true = box12271_7_gram10_right := by decide +kernel

private def box12271_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8))).map Grid.toRows)
private def box12271_7_gram11_run0 : Option (Grid 12) := box12271_7_gram11_run0Rows.map Grid.ofRows
private theorem box12271_7_gram11_run0_eq : (box12271_7_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8)) = box12271_7_gram11_run0 := by decide +kernel

private theorem box12271_7_gram11_run : box12271_7_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8) = box12271_7_gram11_run0 :=
  box12271_7_gram11_run0_eq

private def box12271_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram11_run0 0 0 3 11 (-167736528519519) false).map Grid.toRows)
private def box12271_7_gram11_left : Option (Grid 12) := box12271_7_gram11_leftRows.map Grid.ofRows
private theorem box12271_7_gram11_left_eq : splitChild? row12271Orientation.signs box12271_7_gram11_run0 0 0 3 11 (-167736528519519) false = box12271_7_gram11_left := by decide +kernel

private def box12271_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram11_run0 0 0 3 11 (-167736528519519) true).map Grid.toRows)
private def box12271_7_gram11_right : Option (Grid 12) := box12271_7_gram11_rightRows.map Grid.ofRows
private theorem box12271_7_gram11_right_eq : splitChild? row12271Orientation.signs box12271_7_gram11_run0 0 0 3 11 (-167736528519519) true = box12271_7_gram11_right := by decide +kernel

private def box12271_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram11_left.bind (run row12271Orientation.signs 30 0x321021b932b892b682b5b28582b0213032b882b5b28582b0b25082b550b2b25050b2b250b13050b2b0525073b25070b8b18381735073875353b887b3))).map Grid.toRows)
private def box12271_7_gram12_run0 : Option (Grid 12) := box12271_7_gram12_run0Rows.map Grid.ofRows
private theorem box12271_7_gram12_run0_eq : (box12271_7_gram11_left.bind (run row12271Orientation.signs 30 0x321021b932b892b682b5b28582b0213032b882b5b28582b0b25082b550b2b25050b2b250b13050b2b0525073b25070b8b18381735073875353b887b3)) = box12271_7_gram12_run0 := by decide +kernel

private theorem box12271_7_gram12_run : box12271_7_gram11_left.bind (run row12271Orientation.signs 30 0x321021b932b892b682b5b28582b0213032b882b5b28582b0b25082b550b2b25050b2b250b13050b2b0525073b25070b8b18381735073875353b887b3) = box12271_7_gram12_run0 :=
  box12271_7_gram12_run0_eq

def box12271_7_gram12 : Tree 12 := .close 30 0x321021b932b892b682b5b28582b0213032b882b5b28582b0b25082b550b2b25050b2b250b13050b2b0525073b25070b8b18381735073875353b887b3
private theorem box12271_7_gram12_checked : box12271_7_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram12_run (by decide +kernel)

private def box12271_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram11_right.bind (run row12271Orientation.signs 13 0xb230b320321032b882b5b28582b021b0b250b13050b8b173b073))).map Grid.toRows)
private def box12271_7_gram13_run0 : Option (Grid 12) := box12271_7_gram13_run0Rows.map Grid.ofRows
private theorem box12271_7_gram13_run0_eq : (box12271_7_gram11_right.bind (run row12271Orientation.signs 13 0xb230b320321032b882b5b28582b021b0b250b13050b8b173b073)) = box12271_7_gram13_run0 := by decide +kernel

private theorem box12271_7_gram13_run : box12271_7_gram11_right.bind (run row12271Orientation.signs 13 0xb230b320321032b882b5b28582b021b0b250b13050b8b173b073) = box12271_7_gram13_run0 :=
  box12271_7_gram13_run0_eq

def box12271_7_gram13 : Tree 12 := .close 13 0xb230b320321032b882b5b28582b021b0b250b13050b8b173b073
private theorem box12271_7_gram13_checked : box12271_7_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram13_run (by decide +kernel)

def box12271_7_gram11 : Tree 12 := .split 2 0x50b270b8 3 11 (-167736528519519) box12271_7_gram12 box12271_7_gram13
private theorem box12271_7_gram11_checked : box12271_7_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram11_run box12271_7_gram11_left_eq box12271_7_gram11_right_eq box12271_7_gram12_checked box12271_7_gram13_checked

private def box12271_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram10_right.bind (run row12271Orientation.signs 2 0x50b250b8))).map Grid.toRows)
private def box12271_7_gram14_run0 : Option (Grid 12) := box12271_7_gram14_run0Rows.map Grid.ofRows
private theorem box12271_7_gram14_run0_eq : (box12271_7_gram10_right.bind (run row12271Orientation.signs 2 0x50b250b8)) = box12271_7_gram14_run0 := by decide +kernel

private theorem box12271_7_gram14_run : box12271_7_gram10_right.bind (run row12271Orientation.signs 2 0x50b250b8) = box12271_7_gram14_run0 :=
  box12271_7_gram14_run0_eq

private def box12271_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram14_run0 0 0 3 11 (-167736528519519) false).map Grid.toRows)
private def box12271_7_gram14_left : Option (Grid 12) := box12271_7_gram14_leftRows.map Grid.ofRows
private theorem box12271_7_gram14_left_eq : splitChild? row12271Orientation.signs box12271_7_gram14_run0 0 0 3 11 (-167736528519519) false = box12271_7_gram14_left := by decide +kernel

private def box12271_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram14_run0 0 0 3 11 (-167736528519519) true).map Grid.toRows)
private def box12271_7_gram14_right : Option (Grid 12) := box12271_7_gram14_rightRows.map Grid.ofRows
private theorem box12271_7_gram14_right_eq : splitChild? row12271Orientation.signs box12271_7_gram14_run0 0 0 3 11 (-167736528519519) true = box12271_7_gram14_right := by decide +kernel

private def box12271_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram14_left.bind (run row12271Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box12271_7_gram15_run0 : Option (Grid 12) := box12271_7_gram15_run0Rows.map Grid.ofRows
private theorem box12271_7_gram15_run0_eq : (box12271_7_gram14_left.bind (run row12271Orientation.signs 2 0x817387b3)) = box12271_7_gram15_run0 := by decide +kernel

private theorem box12271_7_gram15_run : box12271_7_gram14_left.bind (run row12271Orientation.signs 2 0x817387b3) = box12271_7_gram15_run0 :=
  box12271_7_gram15_run0_eq

private def box12271_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram15_run0 0 0 0 11 (-9300403901417) false).map Grid.toRows)
private def box12271_7_gram15_left : Option (Grid 12) := box12271_7_gram15_leftRows.map Grid.ofRows
private theorem box12271_7_gram15_left_eq : splitChild? row12271Orientation.signs box12271_7_gram15_run0 0 0 0 11 (-9300403901417) false = box12271_7_gram15_left := by decide +kernel

private def box12271_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram15_run0 0 0 0 11 (-9300403901417) true).map Grid.toRows)
private def box12271_7_gram15_right : Option (Grid 12) := box12271_7_gram15_rightRows.map Grid.ofRows
private theorem box12271_7_gram15_right_eq : splitChild? row12271Orientation.signs box12271_7_gram15_run0 0 0 0 11 (-9300403901417) true = box12271_7_gram15_right := by decide +kernel

private def box12271_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram15_left.bind (run row12271Orientation.signs 16 0x321021b932b892b682b5b285b18382b081b021b082b5b285b18382b0b250b130))).map Grid.toRows)
private def box12271_7_gram16_run0 : Option (Grid 12) := box12271_7_gram16_run0Rows.map Grid.ofRows
private theorem box12271_7_gram16_run0_eq : (box12271_7_gram15_left.bind (run row12271Orientation.signs 16 0x321021b932b892b682b5b285b18382b081b021b082b5b285b18382b0b250b130)) = box12271_7_gram16_run0 := by decide +kernel

private theorem box12271_7_gram16_run : box12271_7_gram15_left.bind (run row12271Orientation.signs 16 0x321021b932b892b682b5b285b18382b081b021b082b5b285b18382b0b250b130) = box12271_7_gram16_run0 :=
  box12271_7_gram16_run0_eq

def box12271_7_gram16 : Tree 12 := .close 16 0x321021b932b892b682b5b285b18382b081b021b082b5b285b18382b0b250b130
private theorem box12271_7_gram16_checked : box12271_7_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram16_run (by decide +kernel)

private def box12271_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram15_right.bind (run row12271Orientation.signs 17 0x321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b0b250b130))).map Grid.toRows)
private def box12271_7_gram17_run0 : Option (Grid 12) := box12271_7_gram17_run0Rows.map Grid.ofRows
private theorem box12271_7_gram17_run0_eq : (box12271_7_gram15_right.bind (run row12271Orientation.signs 17 0x321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b0b250b130)) = box12271_7_gram17_run0 := by decide +kernel

private theorem box12271_7_gram17_run : box12271_7_gram15_right.bind (run row12271Orientation.signs 17 0x321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b0b250b130) = box12271_7_gram17_run0 :=
  box12271_7_gram17_run0_eq

def box12271_7_gram17 : Tree 12 := .close 17 0x321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b0b250b130
private theorem box12271_7_gram17_checked : box12271_7_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram17_run (by decide +kernel)

def box12271_7_gram15 : Tree 12 := .split 2 0x817387b3 0 11 (-9300403901417) box12271_7_gram16 box12271_7_gram17
private theorem box12271_7_gram15_checked : box12271_7_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram15_run box12271_7_gram15_left_eq box12271_7_gram15_right_eq box12271_7_gram16_checked box12271_7_gram17_checked

private def box12271_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram14_right.bind (run row12271Orientation.signs 12 0x82b5b250507370b893b7a5b3b1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_7_gram18_run0 : Option (Grid 12) := box12271_7_gram18_run0Rows.map Grid.ofRows
private theorem box12271_7_gram18_run0_eq : (box12271_7_gram14_right.bind (run row12271Orientation.signs 12 0x82b5b250507370b893b7a5b3b1838173875353b8a3b787b3)) = box12271_7_gram18_run0 := by decide +kernel

private theorem box12271_7_gram18_run : box12271_7_gram14_right.bind (run row12271Orientation.signs 12 0x82b5b250507370b893b7a5b3b1838173875353b8a3b787b3) = box12271_7_gram18_run0 :=
  box12271_7_gram18_run0_eq

private def box12271_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram18_run0 0 0 0 11 (-9300403901417) false).map Grid.toRows)
private def box12271_7_gram18_left : Option (Grid 12) := box12271_7_gram18_leftRows.map Grid.ofRows
private theorem box12271_7_gram18_left_eq : splitChild? row12271Orientation.signs box12271_7_gram18_run0 0 0 0 11 (-9300403901417) false = box12271_7_gram18_left := by decide +kernel

private def box12271_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram18_run0 0 0 0 11 (-9300403901417) true).map Grid.toRows)
private def box12271_7_gram18_right : Option (Grid 12) := box12271_7_gram18_rightRows.map Grid.ofRows
private theorem box12271_7_gram18_right_eq : splitChild? row12271Orientation.signs box12271_7_gram18_run0 0 0 0 11 (-9300403901417) true = box12271_7_gram18_right := by decide +kernel

private def box12271_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram18_left.bind (run row12271Orientation.signs 14 0x91a4a98393b291b232b0213032b8a1b792b682b5b28582b0b250b130))).map Grid.toRows)
private def box12271_7_gram19_run0 : Option (Grid 12) := box12271_7_gram19_run0Rows.map Grid.ofRows
private theorem box12271_7_gram19_run0_eq : (box12271_7_gram18_left.bind (run row12271Orientation.signs 14 0x91a4a98393b291b232b0213032b8a1b792b682b5b28582b0b250b130)) = box12271_7_gram19_run0 := by decide +kernel

private theorem box12271_7_gram19_run : box12271_7_gram18_left.bind (run row12271Orientation.signs 14 0x91a4a98393b291b232b0213032b8a1b792b682b5b28582b0b250b130) = box12271_7_gram19_run0 :=
  box12271_7_gram19_run0_eq

def box12271_7_gram19 : Tree 12 := .close 14 0x91a4a98393b291b232b0213032b8a1b792b682b5b28582b0b250b130
private theorem box12271_7_gram19_checked : box12271_7_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram19_run (by decide +kernel)

private def box12271_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram18_right.bind (run row12271Orientation.signs 30 0xb1a771b6b19691a4a194a983a153615393b291b261b2513292b132b051b0b1302130b1206120321032b892b682b5b28560b250b282b021b0b250b130))).map Grid.toRows)
private def box12271_7_gram20_run0 : Option (Grid 12) := box12271_7_gram20_run0Rows.map Grid.ofRows
private theorem box12271_7_gram20_run0_eq : (box12271_7_gram18_right.bind (run row12271Orientation.signs 30 0xb1a771b6b19691a4a194a983a153615393b291b261b2513292b132b051b0b1302130b1206120321032b892b682b5b28560b250b282b021b0b250b130)) = box12271_7_gram20_run0 := by decide +kernel

private theorem box12271_7_gram20_run : box12271_7_gram18_right.bind (run row12271Orientation.signs 30 0xb1a771b6b19691a4a194a983a153615393b291b261b2513292b132b051b0b1302130b1206120321032b892b682b5b28560b250b282b021b0b250b130) = box12271_7_gram20_run0 :=
  box12271_7_gram20_run0_eq

def box12271_7_gram20 : Tree 12 := .close 30 0xb1a771b6b19691a4a194a983a153615393b291b261b2513292b132b051b0b1302130b1206120321032b892b682b5b28560b250b282b021b0b250b130
private theorem box12271_7_gram20_checked : box12271_7_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram20_run (by decide +kernel)

def box12271_7_gram18 : Tree 12 := .split 12 0x82b5b250507370b893b7a5b3b1838173875353b8a3b787b3 0 11 (-9300403901417) box12271_7_gram19 box12271_7_gram20
private theorem box12271_7_gram18_checked : box12271_7_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram18_run box12271_7_gram18_left_eq box12271_7_gram18_right_eq box12271_7_gram19_checked box12271_7_gram20_checked

def box12271_7_gram14 : Tree 12 := .split 2 0x50b250b8 3 11 (-167736528519519) box12271_7_gram15 box12271_7_gram18
private theorem box12271_7_gram14_checked : box12271_7_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram14_run box12271_7_gram14_left_eq box12271_7_gram14_right_eq box12271_7_gram15_checked box12271_7_gram18_checked

def box12271_7_gram10 : Tree 12 := .split 2 0x875353b8 0 11 (-33305267712016) box12271_7_gram11 box12271_7_gram14
private theorem box12271_7_gram10_checked : box12271_7_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram10_run box12271_7_gram10_left_eq box12271_7_gram10_right_eq box12271_7_gram11_checked box12271_7_gram14_checked

private def box12271_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram9_right.bind (run row12271Orientation.signs 17 0x63b5b36565b363b0b360b63065205062605260b365736073507363b870b863b787b3))).map Grid.toRows)
private def box12271_7_gram21_run0 : Option (Grid 12) := box12271_7_gram21_run0Rows.map Grid.ofRows
private theorem box12271_7_gram21_run0_eq : (box12271_7_gram9_right.bind (run row12271Orientation.signs 17 0x63b5b36565b363b0b360b63065205062605260b365736073507363b870b863b787b3)) = box12271_7_gram21_run0 := by decide +kernel

private theorem box12271_7_gram21_run : box12271_7_gram9_right.bind (run row12271Orientation.signs 17 0x63b5b36565b363b0b360b63065205062605260b365736073507363b870b863b787b3) = box12271_7_gram21_run0 :=
  box12271_7_gram21_run0_eq

def box12271_7_gram21 : Tree 12 := .close 17 0x63b5b36565b363b0b360b63065205062605260b365736073507363b870b863b787b3
private theorem box12271_7_gram21_checked : box12271_7_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram21_run (by decide +kernel)

def box12271_7_gram9 : Tree 12 := .split 0 0x0 3 11 (-128729686645062) box12271_7_gram10 box12271_7_gram21
private theorem box12271_7_gram9_checked : box12271_7_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram9_run box12271_7_gram9_left_eq box12271_7_gram9_right_eq box12271_7_gram10_checked box12271_7_gram21_checked

def box12271_7_gram1 : Tree 12 := .split 0 0x0 0 11 (-81314995333214) box12271_7_gram2 box12271_7_gram9
private theorem box12271_7_gram1_checked : box12271_7_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram1_run box12271_7_gram1_left_eq box12271_7_gram1_right_eq box12271_7_gram2_checked box12271_7_gram9_checked

private theorem box12271_7_gram22_run : box12271_7_gram0_right.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram0_right :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram0_right

private def box12271_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram0_right 0 0 0 11 (110723915151579) false).map Grid.toRows)
private def box12271_7_gram22_left : Option (Grid 12) := box12271_7_gram22_leftRows.map Grid.ofRows
private theorem box12271_7_gram22_left_eq : splitChild? row12271Orientation.signs box12271_7_gram0_right 0 0 0 11 (110723915151579) false = box12271_7_gram22_left := by decide +kernel

private def box12271_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram0_right 0 0 0 11 (110723915151579) true).map Grid.toRows)
private def box12271_7_gram22_right : Option (Grid 12) := box12271_7_gram22_rightRows.map Grid.ofRows
private theorem box12271_7_gram22_right_eq : splitChild? row12271Orientation.signs box12271_7_gram0_right 0 0 0 11 (110723915151579) true = box12271_7_gram22_right := by decide +kernel

private theorem box12271_7_gram23_run : box12271_7_gram22_left.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram22_left :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram22_left

private def box12271_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram22_left 0 0 3 11 (-128729686645062) false).map Grid.toRows)
private def box12271_7_gram23_left : Option (Grid 12) := box12271_7_gram23_leftRows.map Grid.ofRows
private theorem box12271_7_gram23_left_eq : splitChild? row12271Orientation.signs box12271_7_gram22_left 0 0 3 11 (-128729686645062) false = box12271_7_gram23_left := by decide +kernel

private def box12271_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram22_left 0 0 3 11 (-128729686645062) true).map Grid.toRows)
private def box12271_7_gram23_right : Option (Grid 12) := box12271_7_gram23_rightRows.map Grid.ofRows
private theorem box12271_7_gram23_right_eq : splitChild? row12271Orientation.signs box12271_7_gram22_left 0 0 3 11 (-128729686645062) true = box12271_7_gram23_right := by decide +kernel

private theorem box12271_7_gram24_run : box12271_7_gram23_left.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram23_left :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram23_left

private def box12271_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram23_left 0 0 0 11 (62714187530381) false).map Grid.toRows)
private def box12271_7_gram24_left : Option (Grid 12) := box12271_7_gram24_leftRows.map Grid.ofRows
private theorem box12271_7_gram24_left_eq : splitChild? row12271Orientation.signs box12271_7_gram23_left 0 0 0 11 (62714187530381) false = box12271_7_gram24_left := by decide +kernel

private def box12271_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram23_left 0 0 0 11 (62714187530381) true).map Grid.toRows)
private def box12271_7_gram24_right : Option (Grid 12) := box12271_7_gram24_rightRows.map Grid.ofRows
private theorem box12271_7_gram24_right_eq : splitChild? row12271Orientation.signs box12271_7_gram23_left 0 0 0 11 (62714187530381) true = box12271_7_gram24_right := by decide +kernel

private theorem box12271_7_gram25_run : box12271_7_gram24_left.bind (run row12271Orientation.signs 0 0x0) = box12271_7_gram24_left :=
  run_from_zero row12271Orientation.signs 0 box12271_7_gram24_left

private def box12271_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram24_left 0 0 3 11 (-167736528519519) false).map Grid.toRows)
private def box12271_7_gram25_left : Option (Grid 12) := box12271_7_gram25_leftRows.map Grid.ofRows
private theorem box12271_7_gram25_left_eq : splitChild? row12271Orientation.signs box12271_7_gram24_left 0 0 3 11 (-167736528519519) false = box12271_7_gram25_left := by decide +kernel

private def box12271_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram24_left 0 0 3 11 (-167736528519519) true).map Grid.toRows)
private def box12271_7_gram25_right : Option (Grid 12) := box12271_7_gram25_rightRows.map Grid.ofRows
private theorem box12271_7_gram25_right_eq : splitChild? row12271Orientation.signs box12271_7_gram24_left 0 0 3 11 (-167736528519519) true = box12271_7_gram25_right := by decide +kernel

private def box12271_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram25_left.bind (run row12271Orientation.signs 3 0x8173a3b787b3))).map Grid.toRows)
private def box12271_7_gram26_run0 : Option (Grid 12) := box12271_7_gram26_run0Rows.map Grid.ofRows
private theorem box12271_7_gram26_run0_eq : (box12271_7_gram25_left.bind (run row12271Orientation.signs 3 0x8173a3b787b3)) = box12271_7_gram26_run0 := by decide +kernel

private theorem box12271_7_gram26_run : box12271_7_gram25_left.bind (run row12271Orientation.signs 3 0x8173a3b787b3) = box12271_7_gram26_run0 :=
  box12271_7_gram26_run0_eq

private def box12271_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram26_run0 0 0 0 11 (38227392777943) false).map Grid.toRows)
private def box12271_7_gram26_left : Option (Grid 12) := box12271_7_gram26_leftRows.map Grid.ofRows
private theorem box12271_7_gram26_left_eq : splitChild? row12271Orientation.signs box12271_7_gram26_run0 0 0 0 11 (38227392777943) false = box12271_7_gram26_left := by decide +kernel

private def box12271_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram26_run0 0 0 0 11 (38227392777943) true).map Grid.toRows)
private def box12271_7_gram26_right : Option (Grid 12) := box12271_7_gram26_rightRows.map Grid.ofRows
private theorem box12271_7_gram26_right_eq : splitChild? row12271Orientation.signs box12271_7_gram26_run0 0 0 0 11 (38227392777943) true = box12271_7_gram26_right := by decide +kernel

private def box12271_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram26_left.bind (run row12271Orientation.signs 24 0xb92121b0b12021b992b6b28591b292b182b021b082b5b285b1a4a18382b081b0b12082b5b28582b0b25050b850b2b130))).map Grid.toRows)
private def box12271_7_gram27_run0 : Option (Grid 12) := box12271_7_gram27_run0Rows.map Grid.ofRows
private theorem box12271_7_gram27_run0_eq : (box12271_7_gram26_left.bind (run row12271Orientation.signs 24 0xb92121b0b12021b992b6b28591b292b182b021b082b5b285b1a4a18382b081b0b12082b5b28582b0b25050b850b2b130)) = box12271_7_gram27_run0 := by decide +kernel

private theorem box12271_7_gram27_run : box12271_7_gram26_left.bind (run row12271Orientation.signs 24 0xb92121b0b12021b992b6b28591b292b182b021b082b5b285b1a4a18382b081b0b12082b5b28582b0b25050b850b2b130) = box12271_7_gram27_run0 :=
  box12271_7_gram27_run0_eq

def box12271_7_gram27 : Tree 12 := .close 24 0xb92121b0b12021b992b6b28591b292b182b021b082b5b285b1a4a18382b081b0b12082b5b28582b0b25050b850b2b130
private theorem box12271_7_gram27_checked : box12271_7_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram27_run (by decide +kernel)

private def box12271_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram26_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_7_gram28_run0 : Option (Grid 12) := box12271_7_gram28_run0Rows.map Grid.ofRows
private theorem box12271_7_gram28_run0_eq : (box12271_7_gram26_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_7_gram28_run0 := by decide +kernel

private theorem box12271_7_gram28_run : box12271_7_gram26_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_7_gram28_run0 :=
  box12271_7_gram28_run0_eq

def box12271_7_gram28 : Tree 12 := .close 1 0xb130
private theorem box12271_7_gram28_checked : box12271_7_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram28_run (by decide +kernel)

def box12271_7_gram26 : Tree 12 := .split 3 0x8173a3b787b3 0 11 (38227392777943) box12271_7_gram27 box12271_7_gram28
private theorem box12271_7_gram26_checked : box12271_7_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram26_run box12271_7_gram26_left_eq box12271_7_gram26_right_eq box12271_7_gram27_checked box12271_7_gram28_checked

private def box12271_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram25_right.bind (run row12271Orientation.signs 5 0x9785a0b3875353b8a3b7))).map Grid.toRows)
private def box12271_7_gram29_run0 : Option (Grid 12) := box12271_7_gram29_run0Rows.map Grid.ofRows
private theorem box12271_7_gram29_run0_eq : (box12271_7_gram25_right.bind (run row12271Orientation.signs 5 0x9785a0b3875353b8a3b7)) = box12271_7_gram29_run0 := by decide +kernel

private theorem box12271_7_gram29_run : box12271_7_gram25_right.bind (run row12271Orientation.signs 5 0x9785a0b3875353b8a3b7) = box12271_7_gram29_run0 :=
  box12271_7_gram29_run0_eq

private def box12271_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram29_run0 0 0 0 11 (38709323719782) false).map Grid.toRows)
private def box12271_7_gram29_left : Option (Grid 12) := box12271_7_gram29_leftRows.map Grid.ofRows
private theorem box12271_7_gram29_left_eq : splitChild? row12271Orientation.signs box12271_7_gram29_run0 0 0 0 11 (38709323719782) false = box12271_7_gram29_left := by decide +kernel

private def box12271_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram29_run0 0 0 0 11 (38709323719782) true).map Grid.toRows)
private def box12271_7_gram29_right : Option (Grid 12) := box12271_7_gram29_rightRows.map Grid.ofRows
private theorem box12271_7_gram29_right_eq : splitChild? row12271Orientation.signs box12271_7_gram29_run0 0 0 0 11 (38709323719782) true = box12271_7_gram29_right := by decide +kernel

private def box12271_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram29_left.bind (run row12271Orientation.signs 32 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b682b5b285a194a18391b260b2903182b081b02130b120321032b892b682b5b28591b282b021b0b12092b682b5b28582b082b5b28582b0b250512050b850b2b130))).map Grid.toRows)
private def box12271_7_gram30_run0 : Option (Grid 12) := box12271_7_gram30_run0Rows.map Grid.ofRows
private theorem box12271_7_gram30_run0_eq : (box12271_7_gram29_left.bind (run row12271Orientation.signs 32 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b682b5b285a194a18391b260b2903182b081b02130b120321032b892b682b5b28591b282b021b0b12092b682b5b28582b082b5b28582b0b250512050b850b2b130)) = box12271_7_gram30_run0 := by decide +kernel

private def box12271_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram30_run0.bind (run row12271Orientation.signs 32 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b6))).map Grid.toRows)
private def box12271_7_gram30_run32 : Option (Grid 12) := box12271_7_gram30_run32Rows.map Grid.ofRows
private theorem box12271_7_gram30_run32_eq : (box12271_7_gram30_run0.bind (run row12271Orientation.signs 32 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b6)) = box12271_7_gram30_run32 := by decide +kernel

private def box12271_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram30_run32.bind (run row12271Orientation.signs 3 0xa06363b260b2))).map Grid.toRows)
private def box12271_7_gram30_run64 : Option (Grid 12) := box12271_7_gram30_run64Rows.map Grid.ofRows
private theorem box12271_7_gram30_run64_eq : (box12271_7_gram30_run32.bind (run row12271Orientation.signs 3 0xa06363b260b2)) = box12271_7_gram30_run64 := by decide +kernel

private theorem box12271_7_gram30_run : box12271_7_gram29_left.bind (run row12271Orientation.signs 67 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b682b5b285a194a18391b260b2903182b081b02130b120321032b892b682b5b28591b282b021b0b12092b682b5b28582b082b5b28582b0b250512050b850b2b130) = box12271_7_gram30_run64 :=
  run_from_eq row12271Orientation.signs 32 35 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b682b5b285a194a18391b260b2903182b081b02130b120321032b892b682b5b28591b282b021b0b12092b682b5b28582b082b5b28582b0b250512050b850b2b130 box12271_7_gram30_run0_eq (run_from_eq row12271Orientation.signs 32 3 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b6 box12271_7_gram30_run32_eq (box12271_7_gram30_run64_eq))

def box12271_7_gram30 : Tree 12 := .close 67 0xa06363b260b2a0b1b671b190b98090b6b196b28591a4a194a983a183815393b291b260b2513292b190b1a941903181b061b09380613021306320b120321032b893b792b690b682b5b285a194a18391b260b2903182b081b02130b120321032b892b682b5b28591b282b021b0b12092b682b5b28582b082b5b28582b0b250512050b850b2b130
private theorem box12271_7_gram30_checked : box12271_7_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram30_run (by decide +kernel)

private def box12271_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram29_right.bind (run row12271Orientation.signs 3 0x90b850b8b130))).map Grid.toRows)
private def box12271_7_gram31_run0 : Option (Grid 12) := box12271_7_gram31_run0Rows.map Grid.ofRows
private theorem box12271_7_gram31_run0_eq : (box12271_7_gram29_right.bind (run row12271Orientation.signs 3 0x90b850b8b130)) = box12271_7_gram31_run0 := by decide +kernel

private theorem box12271_7_gram31_run : box12271_7_gram29_right.bind (run row12271Orientation.signs 3 0x90b850b8b130) = box12271_7_gram31_run0 :=
  box12271_7_gram31_run0_eq

private def box12271_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram31_run0 0 0 3 11 (-148233107582291) false).map Grid.toRows)
private def box12271_7_gram31_left : Option (Grid 12) := box12271_7_gram31_leftRows.map Grid.ofRows
private theorem box12271_7_gram31_left_eq : splitChild? row12271Orientation.signs box12271_7_gram31_run0 0 0 3 11 (-148233107582291) false = box12271_7_gram31_left := by decide +kernel

private def box12271_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram31_run0 0 0 3 11 (-148233107582291) true).map Grid.toRows)
private def box12271_7_gram31_right : Option (Grid 12) := box12271_7_gram31_rightRows.map Grid.ofRows
private theorem box12271_7_gram31_right_eq : splitChild? row12271Orientation.signs box12271_7_gram31_run0 0 0 3 11 (-148233107582291) true = box12271_7_gram31_right := by decide +kernel

private def box12271_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram31_left.bind (run row12271Orientation.signs 32 0xb09660b2605290b1b251904191b051b021b0b296b1a491a4a183507390b2905292b140a1b25181b051b021b0512075b850b8b1a491a4a0b3a183a08370838073817053b8a8b7a3b787b370b3b130))).map Grid.toRows)
private def box12271_7_gram32_run0 : Option (Grid 12) := box12271_7_gram32_run0Rows.map Grid.ofRows
private theorem box12271_7_gram32_run0_eq : (box12271_7_gram31_left.bind (run row12271Orientation.signs 32 0xb09660b2605290b1b251904191b051b021b0b296b1a491a4a183507390b2905292b140a1b25181b051b021b0512075b850b8b1a491a4a0b3a183a08370838073817053b8a8b7a3b787b370b3b130)) = box12271_7_gram32_run0 := by decide +kernel

private def box12271_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram32_run0.bind (run row12271Orientation.signs 7 0xb09660b2605290b1b251904191b0))).map Grid.toRows)
private def box12271_7_gram32_run32 : Option (Grid 12) := box12271_7_gram32_run32Rows.map Grid.ofRows
private theorem box12271_7_gram32_run32_eq : (box12271_7_gram32_run0.bind (run row12271Orientation.signs 7 0xb09660b2605290b1b251904191b0)) = box12271_7_gram32_run32 := by decide +kernel

private theorem box12271_7_gram32_run : box12271_7_gram31_left.bind (run row12271Orientation.signs 39 0xb09660b2605290b1b251904191b051b021b0b296b1a491a4a183507390b2905292b140a1b25181b051b021b0512075b850b8b1a491a4a0b3a183a08370838073817053b8a8b7a3b787b370b3b130) = box12271_7_gram32_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0xb09660b2605290b1b251904191b051b021b0b296b1a491a4a183507390b2905292b140a1b25181b051b021b0512075b850b8b1a491a4a0b3a183a08370838073817053b8a8b7a3b787b370b3b130 box12271_7_gram32_run0_eq (box12271_7_gram32_run32_eq)

def box12271_7_gram32 : Tree 12 := .close 39 0xb09660b2605290b1b251904191b051b021b0b296b1a491a4a183507390b2905292b140a1b25181b051b021b0512075b850b8b1a491a4a0b3a183a08370838073817053b8a8b7a3b787b370b3b130
private theorem box12271_7_gram32_checked : box12271_7_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram32_run (by decide +kernel)

private def box12271_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram31_right.bind (run row12271Orientation.signs 21 0xa194a98391b0931090b66052903191a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_7_gram33_run0 : Option (Grid 12) := box12271_7_gram33_run0Rows.map Grid.ofRows
private theorem box12271_7_gram33_run0_eq : (box12271_7_gram31_right.bind (run row12271Orientation.signs 21 0xa194a98391b0931090b66052903191a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3)) = box12271_7_gram33_run0 := by decide +kernel

private theorem box12271_7_gram33_run : box12271_7_gram31_right.bind (run row12271Orientation.signs 21 0xa194a98391b0931090b66052903191a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3) = box12271_7_gram33_run0 :=
  box12271_7_gram33_run0_eq

def box12271_7_gram33 : Tree 12 := .close 21 0xa194a98391b0931090b66052903191a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3
private theorem box12271_7_gram33_checked : box12271_7_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram33_run (by decide +kernel)

def box12271_7_gram31 : Tree 12 := .split 3 0x90b850b8b130 3 11 (-148233107582291) box12271_7_gram32 box12271_7_gram33
private theorem box12271_7_gram31_checked : box12271_7_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram31_run box12271_7_gram31_left_eq box12271_7_gram31_right_eq box12271_7_gram32_checked box12271_7_gram33_checked

def box12271_7_gram29 : Tree 12 := .split 5 0x9785a0b3875353b8a3b7 0 11 (38709323719782) box12271_7_gram30 box12271_7_gram31
private theorem box12271_7_gram29_checked : box12271_7_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram29_run box12271_7_gram29_left_eq box12271_7_gram29_right_eq box12271_7_gram30_checked box12271_7_gram31_checked

def box12271_7_gram25 : Tree 12 := .split 0 0x0 3 11 (-167736528519519) box12271_7_gram26 box12271_7_gram29
private theorem box12271_7_gram25_checked : box12271_7_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram25_run box12271_7_gram25_left_eq box12271_7_gram25_right_eq box12271_7_gram26_checked box12271_7_gram29_checked

private def box12271_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram24_right.bind (run row12271Orientation.signs 6 0xb28582b5b28582b5b210b130))).map Grid.toRows)
private def box12271_7_gram34_run0 : Option (Grid 12) := box12271_7_gram34_run0Rows.map Grid.ofRows
private theorem box12271_7_gram34_run0_eq : (box12271_7_gram24_right.bind (run row12271Orientation.signs 6 0xb28582b5b28582b5b210b130)) = box12271_7_gram34_run0 := by decide +kernel

private theorem box12271_7_gram34_run : box12271_7_gram24_right.bind (run row12271Orientation.signs 6 0xb28582b5b28582b5b210b130) = box12271_7_gram34_run0 :=
  box12271_7_gram34_run0_eq

private def box12271_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram34_run0 0 0 3 11 (-154743177029578) false).map Grid.toRows)
private def box12271_7_gram34_left : Option (Grid 12) := box12271_7_gram34_leftRows.map Grid.ofRows
private theorem box12271_7_gram34_left_eq : splitChild? row12271Orientation.signs box12271_7_gram34_run0 0 0 3 11 (-154743177029578) false = box12271_7_gram34_left := by decide +kernel

private def box12271_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram34_run0 0 0 3 11 (-154743177029578) true).map Grid.toRows)
private def box12271_7_gram34_right : Option (Grid 12) := box12271_7_gram34_rightRows.map Grid.ofRows
private theorem box12271_7_gram34_right_eq : splitChild? row12271Orientation.signs box12271_7_gram34_run0 0 0 3 11 (-154743177029578) true = box12271_7_gram34_right := by decide +kernel

private def box12271_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram34_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_7_gram35_run0 : Option (Grid 12) := box12271_7_gram35_run0Rows.map Grid.ofRows
private theorem box12271_7_gram35_run0_eq : (box12271_7_gram34_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_7_gram35_run0 := by decide +kernel

private theorem box12271_7_gram35_run : box12271_7_gram34_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_7_gram35_run0 :=
  box12271_7_gram35_run0_eq

def box12271_7_gram35 : Tree 12 := .close 1 0xb130
private theorem box12271_7_gram35_checked : box12271_7_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram35_run (by decide +kernel)

private def box12271_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram34_right.bind (run row12271Orientation.signs 32 0xb190b120b910b21021b991a4a194a9b393b092b091b0b980b29692b190b1903191b021b0b1a491a4a9b3a1839031817090b8a8b793b7978591a4a9b3a183708380738753817093b853b8a3b793b787b370b3))).map Grid.toRows)
private def box12271_7_gram36_run0 : Option (Grid 12) := box12271_7_gram36_run0Rows.map Grid.ofRows
private theorem box12271_7_gram36_run0_eq : (box12271_7_gram34_right.bind (run row12271Orientation.signs 32 0xb190b120b910b21021b991a4a194a9b393b092b091b0b980b29692b190b1903191b021b0b1a491a4a9b3a1839031817090b8a8b793b7978591a4a9b3a183708380738753817093b853b8a3b793b787b370b3)) = box12271_7_gram36_run0 := by decide +kernel

private def box12271_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram36_run0.bind (run row12271Orientation.signs 9 0xb190b120b910b21021b991a4a194a9b393b0))).map Grid.toRows)
private def box12271_7_gram36_run32 : Option (Grid 12) := box12271_7_gram36_run32Rows.map Grid.ofRows
private theorem box12271_7_gram36_run32_eq : (box12271_7_gram36_run0.bind (run row12271Orientation.signs 9 0xb190b120b910b21021b991a4a194a9b393b0)) = box12271_7_gram36_run32 := by decide +kernel

private theorem box12271_7_gram36_run : box12271_7_gram34_right.bind (run row12271Orientation.signs 41 0xb190b120b910b21021b991a4a194a9b393b092b091b0b980b29692b190b1903191b021b0b1a491a4a9b3a1839031817090b8a8b793b7978591a4a9b3a183708380738753817093b853b8a3b793b787b370b3) = box12271_7_gram36_run32 :=
  run_from_eq row12271Orientation.signs 32 9 0xb190b120b910b21021b991a4a194a9b393b092b091b0b980b29692b190b1903191b021b0b1a491a4a9b3a1839031817090b8a8b793b7978591a4a9b3a183708380738753817093b853b8a3b793b787b370b3 box12271_7_gram36_run0_eq (box12271_7_gram36_run32_eq)

def box12271_7_gram36 : Tree 12 := .close 41 0xb190b120b910b21021b991a4a194a9b393b092b091b0b980b29692b190b1903191b021b0b1a491a4a9b3a1839031817090b8a8b793b7978591a4a9b3a183708380738753817093b853b8a3b793b787b370b3
private theorem box12271_7_gram36_checked : box12271_7_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram36_run (by decide +kernel)

def box12271_7_gram34 : Tree 12 := .split 6 0xb28582b5b28582b5b210b130 3 11 (-154743177029578) box12271_7_gram35 box12271_7_gram36
private theorem box12271_7_gram34_checked : box12271_7_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram34_run box12271_7_gram34_left_eq box12271_7_gram34_right_eq box12271_7_gram35_checked box12271_7_gram36_checked

def box12271_7_gram24 : Tree 12 := .split 0 0x0 0 11 (62714187530381) box12271_7_gram25 box12271_7_gram34
private theorem box12271_7_gram24_checked : box12271_7_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram24_run box12271_7_gram24_left_eq box12271_7_gram24_right_eq box12271_7_gram25_checked box12271_7_gram34_checked

private def box12271_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram23_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7))).map Grid.toRows)
private def box12271_7_gram37_run0 : Option (Grid 12) := box12271_7_gram37_run0Rows.map Grid.ofRows
private theorem box12271_7_gram37_run0_eq : (box12271_7_gram23_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7)) = box12271_7_gram37_run0 := by decide +kernel

private theorem box12271_7_gram37_run : box12271_7_gram23_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7) = box12271_7_gram37_run0 :=
  box12271_7_gram37_run0_eq

private def box12271_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram37_run0 0 0 0 11 (62714187530381) false).map Grid.toRows)
private def box12271_7_gram37_left : Option (Grid 12) := box12271_7_gram37_leftRows.map Grid.ofRows
private theorem box12271_7_gram37_left_eq : splitChild? row12271Orientation.signs box12271_7_gram37_run0 0 0 0 11 (62714187530381) false = box12271_7_gram37_left := by decide +kernel

private def box12271_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram37_run0 0 0 0 11 (62714187530381) true).map Grid.toRows)
private def box12271_7_gram37_right : Option (Grid 12) := box12271_7_gram37_rightRows.map Grid.ofRows
private theorem box12271_7_gram37_right_eq : splitChild? row12271Orientation.signs box12271_7_gram37_run0 0 0 0 11 (62714187530381) true = box12271_7_gram37_right := by decide +kernel

private def box12271_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram37_left.bind (run row12271Orientation.signs 2 0x605250b8))).map Grid.toRows)
private def box12271_7_gram38_run0 : Option (Grid 12) := box12271_7_gram38_run0Rows.map Grid.ofRows
private theorem box12271_7_gram38_run0_eq : (box12271_7_gram37_left.bind (run row12271Orientation.signs 2 0x605250b8)) = box12271_7_gram38_run0 := by decide +kernel

private theorem box12271_7_gram38_run : box12271_7_gram37_left.bind (run row12271Orientation.signs 2 0x605250b8) = box12271_7_gram38_run0 :=
  box12271_7_gram38_run0_eq

private def box12271_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram38_run0 0 0 3 11 (-89722844770605) false).map Grid.toRows)
private def box12271_7_gram38_left : Option (Grid 12) := box12271_7_gram38_leftRows.map Grid.ofRows
private theorem box12271_7_gram38_left_eq : splitChild? row12271Orientation.signs box12271_7_gram38_run0 0 0 3 11 (-89722844770605) false = box12271_7_gram38_left := by decide +kernel

private def box12271_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram38_run0 0 0 3 11 (-89722844770605) true).map Grid.toRows)
private def box12271_7_gram38_right : Option (Grid 12) := box12271_7_gram38_rightRows.map Grid.ofRows
private theorem box12271_7_gram38_right_eq : splitChild? row12271Orientation.signs box12271_7_gram38_run0 0 0 3 11 (-89722844770605) true = box12271_7_gram38_right := by decide +kernel

private def box12271_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram38_left.bind (run row12271Orientation.signs 32 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b0326061302130632061203210605232602130321065a7a6b360522130321063b865a7a6b386b03260213063b8605286b0326065a7a9b3a5b3605253b8a3b765a7a6b3a5b3))).map Grid.toRows)
private def box12271_7_gram39_run0 : Option (Grid 12) := box12271_7_gram39_run0Rows.map Grid.ofRows
private theorem box12271_7_gram39_run0_eq : (box12271_7_gram38_left.bind (run row12271Orientation.signs 32 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b0326061302130632061203210605232602130321065a7a6b360522130321063b865a7a6b386b03260213063b8605286b0326065a7a9b3a5b3605253b8a3b765a7a6b3a5b3)) = box12271_7_gram39_run0 := by decide +kernel

private def box12271_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram39_run0.bind (run row12271Orientation.signs 31 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b032606130))).map Grid.toRows)
private def box12271_7_gram39_run32 : Option (Grid 12) := box12271_7_gram39_run32Rows.map Grid.ofRows
private theorem box12271_7_gram39_run32_eq : (box12271_7_gram39_run0.bind (run row12271Orientation.signs 31 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b032606130)) = box12271_7_gram39_run32 := by decide +kernel

private theorem box12271_7_gram39_run : box12271_7_gram38_left.bind (run row12271Orientation.signs 63 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b0326061302130632061203210605232602130321065a7a6b360522130321063b865a7a6b386b03260213063b8605286b0326065a7a9b3a5b3605253b8a3b765a7a6b3a5b3) = box12271_7_gram39_run32 :=
  run_from_eq row12271Orientation.signs 32 31 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b0326061302130632061203210605232602130321065a7a6b360522130321063b865a7a6b386b03260213063b8605286b0326065a7a9b3a5b3605253b8a3b765a7a6b3a5b3 box12271_7_gram39_run0_eq (box12271_7_gram39_run32_eq)

def box12271_7_gram39 : Tree 12 := .close 63 0xb921b280213032a892b69286b17682b5b28591a482a3b183a183a273b263a26381637253635263206120321065a7a276a6b365737253726186b0326061302130632061203210605232602130321065a7a6b360522130321063b865a7a6b386b03260213063b8605286b0326065a7a9b3a5b3605253b8a3b765a7a6b3a5b3
private theorem box12271_7_gram39_checked : box12271_7_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram39_run (by decide +kernel)

private def box12271_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram38_right.bind (run row12271Orientation.signs 3 0xb63063b863b7))).map Grid.toRows)
private def box12271_7_gram40_run0 : Option (Grid 12) := box12271_7_gram40_run0Rows.map Grid.ofRows
private theorem box12271_7_gram40_run0_eq : (box12271_7_gram38_right.bind (run row12271Orientation.signs 3 0xb63063b863b7)) = box12271_7_gram40_run0 := by decide +kernel

private theorem box12271_7_gram40_run : box12271_7_gram38_right.bind (run row12271Orientation.signs 3 0xb63063b863b7) = box12271_7_gram40_run0 :=
  box12271_7_gram40_run0_eq

def box12271_7_gram40 : Tree 12 := .close 3 0xb63063b863b7
private theorem box12271_7_gram40_checked : box12271_7_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram40_run (by decide +kernel)

def box12271_7_gram38 : Tree 12 := .split 2 0x605250b8 3 11 (-89722844770605) box12271_7_gram39 box12271_7_gram40
private theorem box12271_7_gram38_checked : box12271_7_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram38_run box12271_7_gram38_left_eq box12271_7_gram38_right_eq box12271_7_gram39_checked box12271_7_gram40_checked

private def box12271_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram37_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_7_gram41_run0 : Option (Grid 12) := box12271_7_gram41_run0Rows.map Grid.ofRows
private theorem box12271_7_gram41_run0_eq : (box12271_7_gram37_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_7_gram41_run0 := by decide +kernel

private theorem box12271_7_gram41_run : box12271_7_gram37_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_7_gram41_run0 :=
  box12271_7_gram41_run0_eq

private def box12271_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram41_run0 0 0 3 11 (-89722844770605) false).map Grid.toRows)
private def box12271_7_gram41_left : Option (Grid 12) := box12271_7_gram41_leftRows.map Grid.ofRows
private theorem box12271_7_gram41_left_eq : splitChild? row12271Orientation.signs box12271_7_gram41_run0 0 0 3 11 (-89722844770605) false = box12271_7_gram41_left := by decide +kernel

private def box12271_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram41_run0 0 0 3 11 (-89722844770605) true).map Grid.toRows)
private def box12271_7_gram41_right : Option (Grid 12) := box12271_7_gram41_rightRows.map Grid.ofRows
private theorem box12271_7_gram41_right_eq : splitChild? row12271Orientation.signs box12271_7_gram41_run0 0 0 3 11 (-89722844770605) true = box12271_7_gram41_right := by decide +kernel

private def box12271_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram41_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_7_gram42_run0 : Option (Grid 12) := box12271_7_gram42_run0Rows.map Grid.ofRows
private theorem box12271_7_gram42_run0_eq : (box12271_7_gram41_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3)) = box12271_7_gram42_run0 := by decide +kernel

private theorem box12271_7_gram42_run : box12271_7_gram41_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3) = box12271_7_gram42_run0 :=
  box12271_7_gram42_run0_eq

private def box12271_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram42_run0 0 0 0 11 (86719051340980) false).map Grid.toRows)
private def box12271_7_gram42_left : Option (Grid 12) := box12271_7_gram42_leftRows.map Grid.ofRows
private theorem box12271_7_gram42_left_eq : splitChild? row12271Orientation.signs box12271_7_gram42_run0 0 0 0 11 (86719051340980) false = box12271_7_gram42_left := by decide +kernel

private def box12271_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram42_run0 0 0 0 11 (86719051340980) true).map Grid.toRows)
private def box12271_7_gram42_right : Option (Grid 12) := box12271_7_gram42_rightRows.map Grid.ofRows
private theorem box12271_7_gram42_right_eq : splitChild? row12271Orientation.signs box12271_7_gram42_run0 0 0 0 11 (86719051340980) true = box12271_7_gram42_right := by decide +kernel

private def box12271_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram42_left.bind (run row12271Orientation.signs 32 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b37253605232602130632065a7a6b3605232606320321065a7a6b360527261213063206120321065a7a6b32130632032102130326060525120321050b821b0b130))).map Grid.toRows)
private def box12271_7_gram43_run0 : Option (Grid 12) := box12271_7_gram43_run0Rows.map Grid.ofRows
private theorem box12271_7_gram43_run0_eq : (box12271_7_gram42_left.bind (run row12271Orientation.signs 32 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b37253605232602130632065a7a6b3605232606320321065a7a6b360527261213063206120321065a7a6b32130632032102130326060525120321050b821b0b130)) = box12271_7_gram43_run0 := by decide +kernel

private def box12271_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram43_run0.bind (run row12271Orientation.signs 32 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b3))).map Grid.toRows)
private def box12271_7_gram43_run32 : Option (Grid 12) := box12271_7_gram43_run32Rows.map Grid.ofRows
private theorem box12271_7_gram43_run32_eq : (box12271_7_gram43_run0.bind (run row12271Orientation.signs 32 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b3)) = box12271_7_gram43_run32 := by decide +kernel

private def box12271_7_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram43_run32.bind (run row12271Orientation.signs 6 0x219881b792b691b671b6b196))).map Grid.toRows)
private def box12271_7_gram43_run64 : Option (Grid 12) := box12271_7_gram43_run64Rows.map Grid.ofRows
private theorem box12271_7_gram43_run64_eq : (box12271_7_gram43_run32.bind (run row12271Orientation.signs 6 0x219881b792b691b671b6b196)) = box12271_7_gram43_run64 := by decide +kernel

private theorem box12271_7_gram43_run : box12271_7_gram42_left.bind (run row12271Orientation.signs 70 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b37253605232602130632065a7a6b3605232606320321065a7a6b360527261213063206120321065a7a6b32130632032102130326060525120321050b821b0b130) = box12271_7_gram43_run64 :=
  run_from_eq row12271Orientation.signs 32 38 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b37253605232602130632065a7a6b3605232606320321065a7a6b360527261213063206120321065a7a6b32130632032102130326060525120321050b821b0b130 box12271_7_gram43_run0_eq (run_from_eq row12271Orientation.signs 32 6 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b3 box12271_7_gram43_run32_eq (box12271_7_gram43_run64_eq))

def box12271_7_gram43 : Tree 12 := .close 70 0x219881b792b691b671b6b19682b591a482a3a183a273b26391638163b25372536153635261b021306320b120321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b37253605232602130632065a7a6b3605232606320321065a7a6b360527261213063206120321065a7a6b32130632032102130326060525120321050b821b0b130
private theorem box12271_7_gram43_checked : box12271_7_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram43_run (by decide +kernel)

private def box12271_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram42_right.bind (run row12271Orientation.signs 27 0xa532a2b1b2a1a231a2b0b1a0a210a194a0b1a03191b0a19490b1903191b0903191a4a15351b05120321090b850b8a0b321b0b130b120))).map Grid.toRows)
private def box12271_7_gram44_run0 : Option (Grid 12) := box12271_7_gram44_run0Rows.map Grid.ofRows
private theorem box12271_7_gram44_run0_eq : (box12271_7_gram42_right.bind (run row12271Orientation.signs 27 0xa532a2b1b2a1a231a2b0b1a0a210a194a0b1a03191b0a19490b1903191b0903191a4a15351b05120321090b850b8a0b321b0b130b120)) = box12271_7_gram44_run0 := by decide +kernel

private theorem box12271_7_gram44_run : box12271_7_gram42_right.bind (run row12271Orientation.signs 27 0xa532a2b1b2a1a231a2b0b1a0a210a194a0b1a03191b0a19490b1903191b0903191a4a15351b05120321090b850b8a0b321b0b130b120) = box12271_7_gram44_run0 :=
  box12271_7_gram44_run0_eq

def box12271_7_gram44 : Tree 12 := .close 27 0xa532a2b1b2a1a231a2b0b1a0a210a194a0b1a03191b0a19490b1903191b0903191a4a15351b05120321090b850b8a0b321b0b130b120
private theorem box12271_7_gram44_checked : box12271_7_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram44_run (by decide +kernel)

def box12271_7_gram42 : Tree 12 := .split 6 0x65a7a9b3a5b353b8a3b7a6b3 0 11 (86719051340980) box12271_7_gram43 box12271_7_gram44
private theorem box12271_7_gram42_checked : box12271_7_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram42_run box12271_7_gram42_left_eq box12271_7_gram42_right_eq box12271_7_gram43_checked box12271_7_gram44_checked

private def box12271_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram41_right.bind (run row12271Orientation.signs 15 0x312032a8a3b7a286a2b582b5a6b3b6738673b26363b8b39893b763b787b3))).map Grid.toRows)
private def box12271_7_gram45_run0 : Option (Grid 12) := box12271_7_gram45_run0Rows.map Grid.ofRows
private theorem box12271_7_gram45_run0_eq : (box12271_7_gram41_right.bind (run row12271Orientation.signs 15 0x312032a8a3b7a286a2b582b5a6b3b6738673b26363b8b39893b763b787b3)) = box12271_7_gram45_run0 := by decide +kernel

private theorem box12271_7_gram45_run : box12271_7_gram41_right.bind (run row12271Orientation.signs 15 0x312032a8a3b7a286a2b582b5a6b3b6738673b26363b8b39893b763b787b3) = box12271_7_gram45_run0 :=
  box12271_7_gram45_run0_eq

def box12271_7_gram45 : Tree 12 := .close 15 0x312032a8a3b7a286a2b582b5a6b3b6738673b26363b8b39893b763b787b3
private theorem box12271_7_gram45_checked : box12271_7_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram45_run (by decide +kernel)

def box12271_7_gram41 : Tree 12 := .split 1 0xb120 3 11 (-89722844770605) box12271_7_gram42 box12271_7_gram45
private theorem box12271_7_gram41_checked : box12271_7_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram41_run box12271_7_gram41_left_eq box12271_7_gram41_right_eq box12271_7_gram42_checked box12271_7_gram45_checked

def box12271_7_gram37 : Tree 12 := .split 5 0x657393b863b893b763b7 0 11 (62714187530381) box12271_7_gram38 box12271_7_gram41
private theorem box12271_7_gram37_checked : box12271_7_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram37_run box12271_7_gram37_left_eq box12271_7_gram37_right_eq box12271_7_gram38_checked box12271_7_gram41_checked

def box12271_7_gram23 : Tree 12 := .split 0 0x0 3 11 (-128729686645062) box12271_7_gram24 box12271_7_gram37
private theorem box12271_7_gram23_checked : box12271_7_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram23_run box12271_7_gram23_left_eq box12271_7_gram23_right_eq box12271_7_gram24_checked box12271_7_gram37_checked

private def box12271_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram22_right.bind (run row12271Orientation.signs 3 0x90b887b0b120))).map Grid.toRows)
private def box12271_7_gram46_run0 : Option (Grid 12) := box12271_7_gram46_run0Rows.map Grid.ofRows
private theorem box12271_7_gram46_run0_eq : (box12271_7_gram22_right.bind (run row12271Orientation.signs 3 0x90b887b0b120)) = box12271_7_gram46_run0 := by decide +kernel

private theorem box12271_7_gram46_run : box12271_7_gram22_right.bind (run row12271Orientation.signs 3 0x90b887b0b120) = box12271_7_gram46_run0 :=
  box12271_7_gram46_run0_eq

private def box12271_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram46_run0 0 0 0 11 (158733642772777) false).map Grid.toRows)
private def box12271_7_gram46_left : Option (Grid 12) := box12271_7_gram46_leftRows.map Grid.ofRows
private theorem box12271_7_gram46_left_eq : splitChild? row12271Orientation.signs box12271_7_gram46_run0 0 0 0 11 (158733642772777) false = box12271_7_gram46_left := by decide +kernel

private def box12271_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram46_run0 0 0 0 11 (158733642772777) true).map Grid.toRows)
private def box12271_7_gram46_right : Option (Grid 12) := box12271_7_gram46_rightRows.map Grid.ofRows
private theorem box12271_7_gram46_right_eq : splitChild? row12271Orientation.signs box12271_7_gram46_run0 0 0 0 11 (158733642772777) true = box12271_7_gram46_right := by decide +kernel

private def box12271_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram46_left.bind (run row12271Orientation.signs 14 0x91a4a1839183817070b9a9839783321093b8a3b793b721b0b130b310))).map Grid.toRows)
private def box12271_7_gram47_run0 : Option (Grid 12) := box12271_7_gram47_run0Rows.map Grid.ofRows
private theorem box12271_7_gram47_run0_eq : (box12271_7_gram46_left.bind (run row12271Orientation.signs 14 0x91a4a1839183817070b9a9839783321093b8a3b793b721b0b130b310)) = box12271_7_gram47_run0 := by decide +kernel

private theorem box12271_7_gram47_run : box12271_7_gram46_left.bind (run row12271Orientation.signs 14 0x91a4a1839183817070b9a9839783321093b8a3b793b721b0b130b310) = box12271_7_gram47_run0 :=
  box12271_7_gram47_run0_eq

private def box12271_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram47_run0 0 0 3 11 (-87896580899328) false).map Grid.toRows)
private def box12271_7_gram47_left : Option (Grid 12) := box12271_7_gram47_leftRows.map Grid.ofRows
private theorem box12271_7_gram47_left_eq : splitChild? row12271Orientation.signs box12271_7_gram47_run0 0 0 3 11 (-87896580899328) false = box12271_7_gram47_left := by decide +kernel

private def box12271_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_7_gram47_run0 0 0 3 11 (-87896580899328) true).map Grid.toRows)
private def box12271_7_gram47_right : Option (Grid 12) := box12271_7_gram47_rightRows.map Grid.ofRows
private theorem box12271_7_gram47_right_eq : splitChild? row12271Orientation.signs box12271_7_gram47_run0 0 0 3 11 (-87896580899328) true = box12271_7_gram47_right := by decide +kernel

private def box12271_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram47_left.bind (run row12271Orientation.signs 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a5b3b230b130))).map Grid.toRows)
private def box12271_7_gram48_run0 : Option (Grid 12) := box12271_7_gram48_run0Rows.map Grid.ofRows
private theorem box12271_7_gram48_run0_eq : (box12271_7_gram47_left.bind (run row12271Orientation.signs 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a5b3b230b130)) = box12271_7_gram48_run0 := by decide +kernel

private theorem box12271_7_gram48_run : box12271_7_gram47_left.bind (run row12271Orientation.signs 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a5b3b230b130) = box12271_7_gram48_run0 :=
  box12271_7_gram48_run0_eq

def box12271_7_gram48 : Tree 12 := .close 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a5b3b230b130
private theorem box12271_7_gram48_checked : box12271_7_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_7_gram48_run (by decide +kernel)

private def box12271_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram47_right.bind (run row12271Orientation.signs 9 0x70919031913097b893b791a4a9b387b39031))).map Grid.toRows)
private def box12271_7_gram49_run0 : Option (Grid 12) := box12271_7_gram49_run0Rows.map Grid.ofRows
private theorem box12271_7_gram49_run0_eq : (box12271_7_gram47_right.bind (run row12271Orientation.signs 9 0x70919031913097b893b791a4a9b387b39031)) = box12271_7_gram49_run0 := by decide +kernel

private theorem box12271_7_gram49_run : box12271_7_gram47_right.bind (run row12271Orientation.signs 9 0x70919031913097b893b791a4a9b387b39031) = box12271_7_gram49_run0 :=
  box12271_7_gram49_run0_eq

def box12271_7_gram49 : Tree 12 := .close 9 0x70919031913097b893b791a4a9b387b39031
private theorem box12271_7_gram49_checked : box12271_7_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram49_run (by decide +kernel)

def box12271_7_gram47 : Tree 12 := .split 14 0x91a4a1839183817070b9a9839783321093b8a3b793b721b0b130b310 3 11 (-87896580899328) box12271_7_gram48 box12271_7_gram49
private theorem box12271_7_gram47_checked : box12271_7_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box12271_7_gram47_run box12271_7_gram47_left_eq box12271_7_gram47_right_eq box12271_7_gram48_checked box12271_7_gram49_checked

private def box12271_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_7_gram46_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_7_gram50_run0 : Option (Grid 12) := box12271_7_gram50_run0Rows.map Grid.ofRows
private theorem box12271_7_gram50_run0_eq : (box12271_7_gram46_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_7_gram50_run0 := by decide +kernel

private theorem box12271_7_gram50_run : box12271_7_gram46_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_7_gram50_run0 :=
  box12271_7_gram50_run0_eq

def box12271_7_gram50 : Tree 12 := .close 1 0xb130
private theorem box12271_7_gram50_checked : box12271_7_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box12271_7_gram50_run (by decide +kernel)

def box12271_7_gram46 : Tree 12 := .split 3 0x90b887b0b120 0 11 (158733642772777) box12271_7_gram47 box12271_7_gram50
private theorem box12271_7_gram46_checked : box12271_7_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram46_run box12271_7_gram46_left_eq box12271_7_gram46_right_eq box12271_7_gram47_checked box12271_7_gram50_checked

def box12271_7_gram22 : Tree 12 := .split 0 0x0 0 11 (110723915151579) box12271_7_gram23 box12271_7_gram46
private theorem box12271_7_gram22_checked : box12271_7_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_7_gram22_run box12271_7_gram22_left_eq box12271_7_gram22_right_eq box12271_7_gram23_checked box12271_7_gram46_checked

def box12271_7_gram0 : Tree 12 := .split 12 0xb2852130321082b5b2852130321082b5b285b3a882b5b285 0 11 (14704459909183) box12271_7_gram1 box12271_7_gram22
private theorem box12271_7_gram0_checked : box12271_7_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_7_start = true :=
  Tree.checkToFrom_split_eq box12271_7_gram0_run box12271_7_gram0_left_eq box12271_7_gram0_right_eq box12271_7_gram1_checked box12271_7_gram22_checked

def box12271_7 : CoherenceTree 12 := .box box12271_7_gram0

theorem box12271_7_checked : box12271_7.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12271_7_gram0)
    box12271_7_start_eq box12271_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
