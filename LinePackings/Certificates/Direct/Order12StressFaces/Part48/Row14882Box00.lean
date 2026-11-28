module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box14882_0_start : Option (Grid 12) := box14882_0_startRows.map Grid.ofRows
private theorem box14882_0_start_eq : (some (angleStart row14882Pattern row14882Cuts (203787883138514, 204157319045446))) = box14882_0_start := by decide +kernel

private def box14882_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_start.bind (run row14882Orientation.signs 5 0x2130321092865183b973))).map Grid.toRows)
private def box14882_0_gram0_run0 : Option (Grid 12) := box14882_0_gram0_run0Rows.map Grid.ofRows
private theorem box14882_0_gram0_run0_eq : (box14882_0_start.bind (run row14882Orientation.signs 5 0x2130321092865183b973)) = box14882_0_gram0_run0 := by decide +kernel

private theorem box14882_0_gram0_run : box14882_0_start.bind (run row14882Orientation.signs 5 0x2130321092865183b973) = box14882_0_gram0_run0 :=
  box14882_0_gram0_run0_eq

private def box14882_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram0_run0 0 0 2 7 (108883598559678) false).map Grid.toRows)
private def box14882_0_gram0_left : Option (Grid 12) := box14882_0_gram0_leftRows.map Grid.ofRows
private theorem box14882_0_gram0_left_eq : splitChild? row14882Orientation.signs box14882_0_gram0_run0 0 0 2 7 (108883598559678) false = box14882_0_gram0_left := by decide +kernel

private def box14882_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram0_run0 0 0 2 7 (108883598559678) true).map Grid.toRows)
private def box14882_0_gram0_right : Option (Grid 12) := box14882_0_gram0_rightRows.map Grid.ofRows
private theorem box14882_0_gram0_right_eq : splitChild? row14882Orientation.signs box14882_0_gram0_run0 0 0 2 7 (108883598559678) true = box14882_0_gram0_right := by decide +kernel

private def box14882_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram0_left.bind (run row14882Orientation.signs 2 0x61206072))).map Grid.toRows)
private def box14882_0_gram1_run0 : Option (Grid 12) := box14882_0_gram1_run0Rows.map Grid.ofRows
private theorem box14882_0_gram1_run0_eq : (box14882_0_gram0_left.bind (run row14882Orientation.signs 2 0x61206072)) = box14882_0_gram1_run0 := by decide +kernel

private theorem box14882_0_gram1_run : box14882_0_gram0_left.bind (run row14882Orientation.signs 2 0x61206072) = box14882_0_gram1_run0 :=
  box14882_0_gram1_run0_eq

private def box14882_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram1_run0 0 0 2 3 (81041264451234) false).map Grid.toRows)
private def box14882_0_gram1_left : Option (Grid 12) := box14882_0_gram1_leftRows.map Grid.ofRows
private theorem box14882_0_gram1_left_eq : splitChild? row14882Orientation.signs box14882_0_gram1_run0 0 0 2 3 (81041264451234) false = box14882_0_gram1_left := by decide +kernel

private def box14882_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram1_run0 0 0 2 3 (81041264451234) true).map Grid.toRows)
private def box14882_0_gram1_right : Option (Grid 12) := box14882_0_gram1_rightRows.map Grid.ofRows
private theorem box14882_0_gram1_right_eq : splitChild? row14882Orientation.signs box14882_0_gram1_run0 0 0 2 3 (81041264451234) true = box14882_0_gram1_right := by decide +kernel

private theorem box14882_0_gram2_run : box14882_0_gram1_left.bind (run row14882Orientation.signs 0 0x0) = box14882_0_gram1_left :=
  run_from_zero row14882Orientation.signs 0 box14882_0_gram1_left

private def box14882_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram1_left 0 0 2 7 (61246738316794) false).map Grid.toRows)
private def box14882_0_gram2_left : Option (Grid 12) := box14882_0_gram2_leftRows.map Grid.ofRows
private theorem box14882_0_gram2_left_eq : splitChild? row14882Orientation.signs box14882_0_gram1_left 0 0 2 7 (61246738316794) false = box14882_0_gram2_left := by decide +kernel

private def box14882_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram1_left 0 0 2 7 (61246738316794) true).map Grid.toRows)
private def box14882_0_gram2_right : Option (Grid 12) := box14882_0_gram2_rightRows.map Grid.ofRows
private theorem box14882_0_gram2_right_eq : splitChild? row14882Orientation.signs box14882_0_gram1_left 0 0 2 7 (61246738316794) true = box14882_0_gram2_right := by decide +kernel

private theorem box14882_0_gram3_run : box14882_0_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_0_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_0_gram2_left

private def box14882_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram2_left 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box14882_0_gram3_left : Option (Grid 12) := box14882_0_gram3_leftRows.map Grid.ofRows
private theorem box14882_0_gram3_left_eq : splitChild? row14882Orientation.signs box14882_0_gram2_left 0 0 2 3 (47325571262572) false = box14882_0_gram3_left := by decide +kernel

private def box14882_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram2_left 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box14882_0_gram3_right : Option (Grid 12) := box14882_0_gram3_rightRows.map Grid.ofRows
private theorem box14882_0_gram3_right_eq : splitChild? row14882Orientation.signs box14882_0_gram2_left 0 0 2 3 (47325571262572) true = box14882_0_gram3_right := by decide +kernel

private def box14882_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram3_left.bind (run row14882Orientation.signs 7 0x5086826565826072865282658273))).map Grid.toRows)
private def box14882_0_gram4_run0 : Option (Grid 12) := box14882_0_gram4_run0Rows.map Grid.ofRows
private theorem box14882_0_gram4_run0_eq : (box14882_0_gram3_left.bind (run row14882Orientation.signs 7 0x5086826565826072865282658273)) = box14882_0_gram4_run0 := by decide +kernel

private theorem box14882_0_gram4_run : box14882_0_gram3_left.bind (run row14882Orientation.signs 7 0x5086826565826072865282658273) = box14882_0_gram4_run0 :=
  box14882_0_gram4_run0_eq

private def box14882_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram4_run0 0 0 2 7 (40060115748526) false).map Grid.toRows)
private def box14882_0_gram4_left : Option (Grid 12) := box14882_0_gram4_leftRows.map Grid.ofRows
private theorem box14882_0_gram4_left_eq : splitChild? row14882Orientation.signs box14882_0_gram4_run0 0 0 2 7 (40060115748526) false = box14882_0_gram4_left := by decide +kernel

private def box14882_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram4_run0 0 0 2 7 (40060115748526) true).map Grid.toRows)
private def box14882_0_gram4_right : Option (Grid 12) := box14882_0_gram4_rightRows.map Grid.ofRows
private theorem box14882_0_gram4_right_eq : splitChild? row14882Orientation.signs box14882_0_gram4_run0 0 0 2 7 (40060115748526) true = box14882_0_gram4_right := by decide +kernel

private def box14882_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram4_left.bind (run row14882Orientation.signs 1 0x7382))).map Grid.toRows)
private def box14882_0_gram5_run0 : Option (Grid 12) := box14882_0_gram5_run0Rows.map Grid.ofRows
private theorem box14882_0_gram5_run0_eq : (box14882_0_gram4_left.bind (run row14882Orientation.signs 1 0x7382)) = box14882_0_gram5_run0 := by decide +kernel

private theorem box14882_0_gram5_run : box14882_0_gram4_left.bind (run row14882Orientation.signs 1 0x7382) = box14882_0_gram5_run0 :=
  box14882_0_gram5_run0_eq

def box14882_0_gram5 : Tree 12 := .close 1 0x7382
private theorem box14882_0_gram5_checked : box14882_0_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_0_gram5_run (by decide +kernel)

private def box14882_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram4_right.bind (run row14882Orientation.signs 32 0xa186a1b4ba92a8906180ba76b685a892a792b972b872b672a06260529287b187b685b28582655082b872b83265325386a286b28582659273827380736582b87263727032))).map Grid.toRows)
private def box14882_0_gram6_run0 : Option (Grid 12) := box14882_0_gram6_run0Rows.map Grid.ofRows
private theorem box14882_0_gram6_run0_eq : (box14882_0_gram4_right.bind (run row14882Orientation.signs 32 0xa186a1b4ba92a8906180ba76b685a892a792b972b872b672a06260529287b187b685b28582655082b872b83265325386a286b28582659273827380736582b87263727032)) = box14882_0_gram6_run0 := by decide +kernel

private def box14882_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram6_run0.bind (run row14882Orientation.signs 2 0xa186a1b4))).map Grid.toRows)
private def box14882_0_gram6_run32 : Option (Grid 12) := box14882_0_gram6_run32Rows.map Grid.ofRows
private theorem box14882_0_gram6_run32_eq : (box14882_0_gram6_run0.bind (run row14882Orientation.signs 2 0xa186a1b4)) = box14882_0_gram6_run32 := by decide +kernel

private theorem box14882_0_gram6_run : box14882_0_gram4_right.bind (run row14882Orientation.signs 34 0xa186a1b4ba92a8906180ba76b685a892a792b972b872b672a06260529287b187b685b28582655082b872b83265325386a286b28582659273827380736582b87263727032) = box14882_0_gram6_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0xa186a1b4ba92a8906180ba76b685a892a792b972b872b672a06260529287b187b685b28582655082b872b83265325386a286b28582659273827380736582b87263727032 box14882_0_gram6_run0_eq (box14882_0_gram6_run32_eq)

def box14882_0_gram6 : Tree 12 := .close 34 0xa186a1b4ba92a8906180ba76b685a892a792b972b872b672a06260529287b187b685b28582655082b872b83265325386a286b28582659273827380736582b87263727032
private theorem box14882_0_gram6_checked : box14882_0_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram6_run (by decide +kernel)

def box14882_0_gram4 : Tree 12 := .split 7 0x5086826565826072865282658273 2 7 (40060115748526) box14882_0_gram5 box14882_0_gram6
private theorem box14882_0_gram4_checked : box14882_0_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram4_run box14882_0_gram4_left_eq box14882_0_gram4_right_eq box14882_0_gram5_checked box14882_0_gram6_checked

private def box14882_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_0_gram7_run0 : Option (Grid 12) := box14882_0_gram7_run0Rows.map Grid.ofRows
private theorem box14882_0_gram7_run0_eq : (box14882_0_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_0_gram7_run0 := by decide +kernel

private theorem box14882_0_gram7_run : box14882_0_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_0_gram7_run0 :=
  box14882_0_gram7_run0_eq

def box14882_0_gram7 : Tree 12 := .close 1 0x7230
private theorem box14882_0_gram7_checked : box14882_0_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram7_run (by decide +kernel)

def box14882_0_gram3 : Tree 12 := .split 0 0x0 2 3 (47325571262572) box14882_0_gram4 box14882_0_gram7
private theorem box14882_0_gram3_checked : box14882_0_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram3_run box14882_0_gram3_left_eq box14882_0_gram3_right_eq box14882_0_gram4_checked box14882_0_gram7_checked

private def box14882_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram2_right.bind (run row14882Orientation.signs 1 0x9271))).map Grid.toRows)
private def box14882_0_gram8_run0 : Option (Grid 12) := box14882_0_gram8_run0Rows.map Grid.ofRows
private theorem box14882_0_gram8_run0_eq : (box14882_0_gram2_right.bind (run row14882Orientation.signs 1 0x9271)) = box14882_0_gram8_run0 := by decide +kernel

private theorem box14882_0_gram8_run : box14882_0_gram2_right.bind (run row14882Orientation.signs 1 0x9271) = box14882_0_gram8_run0 :=
  box14882_0_gram8_run0_eq

private def box14882_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram8_run0 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box14882_0_gram8_left : Option (Grid 12) := box14882_0_gram8_leftRows.map Grid.ofRows
private theorem box14882_0_gram8_left_eq : splitChild? row14882Orientation.signs box14882_0_gram8_run0 0 0 2 3 (47325571262572) false = box14882_0_gram8_left := by decide +kernel

private def box14882_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram8_run0 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box14882_0_gram8_right : Option (Grid 12) := box14882_0_gram8_rightRows.map Grid.ofRows
private theorem box14882_0_gram8_right_eq : splitChild? row14882Orientation.signs box14882_0_gram8_run0 0 0 2 3 (47325571262572) true = box14882_0_gram8_right := by decide +kernel

private def box14882_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram8_left.bind (run row14882Orientation.signs 2 0x61806032))).map Grid.toRows)
private def box14882_0_gram9_run0 : Option (Grid 12) := box14882_0_gram9_run0Rows.map Grid.ofRows
private theorem box14882_0_gram9_run0_eq : (box14882_0_gram8_left.bind (run row14882Orientation.signs 2 0x61806032)) = box14882_0_gram9_run0 := by decide +kernel

private theorem box14882_0_gram9_run : box14882_0_gram8_left.bind (run row14882Orientation.signs 2 0x61806032) = box14882_0_gram9_run0 :=
  box14882_0_gram9_run0_eq

private def box14882_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram9_run0 0 0 2 7 (85065168438236) false).map Grid.toRows)
private def box14882_0_gram9_left : Option (Grid 12) := box14882_0_gram9_leftRows.map Grid.ofRows
private theorem box14882_0_gram9_left_eq : splitChild? row14882Orientation.signs box14882_0_gram9_run0 0 0 2 7 (85065168438236) false = box14882_0_gram9_left := by decide +kernel

private def box14882_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram9_run0 0 0 2 7 (85065168438236) true).map Grid.toRows)
private def box14882_0_gram9_right : Option (Grid 12) := box14882_0_gram9_rightRows.map Grid.ofRows
private theorem box14882_0_gram9_right_eq : splitChild? row14882Orientation.signs box14882_0_gram9_run0 0 0 2 7 (85065168438236) true = box14882_0_gram9_right := by decide +kernel

private def box14882_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram9_left.bind (run row14882Orientation.signs 4 0xa286827363726072))).map Grid.toRows)
private def box14882_0_gram10_run0 : Option (Grid 12) := box14882_0_gram10_run0Rows.map Grid.ofRows
private theorem box14882_0_gram10_run0_eq : (box14882_0_gram9_left.bind (run row14882Orientation.signs 4 0xa286827363726072)) = box14882_0_gram10_run0 := by decide +kernel

private theorem box14882_0_gram10_run : box14882_0_gram9_left.bind (run row14882Orientation.signs 4 0xa286827363726072) = box14882_0_gram10_run0 :=
  box14882_0_gram10_run0_eq

private def box14882_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram10_run0 0 0 2 3 (30467724668241) false).map Grid.toRows)
private def box14882_0_gram10_left : Option (Grid 12) := box14882_0_gram10_leftRows.map Grid.ofRows
private theorem box14882_0_gram10_left_eq : splitChild? row14882Orientation.signs box14882_0_gram10_run0 0 0 2 3 (30467724668241) false = box14882_0_gram10_left := by decide +kernel

private def box14882_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram10_run0 0 0 2 3 (30467724668241) true).map Grid.toRows)
private def box14882_0_gram10_right : Option (Grid 12) := box14882_0_gram10_rightRows.map Grid.ofRows
private theorem box14882_0_gram10_right_eq : splitChild? row14882Orientation.signs box14882_0_gram10_run0 0 0 2 3 (30467724668241) true = box14882_0_gram10_right := by decide +kernel

private def box14882_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram10_left.bind (run row14882Orientation.signs 13 0xa193a362a271a7b6a1b4ba92b972b632b1329273b25363722130))).map Grid.toRows)
private def box14882_0_gram11_run0 : Option (Grid 12) := box14882_0_gram11_run0Rows.map Grid.ofRows
private theorem box14882_0_gram11_run0_eq : (box14882_0_gram10_left.bind (run row14882Orientation.signs 13 0xa193a362a271a7b6a1b4ba92b972b632b1329273b25363722130)) = box14882_0_gram11_run0 := by decide +kernel

private theorem box14882_0_gram11_run : box14882_0_gram10_left.bind (run row14882Orientation.signs 13 0xa193a362a271a7b6a1b4ba92b972b632b1329273b25363722130) = box14882_0_gram11_run0 :=
  box14882_0_gram11_run0_eq

def box14882_0_gram11 : Tree 12 := .close 13 0xa193a362a271a7b6a1b4ba92b972b632b1329273b25363722130
private theorem box14882_0_gram11_checked : box14882_0_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box14882_0_gram11_run (by decide +kernel)

private def box14882_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram10_right.bind (run row14882Orientation.signs 21 0xb1a4a193ba92b972a362b132a281a8909130a896a0869683927390738073b2536372a062703260322130))).map Grid.toRows)
private def box14882_0_gram12_run0 : Option (Grid 12) := box14882_0_gram12_run0Rows.map Grid.ofRows
private theorem box14882_0_gram12_run0_eq : (box14882_0_gram10_right.bind (run row14882Orientation.signs 21 0xb1a4a193ba92b972a362b132a281a8909130a896a0869683927390738073b2536372a062703260322130)) = box14882_0_gram12_run0 := by decide +kernel

private theorem box14882_0_gram12_run : box14882_0_gram10_right.bind (run row14882Orientation.signs 21 0xb1a4a193ba92b972a362b132a281a8909130a896a0869683927390738073b2536372a062703260322130) = box14882_0_gram12_run0 :=
  box14882_0_gram12_run0_eq

def box14882_0_gram12 : Tree 12 := .close 21 0xb1a4a193ba92b972a362b132a281a8909130a896a0869683927390738073b2536372a062703260322130
private theorem box14882_0_gram12_checked : box14882_0_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram12_run (by decide +kernel)

def box14882_0_gram10 : Tree 12 := .split 4 0xa286827363726072 2 3 (30467724668241) box14882_0_gram11 box14882_0_gram12
private theorem box14882_0_gram10_checked : box14882_0_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram10_run box14882_0_gram10_left_eq box14882_0_gram10_right_eq box14882_0_gram11_checked box14882_0_gram12_checked

private def box14882_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram9_right.bind (run row14882Orientation.signs 6 0xb25353866532b372b2536372))).map Grid.toRows)
private def box14882_0_gram13_run0 : Option (Grid 12) := box14882_0_gram13_run0Rows.map Grid.ofRows
private theorem box14882_0_gram13_run0_eq : (box14882_0_gram9_right.bind (run row14882Orientation.signs 6 0xb25353866532b372b2536372)) = box14882_0_gram13_run0 := by decide +kernel

private theorem box14882_0_gram13_run : box14882_0_gram9_right.bind (run row14882Orientation.signs 6 0xb25353866532b372b2536372) = box14882_0_gram13_run0 :=
  box14882_0_gram13_run0_eq

private def box14882_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram13_run0 0 0 2 3 (30467724668241) false).map Grid.toRows)
private def box14882_0_gram13_left : Option (Grid 12) := box14882_0_gram13_leftRows.map Grid.ofRows
private theorem box14882_0_gram13_left_eq : splitChild? row14882Orientation.signs box14882_0_gram13_run0 0 0 2 3 (30467724668241) false = box14882_0_gram13_left := by decide +kernel

private def box14882_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram13_run0 0 0 2 3 (30467724668241) true).map Grid.toRows)
private def box14882_0_gram13_right : Option (Grid 12) := box14882_0_gram13_rightRows.map Grid.ofRows
private theorem box14882_0_gram13_right_eq : splitChild? row14882Orientation.signs box14882_0_gram13_run0 0 0 2 3 (30467724668241) true = box14882_0_gram13_right := by decide +kernel

private def box14882_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram13_left.bind (run row14882Orientation.signs 19 0x72a1a271a761a721a7b6a1b4ba92b972b632b1326132a28692b392738273b253b37263722130))).map Grid.toRows)
private def box14882_0_gram14_run0 : Option (Grid 12) := box14882_0_gram14_run0Rows.map Grid.ofRows
private theorem box14882_0_gram14_run0_eq : (box14882_0_gram13_left.bind (run row14882Orientation.signs 19 0x72a1a271a761a721a7b6a1b4ba92b972b632b1326132a28692b392738273b253b37263722130)) = box14882_0_gram14_run0 := by decide +kernel

private theorem box14882_0_gram14_run : box14882_0_gram13_left.bind (run row14882Orientation.signs 19 0x72a1a271a761a721a7b6a1b4ba92b972b632b1326132a28692b392738273b253b37263722130) = box14882_0_gram14_run0 :=
  box14882_0_gram14_run0_eq

def box14882_0_gram14 : Tree 12 := .close 19 0x72a1a271a761a721a7b6a1b4ba92b972b632b1326132a28692b392738273b253b37263722130
private theorem box14882_0_gram14_checked : box14882_0_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box14882_0_gram14_run (by decide +kernel)

private def box14882_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram13_right.bind (run row14882Orientation.signs 20 0xb1a4a193ba92b972a362a281a861a896a1b481939683927382739173b25363726172b13271322130))).map Grid.toRows)
private def box14882_0_gram15_run0 : Option (Grid 12) := box14882_0_gram15_run0Rows.map Grid.ofRows
private theorem box14882_0_gram15_run0_eq : (box14882_0_gram13_right.bind (run row14882Orientation.signs 20 0xb1a4a193ba92b972a362a281a861a896a1b481939683927382739173b25363726172b13271322130)) = box14882_0_gram15_run0 := by decide +kernel

private theorem box14882_0_gram15_run : box14882_0_gram13_right.bind (run row14882Orientation.signs 20 0xb1a4a193ba92b972a362a281a861a896a1b481939683927382739173b25363726172b13271322130) = box14882_0_gram15_run0 :=
  box14882_0_gram15_run0_eq

def box14882_0_gram15 : Tree 12 := .close 20 0xb1a4a193ba92b972a362a281a861a896a1b481939683927382739173b25363726172b13271322130
private theorem box14882_0_gram15_checked : box14882_0_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram15_run (by decide +kernel)

def box14882_0_gram13 : Tree 12 := .split 6 0xb25353866532b372b2536372 2 3 (30467724668241) box14882_0_gram14 box14882_0_gram15
private theorem box14882_0_gram13_checked : box14882_0_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box14882_0_gram13_run box14882_0_gram13_left_eq box14882_0_gram13_right_eq box14882_0_gram14_checked box14882_0_gram15_checked

def box14882_0_gram9 : Tree 12 := .split 2 0x61806032 2 7 (85065168438236) box14882_0_gram10 box14882_0_gram13
private theorem box14882_0_gram9_checked : box14882_0_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram9_run box14882_0_gram9_left_eq box14882_0_gram9_right_eq box14882_0_gram10_checked box14882_0_gram13_checked

private def box14882_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram8_right.bind (run row14882Orientation.signs 27 0xa821a890a296a1b4ba92a892b9729672a06292719680b187a286a086b28592738273917390738073b872607271327032827172302130))).map Grid.toRows)
private def box14882_0_gram16_run0 : Option (Grid 12) := box14882_0_gram16_run0Rows.map Grid.ofRows
private theorem box14882_0_gram16_run0_eq : (box14882_0_gram8_right.bind (run row14882Orientation.signs 27 0xa821a890a296a1b4ba92a892b9729672a06292719680b187a286a086b28592738273917390738073b872607271327032827172302130)) = box14882_0_gram16_run0 := by decide +kernel

private theorem box14882_0_gram16_run : box14882_0_gram8_right.bind (run row14882Orientation.signs 27 0xa821a890a296a1b4ba92a892b9729672a06292719680b187a286a086b28592738273917390738073b872607271327032827172302130) = box14882_0_gram16_run0 :=
  box14882_0_gram16_run0_eq

def box14882_0_gram16 : Tree 12 := .close 27 0xa821a890a296a1b4ba92a892b9729672a06292719680b187a286a086b28592738273917390738073b872607271327032827172302130
private theorem box14882_0_gram16_checked : box14882_0_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram16_run (by decide +kernel)

def box14882_0_gram8 : Tree 12 := .split 1 0x9271 2 3 (47325571262572) box14882_0_gram9 box14882_0_gram16
private theorem box14882_0_gram8_checked : box14882_0_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_0_gram8_run box14882_0_gram8_left_eq box14882_0_gram8_right_eq box14882_0_gram9_checked box14882_0_gram16_checked

def box14882_0_gram2 : Tree 12 := .split 0 0x0 2 7 (61246738316794) box14882_0_gram3 box14882_0_gram8
private theorem box14882_0_gram2_checked : box14882_0_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram2_run box14882_0_gram2_left_eq box14882_0_gram2_right_eq box14882_0_gram3_checked box14882_0_gram8_checked

private def box14882_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_0_gram17_run0 : Option (Grid 12) := box14882_0_gram17_run0Rows.map Grid.ofRows
private theorem box14882_0_gram17_run0_eq : (box14882_0_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_0_gram17_run0 := by decide +kernel

private theorem box14882_0_gram17_run : box14882_0_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_0_gram17_run0 :=
  box14882_0_gram17_run0_eq

def box14882_0_gram17 : Tree 12 := .close 1 0x7230
private theorem box14882_0_gram17_checked : box14882_0_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram17_run (by decide +kernel)

def box14882_0_gram1 : Tree 12 := .split 2 0x61206072 2 3 (81041264451234) box14882_0_gram2 box14882_0_gram17
private theorem box14882_0_gram1_checked : box14882_0_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram1_run box14882_0_gram1_left_eq box14882_0_gram1_right_eq box14882_0_gram2_checked box14882_0_gram17_checked

private def box14882_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram0_right.bind (run row14882Orientation.signs 8 0x321021303210213032b7b187a276b872))).map Grid.toRows)
private def box14882_0_gram18_run0 : Option (Grid 12) := box14882_0_gram18_run0Rows.map Grid.ofRows
private theorem box14882_0_gram18_run0_eq : (box14882_0_gram0_right.bind (run row14882Orientation.signs 8 0x321021303210213032b7b187a276b872)) = box14882_0_gram18_run0 := by decide +kernel

private theorem box14882_0_gram18_run : box14882_0_gram0_right.bind (run row14882Orientation.signs 8 0x321021303210213032b7b187a276b872) = box14882_0_gram18_run0 :=
  box14882_0_gram18_run0_eq

private def box14882_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram18_run0 0 0 2 3 (75791020739519) false).map Grid.toRows)
private def box14882_0_gram18_left : Option (Grid 12) := box14882_0_gram18_leftRows.map Grid.ofRows
private theorem box14882_0_gram18_left_eq : splitChild? row14882Orientation.signs box14882_0_gram18_run0 0 0 2 3 (75791020739519) false = box14882_0_gram18_left := by decide +kernel

private def box14882_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram18_run0 0 0 2 3 (75791020739519) true).map Grid.toRows)
private def box14882_0_gram18_right : Option (Grid 12) := box14882_0_gram18_rightRows.map Grid.ofRows
private theorem box14882_0_gram18_right_eq : splitChild? row14882Orientation.signs box14882_0_gram18_run0 0 0 2 3 (75791020739519) true = box14882_0_gram18_right := by decide +kernel

private def box14882_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram18_left.bind (run row14882Orientation.signs 9 0x92b7b987b187b897b9729273927172b3b253))).map Grid.toRows)
private def box14882_0_gram19_run0 : Option (Grid 12) := box14882_0_gram19_run0Rows.map Grid.ofRows
private theorem box14882_0_gram19_run0_eq : (box14882_0_gram18_left.bind (run row14882Orientation.signs 9 0x92b7b987b187b897b9729273927172b3b253)) = box14882_0_gram19_run0 := by decide +kernel

private theorem box14882_0_gram19_run : box14882_0_gram18_left.bind (run row14882Orientation.signs 9 0x92b7b987b187b897b9729273927172b3b253) = box14882_0_gram19_run0 :=
  box14882_0_gram19_run0_eq

private def box14882_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram19_run0 0 0 2 3 (47859998318253) false).map Grid.toRows)
private def box14882_0_gram19_left : Option (Grid 12) := box14882_0_gram19_leftRows.map Grid.ofRows
private theorem box14882_0_gram19_left_eq : splitChild? row14882Orientation.signs box14882_0_gram19_run0 0 0 2 3 (47859998318253) false = box14882_0_gram19_left := by decide +kernel

private def box14882_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_0_gram19_run0 0 0 2 3 (47859998318253) true).map Grid.toRows)
private def box14882_0_gram19_right : Option (Grid 12) := box14882_0_gram19_rightRows.map Grid.ofRows
private theorem box14882_0_gram19_right_eq : splitChild? row14882Orientation.signs box14882_0_gram19_run0 0 0 2 3 (47859998318253) true = box14882_0_gram19_right := by decide +kernel

private def box14882_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram19_left.bind (run row14882Orientation.signs 16 0x72a1a271a731a721a321a286a1b48263ba92b9726372b13272b3b27392732130))).map Grid.toRows)
private def box14882_0_gram20_run0 : Option (Grid 12) := box14882_0_gram20_run0Rows.map Grid.ofRows
private theorem box14882_0_gram20_run0_eq : (box14882_0_gram19_left.bind (run row14882Orientation.signs 16 0x72a1a271a731a721a321a286a1b48263ba92b9726372b13272b3b27392732130)) = box14882_0_gram20_run0 := by decide +kernel

private theorem box14882_0_gram20_run : box14882_0_gram19_left.bind (run row14882Orientation.signs 16 0x72a1a271a731a721a321a286a1b48263ba92b9726372b13272b3b27392732130) = box14882_0_gram20_run0 :=
  box14882_0_gram20_run0_eq

def box14882_0_gram20 : Tree 12 := .close 16 0x72a1a271a731a721a321a286a1b48263ba92b9726372b13272b3b27392732130
private theorem box14882_0_gram20_checked : box14882_0_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box14882_0_gram20_run (by decide +kernel)

private def box14882_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram19_right.bind (run row14882Orientation.signs 31 0xb1a4a172a762b132a2818271ba21a821a1b472b3b253ba92b97292b0b097b387b972b132b03292b0b897b09792b372b38273b253b972b0329271b0212130))).map Grid.toRows)
private def box14882_0_gram21_run0 : Option (Grid 12) := box14882_0_gram21_run0Rows.map Grid.ofRows
private theorem box14882_0_gram21_run0_eq : (box14882_0_gram19_right.bind (run row14882Orientation.signs 31 0xb1a4a172a762b132a2818271ba21a821a1b472b3b253ba92b97292b0b097b387b972b132b03292b0b897b09792b372b38273b253b972b0329271b0212130)) = box14882_0_gram21_run0 := by decide +kernel

private theorem box14882_0_gram21_run : box14882_0_gram19_right.bind (run row14882Orientation.signs 31 0xb1a4a172a762b132a2818271ba21a821a1b472b3b253ba92b97292b0b097b387b972b132b03292b0b897b09792b372b38273b253b972b0329271b0212130) = box14882_0_gram21_run0 :=
  box14882_0_gram21_run0_eq

def box14882_0_gram21 : Tree 12 := .close 31 0xb1a4a172a762b132a2818271ba21a821a1b472b3b253ba92b97292b0b097b387b972b132b03292b0b897b09792b372b38273b253b972b0329271b0212130
private theorem box14882_0_gram21_checked : box14882_0_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram21_run (by decide +kernel)

def box14882_0_gram19 : Tree 12 := .split 9 0x92b7b987b187b897b9729273927172b3b253 2 3 (47859998318253) box14882_0_gram20 box14882_0_gram21
private theorem box14882_0_gram19_checked : box14882_0_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box14882_0_gram19_run box14882_0_gram19_left_eq box14882_0_gram19_right_eq box14882_0_gram20_checked box14882_0_gram21_checked

private def box14882_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_0_gram18_right.bind (run row14882Orientation.signs 23 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a276b87572b3b082b27182317521b02172302130))).map Grid.toRows)
private def box14882_0_gram22_run0 : Option (Grid 12) := box14882_0_gram22_run0Rows.map Grid.ofRows
private theorem box14882_0_gram22_run0_eq : (box14882_0_gram18_right.bind (run row14882Orientation.signs 23 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a276b87572b3b082b27182317521b02172302130)) = box14882_0_gram22_run0 := by decide +kernel

private theorem box14882_0_gram22_run : box14882_0_gram18_right.bind (run row14882Orientation.signs 23 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a276b87572b3b082b27182317521b02172302130) = box14882_0_gram22_run0 :=
  box14882_0_gram22_run0_eq

def box14882_0_gram22 : Tree 12 := .close 23 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a276b87572b3b082b27182317521b02172302130
private theorem box14882_0_gram22_checked : box14882_0_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box14882_0_gram22_run (by decide +kernel)

def box14882_0_gram18 : Tree 12 := .split 8 0x321021303210213032b7b187a276b872 2 3 (75791020739519) box14882_0_gram19 box14882_0_gram22
private theorem box14882_0_gram18_checked : box14882_0_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_0_gram18_run box14882_0_gram18_left_eq box14882_0_gram18_right_eq box14882_0_gram19_checked box14882_0_gram22_checked

def box14882_0_gram0 : Tree 12 := .split 5 0x2130321092865183b973 2 7 (108883598559678) box14882_0_gram1 box14882_0_gram18
private theorem box14882_0_gram0_checked : box14882_0_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_0_start = true :=
  Tree.checkToFrom_split_eq box14882_0_gram0_run box14882_0_gram0_left_eq box14882_0_gram0_right_eq box14882_0_gram1_checked box14882_0_gram18_checked

def box14882_0 : CoherenceTree 12 := .box box14882_0_gram0

theorem box14882_0_checked : box14882_0.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box14882_0_gram0)
    box14882_0_start_eq box14882_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
