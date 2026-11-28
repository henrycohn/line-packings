module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27129_1_start : Option (Grid 12) := box27129_1_startRows.map Grid.ofRows
private theorem box27129_1_start_eq : (some (angleStart row27129Pattern row27129Cuts (204157319045446, 204526754952379))) = box27129_1_start := by decide +kernel

private def box27129_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_start.bind (run row27129Orientation.signs 9 0x321061b5b19550a3a153a043904121303210))).map Grid.toRows)
private def box27129_1_gram0_run0 : Option (Grid 12) := box27129_1_gram0_run0Rows.map Grid.ofRows
private theorem box27129_1_gram0_run0_eq : (box27129_1_start.bind (run row27129Orientation.signs 9 0x321061b5b19550a3a153a043904121303210)) = box27129_1_gram0_run0 := by decide +kernel

private theorem box27129_1_gram0_run : box27129_1_start.bind (run row27129Orientation.signs 9 0x321061b5b19550a3a153a043904121303210) = box27129_1_gram0_run0 :=
  box27129_1_gram0_run0_eq

private def box27129_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram0_run0 0 0 0 6 (109603744591009) false).map Grid.toRows)
private def box27129_1_gram0_left : Option (Grid 12) := box27129_1_gram0_leftRows.map Grid.ofRows
private theorem box27129_1_gram0_left_eq : splitChild? row27129Orientation.signs box27129_1_gram0_run0 0 0 0 6 (109603744591009) false = box27129_1_gram0_left := by decide +kernel

private def box27129_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram0_run0 0 0 0 6 (109603744591009) true).map Grid.toRows)
private def box27129_1_gram0_right : Option (Grid 12) := box27129_1_gram0_rightRows.map Grid.ofRows
private theorem box27129_1_gram0_right_eq : splitChild? row27129Orientation.signs box27129_1_gram0_run0 0 0 0 6 (109603744591009) true = box27129_1_gram0_right := by decide +kernel

private theorem box27129_1_gram1_run : box27129_1_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_1_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_1_gram0_left

private def box27129_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram0_left 0 0 4 6 (-114977752519980) false).map Grid.toRows)
private def box27129_1_gram1_left : Option (Grid 12) := box27129_1_gram1_leftRows.map Grid.ofRows
private theorem box27129_1_gram1_left_eq : splitChild? row27129Orientation.signs box27129_1_gram0_left 0 0 4 6 (-114977752519980) false = box27129_1_gram1_left := by decide +kernel

private def box27129_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram0_left 0 0 4 6 (-114977752519980) true).map Grid.toRows)
private def box27129_1_gram1_right : Option (Grid 12) := box27129_1_gram1_rightRows.map Grid.ofRows
private theorem box27129_1_gram1_right_eq : splitChild? row27129Orientation.signs box27129_1_gram0_left 0 0 4 6 (-114977752519980) true = box27129_1_gram1_right := by decide +kernel

private def box27129_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_1_gram2_run0 : Option (Grid 12) := box27129_1_gram2_run0Rows.map Grid.ofRows
private theorem box27129_1_gram2_run0_eq : (box27129_1_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_1_gram2_run0 := by decide +kernel

private theorem box27129_1_gram2_run : box27129_1_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_1_gram2_run0 :=
  box27129_1_gram2_run0_eq

private def box27129_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram2_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box27129_1_gram2_left : Option (Grid 12) := box27129_1_gram2_leftRows.map Grid.ofRows
private theorem box27129_1_gram2_left_eq : splitChild? row27129Orientation.signs box27129_1_gram2_run0 0 0 0 6 (62142239410324) false = box27129_1_gram2_left := by decide +kernel

private def box27129_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram2_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box27129_1_gram2_right : Option (Grid 12) := box27129_1_gram2_rightRows.map Grid.ofRows
private theorem box27129_1_gram2_right_eq : splitChild? row27129Orientation.signs box27129_1_gram2_run0 0 0 0 6 (62142239410324) true = box27129_1_gram2_right := by decide +kernel

private def box27129_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190))).map Grid.toRows)
private def box27129_1_gram3_run0 : Option (Grid 12) := box27129_1_gram3_run0Rows.map Grid.ofRows
private theorem box27129_1_gram3_run0_eq : (box27129_1_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190)) = box27129_1_gram3_run0 := by decide +kernel

private theorem box27129_1_gram3_run : box27129_1_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190) = box27129_1_gram3_run0 :=
  box27129_1_gram3_run0_eq

def box27129_1_gram3 : Tree 12 := .close 3 0x609490616190
private theorem box27129_1_gram3_checked : box27129_1_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_1_gram3_run (by decide +kernel)

private theorem box27129_1_gram4_run : box27129_1_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_1_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_1_gram2_right

private def box27129_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram2_right 0 0 4 6 (-159752253736180) false).map Grid.toRows)
private def box27129_1_gram4_left : Option (Grid 12) := box27129_1_gram4_leftRows.map Grid.ofRows
private theorem box27129_1_gram4_left_eq : splitChild? row27129Orientation.signs box27129_1_gram2_right 0 0 4 6 (-159752253736180) false = box27129_1_gram4_left := by decide +kernel

private def box27129_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram2_right 0 0 4 6 (-159752253736180) true).map Grid.toRows)
private def box27129_1_gram4_right : Option (Grid 12) := box27129_1_gram4_rightRows.map Grid.ofRows
private theorem box27129_1_gram4_right_eq : splitChild? row27129Orientation.signs box27129_1_gram2_right 0 0 4 6 (-159752253736180) true = box27129_1_gram4_right := by decide +kernel

private def box27129_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram4_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_1_gram5_run0 : Option (Grid 12) := box27129_1_gram5_run0Rows.map Grid.ofRows
private theorem box27129_1_gram5_run0_eq : (box27129_1_gram4_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_1_gram5_run0 := by decide +kernel

private theorem box27129_1_gram5_run : box27129_1_gram4_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_1_gram5_run0 :=
  box27129_1_gram5_run0_eq

private def box27129_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram5_run0 0 0 0 6 (85872992000666) false).map Grid.toRows)
private def box27129_1_gram5_left : Option (Grid 12) := box27129_1_gram5_leftRows.map Grid.ofRows
private theorem box27129_1_gram5_left_eq : splitChild? row27129Orientation.signs box27129_1_gram5_run0 0 0 0 6 (85872992000666) false = box27129_1_gram5_left := by decide +kernel

private def box27129_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram5_run0 0 0 0 6 (85872992000666) true).map Grid.toRows)
private def box27129_1_gram5_right : Option (Grid 12) := box27129_1_gram5_rightRows.map Grid.ofRows
private theorem box27129_1_gram5_right_eq : splitChild? row27129Orientation.signs box27129_1_gram5_run0 0 0 0 6 (85872992000666) true = box27129_1_gram5_right := by decide +kernel

private def box27129_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram5_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_1_gram6_run0 : Option (Grid 12) := box27129_1_gram6_run0Rows.map Grid.ofRows
private theorem box27129_1_gram6_run0_eq : (box27129_1_gram5_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_1_gram6_run0 := by decide +kernel

private theorem box27129_1_gram6_run : box27129_1_gram5_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_1_gram6_run0 :=
  box27129_1_gram6_run0_eq

def box27129_1_gram6 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_1_gram6_checked : box27129_1_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27129_1_gram6_run (by decide +kernel)

private def box27129_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram5_right.bind (run row27129Orientation.signs 6 0x609490646490906161406120))).map Grid.toRows)
private def box27129_1_gram7_run0 : Option (Grid 12) := box27129_1_gram7_run0Rows.map Grid.ofRows
private theorem box27129_1_gram7_run0_eq : (box27129_1_gram5_right.bind (run row27129Orientation.signs 6 0x609490646490906161406120)) = box27129_1_gram7_run0 := by decide +kernel

private theorem box27129_1_gram7_run : box27129_1_gram5_right.bind (run row27129Orientation.signs 6 0x609490646490906161406120) = box27129_1_gram7_run0 :=
  box27129_1_gram7_run0_eq

def box27129_1_gram7 : Tree 12 := .close 6 0x609490646490906161406120
private theorem box27129_1_gram7_checked : box27129_1_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram7_run (by decide +kernel)

def box27129_1_gram5 : Tree 12 := .split 1 0x61a4 0 6 (85872992000666) box27129_1_gram6 box27129_1_gram7
private theorem box27129_1_gram5_checked : box27129_1_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27129_1_gram5_run box27129_1_gram5_left_eq box27129_1_gram5_right_eq box27129_1_gram6_checked box27129_1_gram7_checked

private def box27129_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064))).map Grid.toRows)
private def box27129_1_gram8_run0 : Option (Grid 12) := box27129_1_gram8_run0Rows.map Grid.ofRows
private theorem box27129_1_gram8_run0_eq : (box27129_1_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064)) = box27129_1_gram8_run0 := by decide +kernel

private theorem box27129_1_gram8_run : box27129_1_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064) = box27129_1_gram8_run0 :=
  box27129_1_gram8_run0_eq

def box27129_1_gram8 : Tree 12 := .close 4 0xa09690a4a964a064
private theorem box27129_1_gram8_checked : box27129_1_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram8_run (by decide +kernel)

def box27129_1_gram4 : Tree 12 := .split 0 0x0 4 6 (-159752253736180) box27129_1_gram5 box27129_1_gram8
private theorem box27129_1_gram4_checked : box27129_1_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_1_gram4_run box27129_1_gram4_left_eq box27129_1_gram4_right_eq box27129_1_gram5_checked box27129_1_gram8_checked

def box27129_1_gram2 : Tree 12 := .split 1 0x61a4 0 6 (62142239410324) box27129_1_gram3 box27129_1_gram4
private theorem box27129_1_gram2_checked : box27129_1_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_1_gram2_run box27129_1_gram2_left_eq box27129_1_gram2_right_eq box27129_1_gram3_checked box27129_1_gram4_checked

private def box27129_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_1_gram9_run0 : Option (Grid 12) := box27129_1_gram9_run0Rows.map Grid.ofRows
private theorem box27129_1_gram9_run0_eq : (box27129_1_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_1_gram9_run0 := by decide +kernel

private theorem box27129_1_gram9_run : box27129_1_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_1_gram9_run0 :=
  box27129_1_gram9_run0_eq

def box27129_1_gram9 : Tree 12 := .close 3 0x506450415460
private theorem box27129_1_gram9_checked : box27129_1_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram9_run (by decide +kernel)

def box27129_1_gram1 : Tree 12 := .split 0 0x0 4 6 (-114977752519980) box27129_1_gram2 box27129_1_gram9
private theorem box27129_1_gram1_checked : box27129_1_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_1_gram1_run box27129_1_gram1_left_eq box27129_1_gram1_right_eq box27129_1_gram2_checked box27129_1_gram9_checked

private def box27129_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram0_right.bind (run row27129Orientation.signs 2 0x50616120))).map Grid.toRows)
private def box27129_1_gram10_run0 : Option (Grid 12) := box27129_1_gram10_run0Rows.map Grid.ofRows
private theorem box27129_1_gram10_run0_eq : (box27129_1_gram0_right.bind (run row27129Orientation.signs 2 0x50616120)) = box27129_1_gram10_run0 := by decide +kernel

private theorem box27129_1_gram10_run : box27129_1_gram0_right.bind (run row27129Orientation.signs 2 0x50616120) = box27129_1_gram10_run0 :=
  box27129_1_gram10_run0_eq

private def box27129_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram10_run0 0 0 4 6 (-114977752519980) false).map Grid.toRows)
private def box27129_1_gram10_left : Option (Grid 12) := box27129_1_gram10_leftRows.map Grid.ofRows
private theorem box27129_1_gram10_left_eq : splitChild? row27129Orientation.signs box27129_1_gram10_run0 0 0 4 6 (-114977752519980) false = box27129_1_gram10_left := by decide +kernel

private def box27129_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram10_run0 0 0 4 6 (-114977752519980) true).map Grid.toRows)
private def box27129_1_gram10_right : Option (Grid 12) := box27129_1_gram10_rightRows.map Grid.ofRows
private theorem box27129_1_gram10_right_eq : splitChild? row27129Orientation.signs box27129_1_gram10_run0 0 0 4 6 (-114977752519980) true = box27129_1_gram10_right := by decide +kernel

private theorem box27129_1_gram11_run : box27129_1_gram10_left.bind (run row27129Orientation.signs 0 0x0) = box27129_1_gram10_left :=
  run_from_zero row27129Orientation.signs 0 box27129_1_gram10_left

private def box27129_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram10_left 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27129_1_gram11_left : Option (Grid 12) := box27129_1_gram11_leftRows.map Grid.ofRows
private theorem box27129_1_gram11_left_eq : splitChild? row27129Orientation.signs box27129_1_gram10_left 0 0 0 6 (157065249771694) false = box27129_1_gram11_left := by decide +kernel

private def box27129_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram10_left 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27129_1_gram11_right : Option (Grid 12) := box27129_1_gram11_rightRows.map Grid.ofRows
private theorem box27129_1_gram11_right_eq : splitChild? row27129Orientation.signs box27129_1_gram10_left 0 0 0 6 (157065249771694) true = box27129_1_gram11_right := by decide +kernel

private theorem box27129_1_gram12_run : box27129_1_gram11_left.bind (run row27129Orientation.signs 0 0x0) = box27129_1_gram11_left :=
  run_from_zero row27129Orientation.signs 0 box27129_1_gram11_left

private def box27129_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram11_left 0 0 4 6 (-159752253736180) false).map Grid.toRows)
private def box27129_1_gram12_left : Option (Grid 12) := box27129_1_gram12_leftRows.map Grid.ofRows
private theorem box27129_1_gram12_left_eq : splitChild? row27129Orientation.signs box27129_1_gram11_left 0 0 4 6 (-159752253736180) false = box27129_1_gram12_left := by decide +kernel

private def box27129_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram11_left 0 0 4 6 (-159752253736180) true).map Grid.toRows)
private def box27129_1_gram12_right : Option (Grid 12) := box27129_1_gram12_rightRows.map Grid.ofRows
private theorem box27129_1_gram12_right_eq : splitChild? row27129Orientation.signs box27129_1_gram11_left 0 0 4 6 (-159752253736180) true = box27129_1_gram12_right := by decide +kernel

private def box27129_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram12_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_1_gram13_run0 : Option (Grid 12) := box27129_1_gram13_run0Rows.map Grid.ofRows
private theorem box27129_1_gram13_run0_eq : (box27129_1_gram12_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_1_gram13_run0 := by decide +kernel

private theorem box27129_1_gram13_run : box27129_1_gram12_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_1_gram13_run0 :=
  box27129_1_gram13_run0_eq

private def box27129_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram13_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27129_1_gram13_left : Option (Grid 12) := box27129_1_gram13_leftRows.map Grid.ofRows
private theorem box27129_1_gram13_left_eq : splitChild? row27129Orientation.signs box27129_1_gram13_run0 0 0 0 6 (133334497181351) false = box27129_1_gram13_left := by decide +kernel

private def box27129_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram13_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27129_1_gram13_right : Option (Grid 12) := box27129_1_gram13_rightRows.map Grid.ofRows
private theorem box27129_1_gram13_right_eq : splitChild? row27129Orientation.signs box27129_1_gram13_run0 0 0 0 6 (133334497181351) true = box27129_1_gram13_right := by decide +kernel

private def box27129_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram13_left.bind (run row27129Orientation.signs 18 0x32404230321042a632a663944231a2902190931063104296a062a2919261906121606140))).map Grid.toRows)
private def box27129_1_gram14_run0 : Option (Grid 12) := box27129_1_gram14_run0Rows.map Grid.ofRows
private theorem box27129_1_gram14_run0_eq : (box27129_1_gram13_left.bind (run row27129Orientation.signs 18 0x32404230321042a632a663944231a2902190931063104296a062a2919261906121606140)) = box27129_1_gram14_run0 := by decide +kernel

private theorem box27129_1_gram14_run : box27129_1_gram13_left.bind (run row27129Orientation.signs 18 0x32404230321042a632a663944231a2902190931063104296a062a2919261906121606140) = box27129_1_gram14_run0 :=
  box27129_1_gram14_run0_eq

def box27129_1_gram14 : Tree 12 := .close 18 0x32404230321042a632a663944231a2902190931063104296a062a2919261906121606140
private theorem box27129_1_gram14_checked : box27129_1_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27129_1_gram14_run (by decide +kernel)

private def box27129_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram13_right.bind (run row27129Orientation.signs 21 0x3120328773a582919261534154a0219075405410a053a06290627062a291926190615061216061406120))).map Grid.toRows)
private def box27129_1_gram15_run0 : Option (Grid 12) := box27129_1_gram15_run0Rows.map Grid.ofRows
private theorem box27129_1_gram15_run0_eq : (box27129_1_gram13_right.bind (run row27129Orientation.signs 21 0x3120328773a582919261534154a0219075405410a053a06290627062a291926190615061216061406120)) = box27129_1_gram15_run0 := by decide +kernel

private theorem box27129_1_gram15_run : box27129_1_gram13_right.bind (run row27129Orientation.signs 21 0x3120328773a582919261534154a0219075405410a053a06290627062a291926190615061216061406120) = box27129_1_gram15_run0 :=
  box27129_1_gram15_run0_eq

def box27129_1_gram15 : Tree 12 := .close 21 0x3120328773a582919261534154a0219075405410a053a06290627062a291926190615061216061406120
private theorem box27129_1_gram15_checked : box27129_1_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram15_run (by decide +kernel)

def box27129_1_gram13 : Tree 12 := .split 1 0xa964 0 6 (133334497181351) box27129_1_gram14 box27129_1_gram15
private theorem box27129_1_gram13_checked : box27129_1_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27129_1_gram13_run box27129_1_gram13_left_eq box27129_1_gram13_right_eq box27129_1_gram14_checked box27129_1_gram15_checked

private def box27129_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram12_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_1_gram16_run0 : Option (Grid 12) := box27129_1_gram16_run0Rows.map Grid.ofRows
private theorem box27129_1_gram16_run0_eq : (box27129_1_gram12_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_1_gram16_run0 := by decide +kernel

private theorem box27129_1_gram16_run : box27129_1_gram12_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_1_gram16_run0 :=
  box27129_1_gram16_run0_eq

private def box27129_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram16_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27129_1_gram16_left : Option (Grid 12) := box27129_1_gram16_leftRows.map Grid.ofRows
private theorem box27129_1_gram16_left_eq : splitChild? row27129Orientation.signs box27129_1_gram16_run0 0 0 0 6 (133334497181351) false = box27129_1_gram16_left := by decide +kernel

private def box27129_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram16_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27129_1_gram16_right : Option (Grid 12) := box27129_1_gram16_rightRows.map Grid.ofRows
private theorem box27129_1_gram16_right_eq : splitChild? row27129Orientation.signs box27129_1_gram16_run0 0 0 0 6 (133334497181351) true = box27129_1_gram16_right := by decide +kernel

private def box27129_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram16_left.bind (run row27129Orientation.signs 6 0x9064649090a6a09690616140))).map Grid.toRows)
private def box27129_1_gram17_run0 : Option (Grid 12) := box27129_1_gram17_run0Rows.map Grid.ofRows
private theorem box27129_1_gram17_run0_eq : (box27129_1_gram16_left.bind (run row27129Orientation.signs 6 0x9064649090a6a09690616140)) = box27129_1_gram17_run0 := by decide +kernel

private theorem box27129_1_gram17_run : box27129_1_gram16_left.bind (run row27129Orientation.signs 6 0x9064649090a6a09690616140) = box27129_1_gram17_run0 :=
  box27129_1_gram17_run0_eq

def box27129_1_gram17 : Tree 12 := .close 6 0x9064649090a6a09690616140
private theorem box27129_1_gram17_checked : box27129_1_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27129_1_gram17_run (by decide +kernel)

private def box27129_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram16_right.bind (run row27129Orientation.signs 6 0x609490649062906161406120))).map Grid.toRows)
private def box27129_1_gram18_run0 : Option (Grid 12) := box27129_1_gram18_run0Rows.map Grid.ofRows
private theorem box27129_1_gram18_run0_eq : (box27129_1_gram16_right.bind (run row27129Orientation.signs 6 0x609490649062906161406120)) = box27129_1_gram18_run0 := by decide +kernel

private theorem box27129_1_gram18_run : box27129_1_gram16_right.bind (run row27129Orientation.signs 6 0x609490649062906161406120) = box27129_1_gram18_run0 :=
  box27129_1_gram18_run0_eq

def box27129_1_gram18 : Tree 12 := .close 6 0x609490649062906161406120
private theorem box27129_1_gram18_checked : box27129_1_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram18_run (by decide +kernel)

def box27129_1_gram16 : Tree 12 := .split 1 0xa964 0 6 (133334497181351) box27129_1_gram17 box27129_1_gram18
private theorem box27129_1_gram16_checked : box27129_1_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27129_1_gram16_run box27129_1_gram16_left_eq box27129_1_gram16_right_eq box27129_1_gram17_checked box27129_1_gram18_checked

def box27129_1_gram12 : Tree 12 := .split 0 0x0 4 6 (-159752253736180) box27129_1_gram13 box27129_1_gram16
private theorem box27129_1_gram12_checked : box27129_1_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_1_gram12_run box27129_1_gram12_left_eq box27129_1_gram12_right_eq box27129_1_gram13_checked box27129_1_gram16_checked

private def box27129_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram11_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_1_gram19_run0 : Option (Grid 12) := box27129_1_gram19_run0Rows.map Grid.ofRows
private theorem box27129_1_gram19_run0_eq : (box27129_1_gram11_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_1_gram19_run0 := by decide +kernel

private theorem box27129_1_gram19_run : box27129_1_gram11_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_1_gram19_run0 :=
  box27129_1_gram19_run0_eq

private def box27129_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram19_run0 0 0 4 6 (-159752253736180) false).map Grid.toRows)
private def box27129_1_gram19_left : Option (Grid 12) := box27129_1_gram19_leftRows.map Grid.ofRows
private theorem box27129_1_gram19_left_eq : splitChild? row27129Orientation.signs box27129_1_gram19_run0 0 0 4 6 (-159752253736180) false = box27129_1_gram19_left := by decide +kernel

private def box27129_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram19_run0 0 0 4 6 (-159752253736180) true).map Grid.toRows)
private def box27129_1_gram19_right : Option (Grid 12) := box27129_1_gram19_rightRows.map Grid.ofRows
private theorem box27129_1_gram19_right_eq : splitChild? row27129Orientation.signs box27129_1_gram19_run0 0 0 4 6 (-159752253736180) true = box27129_1_gram19_right := by decide +kernel

private def box27129_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram19_left.bind (run row27129Orientation.signs 5 0x61202196926121606140))).map Grid.toRows)
private def box27129_1_gram20_run0 : Option (Grid 12) := box27129_1_gram20_run0Rows.map Grid.ofRows
private theorem box27129_1_gram20_run0_eq : (box27129_1_gram19_left.bind (run row27129Orientation.signs 5 0x61202196926121606140)) = box27129_1_gram20_run0 := by decide +kernel

private theorem box27129_1_gram20_run : box27129_1_gram19_left.bind (run row27129Orientation.signs 5 0x61202196926121606140) = box27129_1_gram20_run0 :=
  box27129_1_gram20_run0_eq

def box27129_1_gram20 : Tree 12 := .close 5 0x61202196926121606140
private theorem box27129_1_gram20_checked : box27129_1_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27129_1_gram20_run (by decide +kernel)

private theorem box27129_1_gram21_run : box27129_1_gram19_right.bind (run row27129Orientation.signs 0 0x0) = box27129_1_gram19_right :=
  run_from_zero row27129Orientation.signs 0 box27129_1_gram19_right

private def box27129_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram19_right 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27129_1_gram21_left : Option (Grid 12) := box27129_1_gram21_leftRows.map Grid.ofRows
private theorem box27129_1_gram21_left_eq : splitChild? row27129Orientation.signs box27129_1_gram19_right 0 0 0 6 (180796002362036) false = box27129_1_gram21_left := by decide +kernel

private def box27129_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_1_gram19_right 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27129_1_gram21_right : Option (Grid 12) := box27129_1_gram21_rightRows.map Grid.ofRows
private theorem box27129_1_gram21_right_eq : splitChild? row27129Orientation.signs box27129_1_gram19_right 0 0 0 6 (180796002362036) true = box27129_1_gram21_right := by decide +kernel

private def box27129_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram21_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140))).map Grid.toRows)
private def box27129_1_gram22_run0 : Option (Grid 12) := box27129_1_gram22_run0Rows.map Grid.ofRows
private theorem box27129_1_gram22_run0_eq : (box27129_1_gram21_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140)) = box27129_1_gram22_run0 := by decide +kernel

private theorem box27129_1_gram22_run : box27129_1_gram21_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140) = box27129_1_gram22_run0 :=
  box27129_1_gram22_run0_eq

def box27129_1_gram22 : Tree 12 := .close 7 0x9160612021969062926121606140
private theorem box27129_1_gram22_checked : box27129_1_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27129_1_gram22_run (by decide +kernel)

private def box27129_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram21_right.bind (run row27129Orientation.signs 4 0x9162216061406120))).map Grid.toRows)
private def box27129_1_gram23_run0 : Option (Grid 12) := box27129_1_gram23_run0Rows.map Grid.ofRows
private theorem box27129_1_gram23_run0_eq : (box27129_1_gram21_right.bind (run row27129Orientation.signs 4 0x9162216061406120)) = box27129_1_gram23_run0 := by decide +kernel

private theorem box27129_1_gram23_run : box27129_1_gram21_right.bind (run row27129Orientation.signs 4 0x9162216061406120) = box27129_1_gram23_run0 :=
  box27129_1_gram23_run0_eq

def box27129_1_gram23 : Tree 12 := .close 4 0x9162216061406120
private theorem box27129_1_gram23_checked : box27129_1_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram23_run (by decide +kernel)

def box27129_1_gram21 : Tree 12 := .split 0 0x0 0 6 (180796002362036) box27129_1_gram22 box27129_1_gram23
private theorem box27129_1_gram21_checked : box27129_1_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27129_1_gram21_run box27129_1_gram21_left_eq box27129_1_gram21_right_eq box27129_1_gram22_checked box27129_1_gram23_checked

def box27129_1_gram19 : Tree 12 := .split 1 0x6120 4 6 (-159752253736180) box27129_1_gram20 box27129_1_gram21
private theorem box27129_1_gram19_checked : box27129_1_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27129_1_gram19_run box27129_1_gram19_left_eq box27129_1_gram19_right_eq box27129_1_gram20_checked box27129_1_gram21_checked

def box27129_1_gram11 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box27129_1_gram12 box27129_1_gram19
private theorem box27129_1_gram11_checked : box27129_1_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27129_1_gram11_run box27129_1_gram11_left_eq box27129_1_gram11_right_eq box27129_1_gram12_checked box27129_1_gram19_checked

private def box27129_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_1_gram10_right.bind (run row27129Orientation.signs 29 0x652165402130541052106495619595a4a9645064546361436372607263703270764073406495607460727062526150417640706254a6549676a4))).map Grid.toRows)
private def box27129_1_gram24_run0 : Option (Grid 12) := box27129_1_gram24_run0Rows.map Grid.ofRows
private theorem box27129_1_gram24_run0_eq : (box27129_1_gram10_right.bind (run row27129Orientation.signs 29 0x652165402130541052106495619595a4a9645064546361436372607263703270764073406495607460727062526150417640706254a6549676a4)) = box27129_1_gram24_run0 := by decide +kernel

private theorem box27129_1_gram24_run : box27129_1_gram10_right.bind (run row27129Orientation.signs 29 0x652165402130541052106495619595a4a9645064546361436372607263703270764073406495607460727062526150417640706254a6549676a4) = box27129_1_gram24_run0 :=
  box27129_1_gram24_run0_eq

def box27129_1_gram24 : Tree 12 := .close 29 0x652165402130541052106495619595a4a9645064546361436372607263703270764073406495607460727062526150417640706254a6549676a4
private theorem box27129_1_gram24_checked : box27129_1_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27129_1_gram24_run (by decide +kernel)

def box27129_1_gram10 : Tree 12 := .split 2 0x50616120 4 6 (-114977752519980) box27129_1_gram11 box27129_1_gram24
private theorem box27129_1_gram10_checked : box27129_1_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_1_gram10_run box27129_1_gram10_left_eq box27129_1_gram10_right_eq box27129_1_gram11_checked box27129_1_gram24_checked

def box27129_1_gram0 : Tree 12 := .split 9 0x321061b5b19550a3a153a043904121303210 0 6 (109603744591009) box27129_1_gram1 box27129_1_gram10
private theorem box27129_1_gram0_checked : box27129_1_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_1_start = true :=
  Tree.checkToFrom_split_eq box27129_1_gram0_run box27129_1_gram0_left_eq box27129_1_gram0_right_eq box27129_1_gram1_checked box27129_1_gram10_checked

def box27129_1 : CoherenceTree 12 := .box box27129_1_gram0

theorem box27129_1_checked : box27129_1.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27129_1_gram0)
    box27129_1_start_eq box27129_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
