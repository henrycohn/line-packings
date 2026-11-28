module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box13172_3_start : Option (Grid 12) := box13172_3_startRows.map Grid.ofRows
private theorem box13172_3_start_eq : (some (angleStart row13172Pattern row13172Cuts (204896190859312, 205265626766245))) = box13172_3_start := by decide +kernel

private def box13172_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_start.bind (run row13172Orientation.signs 14 0x42b560b8b2969286b0864271213086b964b942a7a9b6a276b0853270))).map Grid.toRows)
private def box13172_3_gram0_run0 : Option (Grid 12) := box13172_3_gram0_run0Rows.map Grid.ofRows
private theorem box13172_3_gram0_run0_eq : (box13172_3_start.bind (run row13172Orientation.signs 14 0x42b560b8b2969286b0864271213086b964b942a7a9b6a276b0853270)) = box13172_3_gram0_run0 := by decide +kernel

private theorem box13172_3_gram0_run : box13172_3_start.bind (run row13172Orientation.signs 14 0x42b560b8b2969286b0864271213086b964b942a7a9b6a276b0853270) = box13172_3_gram0_run0 :=
  box13172_3_gram0_run0_eq

private def box13172_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram0_run0 0 0 3 4 (111046945961443) false).map Grid.toRows)
private def box13172_3_gram0_left : Option (Grid 12) := box13172_3_gram0_leftRows.map Grid.ofRows
private theorem box13172_3_gram0_left_eq : splitChild? row13172Orientation.signs box13172_3_gram0_run0 0 0 3 4 (111046945961443) false = box13172_3_gram0_left := by decide +kernel

private def box13172_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram0_run0 0 0 3 4 (111046945961443) true).map Grid.toRows)
private def box13172_3_gram0_right : Option (Grid 12) := box13172_3_gram0_rightRows.map Grid.ofRows
private theorem box13172_3_gram0_right_eq : splitChild? row13172Orientation.signs box13172_3_gram0_run0 0 0 3 4 (111046945961443) true = box13172_3_gram0_right := by decide +kernel

private def box13172_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574))).map Grid.toRows)
private def box13172_3_gram1_run0 : Option (Grid 12) := box13172_3_gram1_run0Rows.map Grid.ofRows
private theorem box13172_3_gram1_run0_eq : (box13172_3_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574)) = box13172_3_gram1_run0 := by decide +kernel

private theorem box13172_3_gram1_run : box13172_3_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574) = box13172_3_gram1_run0 :=
  box13172_3_gram1_run0_eq

private def box13172_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram1_run0 0 0 3 10 (-114061687392137) false).map Grid.toRows)
private def box13172_3_gram1_left : Option (Grid 12) := box13172_3_gram1_leftRows.map Grid.ofRows
private theorem box13172_3_gram1_left_eq : splitChild? row13172Orientation.signs box13172_3_gram1_run0 0 0 3 10 (-114061687392137) false = box13172_3_gram1_left := by decide +kernel

private def box13172_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram1_run0 0 0 3 10 (-114061687392137) true).map Grid.toRows)
private def box13172_3_gram1_right : Option (Grid 12) := box13172_3_gram1_rightRows.map Grid.ofRows
private theorem box13172_3_gram1_right_eq : splitChild? row13172Orientation.signs box13172_3_gram1_run0 0 0 3 10 (-114061687392137) true = box13172_3_gram1_right := by decide +kernel

private def box13172_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7))).map Grid.toRows)
private def box13172_3_gram2_run0 : Option (Grid 12) := box13172_3_gram2_run0Rows.map Grid.ofRows
private theorem box13172_3_gram2_run0_eq : (box13172_3_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7)) = box13172_3_gram2_run0 := by decide +kernel

private theorem box13172_3_gram2_run : box13172_3_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7) = box13172_3_gram2_run0 :=
  box13172_3_gram2_run0_eq

private def box13172_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram2_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box13172_3_gram2_left : Option (Grid 12) := box13172_3_gram2_leftRows.map Grid.ofRows
private theorem box13172_3_gram2_left_eq : splitChild? row13172Orientation.signs box13172_3_gram2_run0 0 0 3 4 (63937605559042) false = box13172_3_gram2_left := by decide +kernel

private def box13172_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram2_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box13172_3_gram2_right : Option (Grid 12) := box13172_3_gram2_rightRows.map Grid.ofRows
private theorem box13172_3_gram2_right_eq : splitChild? row13172Orientation.signs box13172_3_gram2_run0 0 0 3 4 (63937605559042) true = box13172_3_gram2_right := by decide +kernel

private def box13172_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram2_left.bind (run row13172Orientation.signs 32 0x9783974293424271742121707240324092a642a6a2969286825497837043a27142714071217093847043875384537053504353745483847387535374548384734031))).map Grid.toRows)
private def box13172_3_gram3_run0 : Option (Grid 12) := box13172_3_gram3_run0Rows.map Grid.ofRows
private theorem box13172_3_gram3_run0_eq : (box13172_3_gram2_left.bind (run row13172Orientation.signs 32 0x9783974293424271742121707240324092a642a6a2969286825497837043a27142714071217093847043875384537053504353745483847387535374548384734031)) = box13172_3_gram3_run0 := by decide +kernel

private def box13172_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram3_run0.bind (run row13172Orientation.signs 1 0x9783))).map Grid.toRows)
private def box13172_3_gram3_run32 : Option (Grid 12) := box13172_3_gram3_run32Rows.map Grid.ofRows
private theorem box13172_3_gram3_run32_eq : (box13172_3_gram3_run0.bind (run row13172Orientation.signs 1 0x9783)) = box13172_3_gram3_run32 := by decide +kernel

private theorem box13172_3_gram3_run : box13172_3_gram2_left.bind (run row13172Orientation.signs 33 0x9783974293424271742121707240324092a642a6a2969286825497837043a27142714071217093847043875384537053504353745483847387535374548384734031) = box13172_3_gram3_run32 :=
  run_from_eq row13172Orientation.signs 32 1 0x9783974293424271742121707240324092a642a6a2969286825497837043a27142714071217093847043875384537053504353745483847387535374548384734031 box13172_3_gram3_run0_eq (box13172_3_gram3_run32_eq)

def box13172_3_gram3 : Tree 12 := .close 33 0x9783974293424271742121707240324092a642a6a2969286825497837043a27142714071217093847043875384537053504353745483847387535374548384734031
private theorem box13172_3_gram3_checked : box13172_3_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_3_gram3_run (by decide +kernel)

private def box13172_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram2_right.bind (run row13172Orientation.signs 27 0x312032a62174a273a3723240a29642b5924342712130b2969243324042b5b2969243324093b863b8b34142703270b340b14070434031))).map Grid.toRows)
private def box13172_3_gram4_run0 : Option (Grid 12) := box13172_3_gram4_run0Rows.map Grid.ofRows
private theorem box13172_3_gram4_run0_eq : (box13172_3_gram2_right.bind (run row13172Orientation.signs 27 0x312032a62174a273a3723240a29642b5924342712130b2969243324042b5b2969243324093b863b8b34142703270b340b14070434031)) = box13172_3_gram4_run0 := by decide +kernel

private theorem box13172_3_gram4_run : box13172_3_gram2_right.bind (run row13172Orientation.signs 27 0x312032a62174a273a3723240a29642b5924342712130b2969243324042b5b2969243324093b863b8b34142703270b340b14070434031) = box13172_3_gram4_run0 :=
  box13172_3_gram4_run0_eq

def box13172_3_gram4 : Tree 12 := .close 27 0x312032a62174a273a3723240a29642b5924342712130b2969243324042b5b2969243324093b863b8b34142703270b340b14070434031
private theorem box13172_3_gram4_checked : box13172_3_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box13172_3_gram4_run (by decide +kernel)

def box13172_3_gram2 : Tree 12 := .split 3 0x875363a753a7 3 4 (63937605559042) box13172_3_gram3 box13172_3_gram4
private theorem box13172_3_gram2_checked : box13172_3_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_3_gram2_run box13172_3_gram2_left_eq box13172_3_gram2_right_eq box13172_3_gram3_checked box13172_3_gram4_checked

private theorem box13172_3_gram5_run : box13172_3_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_3_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_3_gram1_right

private def box13172_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram1_right 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box13172_3_gram5_left : Option (Grid 12) := box13172_3_gram5_leftRows.map Grid.ofRows
private theorem box13172_3_gram5_left_eq : splitChild? row13172Orientation.signs box13172_3_gram1_right 0 0 3 4 (63937605559042) false = box13172_3_gram5_left := by decide +kernel

private def box13172_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram1_right 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box13172_3_gram5_right : Option (Grid 12) := box13172_3_gram5_rightRows.map Grid.ofRows
private theorem box13172_3_gram5_right_eq : splitChild? row13172Orientation.signs box13172_3_gram1_right 0 0 3 4 (63937605559042) true = box13172_3_gram5_right := by decide +kernel

private def box13172_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram5_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_3_gram6_run0 : Option (Grid 12) := box13172_3_gram6_run0Rows.map Grid.ofRows
private theorem box13172_3_gram6_run0_eq : (box13172_3_gram5_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_3_gram6_run0 := by decide +kernel

private theorem box13172_3_gram6_run : box13172_3_gram5_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_3_gram6_run0 :=
  box13172_3_gram6_run0_eq

private def box13172_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram6_run0 0 0 3 10 (-68459717705083) false).map Grid.toRows)
private def box13172_3_gram6_left : Option (Grid 12) := box13172_3_gram6_leftRows.map Grid.ofRows
private theorem box13172_3_gram6_left_eq : splitChild? row13172Orientation.signs box13172_3_gram6_run0 0 0 3 10 (-68459717705083) false = box13172_3_gram6_left := by decide +kernel

private def box13172_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram6_run0 0 0 3 10 (-68459717705083) true).map Grid.toRows)
private def box13172_3_gram6_right : Option (Grid 12) := box13172_3_gram6_rightRows.map Grid.ofRows
private theorem box13172_3_gram6_right_eq : splitChild? row13172Orientation.signs box13172_3_gram6_run0 0 0 3 10 (-68459717705083) true = box13172_3_gram6_right := by decide +kernel

private theorem box13172_3_gram7_run : box13172_3_gram6_left.bind (run row13172Orientation.signs 0 0x0) = box13172_3_gram6_left :=
  run_from_zero row13172Orientation.signs 0 box13172_3_gram6_left

private def box13172_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram6_left 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box13172_3_gram7_left : Option (Grid 12) := box13172_3_gram7_leftRows.map Grid.ofRows
private theorem box13172_3_gram7_left_eq : splitChild? row13172Orientation.signs box13172_3_gram6_left 0 0 3 4 (40382935357842) false = box13172_3_gram7_left := by decide +kernel

private def box13172_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_3_gram6_left 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box13172_3_gram7_right : Option (Grid 12) := box13172_3_gram7_rightRows.map Grid.ofRows
private theorem box13172_3_gram7_right_eq : splitChild? row13172Orientation.signs box13172_3_gram6_left 0 0 3 4 (40382935357842) true = box13172_3_gram7_right := by decide +kernel

private def box13172_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram7_left.bind (run row13172Orientation.signs 5 0x30a1a071a07370434031))).map Grid.toRows)
private def box13172_3_gram8_run0 : Option (Grid 12) := box13172_3_gram8_run0Rows.map Grid.ofRows
private theorem box13172_3_gram8_run0_eq : (box13172_3_gram7_left.bind (run row13172Orientation.signs 5 0x30a1a071a07370434031)) = box13172_3_gram8_run0 := by decide +kernel

private theorem box13172_3_gram8_run : box13172_3_gram7_left.bind (run row13172Orientation.signs 5 0x30a1a071a07370434031) = box13172_3_gram8_run0 :=
  box13172_3_gram8_run0_eq

def box13172_3_gram8 : Tree 12 := .close 5 0x30a1a071a07370434031
private theorem box13172_3_gram8_checked : box13172_3_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box13172_3_gram8_run (by decide +kernel)

private def box13172_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram7_right.bind (run row13172Orientation.signs 6 0x30a1a031a0737043a0414031))).map Grid.toRows)
private def box13172_3_gram9_run0 : Option (Grid 12) := box13172_3_gram9_run0Rows.map Grid.ofRows
private theorem box13172_3_gram9_run0_eq : (box13172_3_gram7_right.bind (run row13172Orientation.signs 6 0x30a1a031a0737043a0414031)) = box13172_3_gram9_run0 := by decide +kernel

private theorem box13172_3_gram9_run : box13172_3_gram7_right.bind (run row13172Orientation.signs 6 0x30a1a031a0737043a0414031) = box13172_3_gram9_run0 :=
  box13172_3_gram9_run0_eq

def box13172_3_gram9 : Tree 12 := .close 6 0x30a1a031a0737043a0414031
private theorem box13172_3_gram9_checked : box13172_3_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box13172_3_gram9_run (by decide +kernel)

def box13172_3_gram7 : Tree 12 := .split 0 0x0 3 4 (40382935357842) box13172_3_gram8 box13172_3_gram9
private theorem box13172_3_gram7_checked : box13172_3_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box13172_3_gram7_run box13172_3_gram7_left_eq box13172_3_gram7_right_eq box13172_3_gram8_checked box13172_3_gram9_checked

private def box13172_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram6_right.bind (run row13172Orientation.signs 8 0xa0737043a0627032a2312130321021a3))).map Grid.toRows)
private def box13172_3_gram10_run0 : Option (Grid 12) := box13172_3_gram10_run0Rows.map Grid.ofRows
private theorem box13172_3_gram10_run0_eq : (box13172_3_gram6_right.bind (run row13172Orientation.signs 8 0xa0737043a0627032a2312130321021a3)) = box13172_3_gram10_run0 := by decide +kernel

private theorem box13172_3_gram10_run : box13172_3_gram6_right.bind (run row13172Orientation.signs 8 0xa0737043a0627032a2312130321021a3) = box13172_3_gram10_run0 :=
  box13172_3_gram10_run0_eq

def box13172_3_gram10 : Tree 12 := .close 8 0xa0737043a0627032a2312130321021a3
private theorem box13172_3_gram10_checked : box13172_3_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box13172_3_gram10_run (by decide +kernel)

def box13172_3_gram6 : Tree 12 := .split 1 0x4031 3 10 (-68459717705083) box13172_3_gram7 box13172_3_gram10
private theorem box13172_3_gram6_checked : box13172_3_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box13172_3_gram6_run box13172_3_gram6_left_eq box13172_3_gram6_right_eq box13172_3_gram7_checked box13172_3_gram10_checked

private def box13172_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram5_right.bind (run row13172Orientation.signs 32 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b29642b5a9b39243324093b863b8b29642969243b3416480b340324093b860b8b1a7b0a48473b741b341a0318470427032708740b340b14063207043b041a0414031))).map Grid.toRows)
private def box13172_3_gram11_run0 : Option (Grid 12) := box13172_3_gram11_run0Rows.map Grid.ofRows
private theorem box13172_3_gram11_run0_eq : (box13172_3_gram5_right.bind (run row13172Orientation.signs 32 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b29642b5a9b39243324093b863b8b29642969243b3416480b340324093b860b8b1a7b0a48473b741b341a0318470427032708740b340b14063207043b041a0414031)) = box13172_3_gram11_run0 := by decide +kernel

private def box13172_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram11_run0.bind (run row13172Orientation.signs 25 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b296))).map Grid.toRows)
private def box13172_3_gram11_run32 : Option (Grid 12) := box13172_3_gram11_run32Rows.map Grid.ofRows
private theorem box13172_3_gram11_run32_eq : (box13172_3_gram11_run0.bind (run row13172Orientation.signs 25 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b296)) = box13172_3_gram11_run32 := by decide +kernel

private theorem box13172_3_gram11_run : box13172_3_gram5_right.bind (run row13172Orientation.signs 57 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b29642b5a9b39243324093b863b8b29642969243b3416480b340324093b860b8b1a7b0a48473b741b341a0318470427032708740b340b14063207043b041a0414031) = box13172_3_gram11_run32 :=
  run_from_eq row13172Orientation.signs 32 25 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b29642b5a9b39243324093b863b8b29642969243b3416480b340324093b860b8b1a7b0a48473b741b341a0318470427032708740b340b14063207043b041a0414031 box13172_3_gram11_run0_eq (box13172_3_gram11_run32_eq)

def box13172_3_gram11 : Tree 12 := .close 57 0x312032a62174637276a1a271a3213240613021306120a29642b521a3924376a2a32132402130b296a29642b592433240b29642b5a9b39243324093b863b8b29642969243b3416480b340324093b860b8b1a7b0a48473b741b341a0318470427032708740b340b14063207043b041a0414031
private theorem box13172_3_gram11_checked : box13172_3_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box13172_3_gram11_run (by decide +kernel)

def box13172_3_gram5 : Tree 12 := .split 0 0x0 3 4 (63937605559042) box13172_3_gram6 box13172_3_gram11
private theorem box13172_3_gram5_checked : box13172_3_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_3_gram5_run box13172_3_gram5_left_eq box13172_3_gram5_right_eq box13172_3_gram6_checked box13172_3_gram11_checked

def box13172_3_gram1 : Tree 12 := .split 3 0xa57454baa574 3 10 (-114061687392137) box13172_3_gram2 box13172_3_gram5
private theorem box13172_3_gram1_checked : box13172_3_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_3_gram1_run box13172_3_gram1_left_eq box13172_3_gram1_right_eq box13172_3_gram2_checked box13172_3_gram5_checked

private def box13172_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_3_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_3_gram12_run0 : Option (Grid 12) := box13172_3_gram12_run0Rows.map Grid.ofRows
private theorem box13172_3_gram12_run0_eq : (box13172_3_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_3_gram12_run0 := by decide +kernel

private theorem box13172_3_gram12_run : box13172_3_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_3_gram12_run0 :=
  box13172_3_gram12_run0_eq

def box13172_3_gram12 : Tree 12 := .close 1 0x3041
private theorem box13172_3_gram12_checked : box13172_3_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_3_gram12_run (by decide +kernel)

def box13172_3_gram0 : Tree 12 := .split 14 0x42b560b8b2969286b0864271213086b964b942a7a9b6a276b0853270 3 4 (111046945961443) box13172_3_gram1 box13172_3_gram12
private theorem box13172_3_gram0_checked : box13172_3_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_3_start = true :=
  Tree.checkToFrom_split_eq box13172_3_gram0_run box13172_3_gram0_left_eq box13172_3_gram0_right_eq box13172_3_gram1_checked box13172_3_gram12_checked

def box13172_3 : CoherenceTree 12 := .box box13172_3_gram0

theorem box13172_3_checked : box13172_3.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box13172_3_gram0)
    box13172_3_start_eq box13172_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
