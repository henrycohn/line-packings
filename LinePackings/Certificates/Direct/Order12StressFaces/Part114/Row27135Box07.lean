module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27135_7_start : Option (Grid 12) := box27135_7_startRows.map Grid.ofRows
private theorem box27135_7_start_eq : (some (angleStart row27135Pattern row27135Cuts (206373934487043, 206743370393976))) = box27135_7_start := by decide +kernel

private def box27135_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130))).map Grid.toRows)
private def box27135_7_gram0_run0 : Option (Grid 12) := box27135_7_gram0_run0Rows.map Grid.ofRows
private theorem box27135_7_gram0_run0_eq : (box27135_7_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130)) = box27135_7_gram0_run0 := by decide +kernel

private theorem box27135_7_gram0_run : box27135_7_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130) = box27135_7_gram0_run0 :=
  box27135_7_gram0_run0_eq

private def box27135_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram0_run0 0 0 0 9 (-69833007377776) false).map Grid.toRows)
private def box27135_7_gram0_left : Option (Grid 12) := box27135_7_gram0_leftRows.map Grid.ofRows
private theorem box27135_7_gram0_left_eq : splitChild? row27135Orientation.signs box27135_7_gram0_run0 0 0 0 9 (-69833007377776) false = box27135_7_gram0_left := by decide +kernel

private def box27135_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram0_run0 0 0 0 9 (-69833007377776) true).map Grid.toRows)
private def box27135_7_gram0_right : Option (Grid 12) := box27135_7_gram0_rightRows.map Grid.ofRows
private theorem box27135_7_gram0_right_eq : splitChild? row27135Orientation.signs box27135_7_gram0_run0 0 0 0 9 (-69833007377776) true = box27135_7_gram0_right := by decide +kernel

private theorem box27135_7_gram1_run : box27135_7_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_7_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_7_gram0_left

private def box27135_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram0_left 0 0 4 6 (-98352620757527) false).map Grid.toRows)
private def box27135_7_gram1_left : Option (Grid 12) := box27135_7_gram1_leftRows.map Grid.ofRows
private theorem box27135_7_gram1_left_eq : splitChild? row27135Orientation.signs box27135_7_gram0_left 0 0 4 6 (-98352620757527) false = box27135_7_gram1_left := by decide +kernel

private def box27135_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram0_left 0 0 4 6 (-98352620757527) true).map Grid.toRows)
private def box27135_7_gram1_right : Option (Grid 12) := box27135_7_gram1_rightRows.map Grid.ofRows
private theorem box27135_7_gram1_right_eq : splitChild? row27135Orientation.signs box27135_7_gram0_left 0 0 4 6 (-98352620757527) true = box27135_7_gram1_right := by decide +kernel

private def box27135_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram1_left.bind (run row27135Orientation.signs 11 0x742042a64296a694706464a992a676a4a69464a9a694))).map Grid.toRows)
private def box27135_7_gram2_run0 : Option (Grid 12) := box27135_7_gram2_run0Rows.map Grid.ofRows
private theorem box27135_7_gram2_run0_eq : (box27135_7_gram1_left.bind (run row27135Orientation.signs 11 0x742042a64296a694706464a992a676a4a69464a9a694)) = box27135_7_gram2_run0 := by decide +kernel

private theorem box27135_7_gram2_run : box27135_7_gram1_left.bind (run row27135Orientation.signs 11 0x742042a64296a694706464a992a676a4a69464a9a694) = box27135_7_gram2_run0 :=
  box27135_7_gram2_run0_eq

def box27135_7_gram2 : Tree 12 := .close 11 0x742042a64296a694706464a992a676a4a69464a9a694
private theorem box27135_7_gram2_checked : box27135_7_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram2_run (by decide +kernel)

private theorem box27135_7_gram3_run : box27135_7_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_7_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_7_gram1_right

private def box27135_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram1_right 0 0 0 9 (-119405401020972) false).map Grid.toRows)
private def box27135_7_gram3_left : Option (Grid 12) := box27135_7_gram3_leftRows.map Grid.ofRows
private theorem box27135_7_gram3_left_eq : splitChild? row27135Orientation.signs box27135_7_gram1_right 0 0 0 9 (-119405401020972) false = box27135_7_gram3_left := by decide +kernel

private def box27135_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram1_right 0 0 0 9 (-119405401020972) true).map Grid.toRows)
private def box27135_7_gram3_right : Option (Grid 12) := box27135_7_gram3_rightRows.map Grid.ofRows
private theorem box27135_7_gram3_right_eq : splitChild? row27135Orientation.signs box27135_7_gram1_right 0 0 0 9 (-119405401020972) true = box27135_7_gram3_right := by decide +kernel

private def box27135_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_7_gram4_run0 : Option (Grid 12) := box27135_7_gram4_run0Rows.map Grid.ofRows
private theorem box27135_7_gram4_run0_eq : (box27135_7_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_7_gram4_run0 := by decide +kernel

private theorem box27135_7_gram4_run : box27135_7_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_7_gram4_run0 :=
  box27135_7_gram4_run0_eq

private def box27135_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram4_run0 0 0 4 6 (-59749611115154) false).map Grid.toRows)
private def box27135_7_gram4_left : Option (Grid 12) := box27135_7_gram4_leftRows.map Grid.ofRows
private theorem box27135_7_gram4_left_eq : splitChild? row27135Orientation.signs box27135_7_gram4_run0 0 0 4 6 (-59749611115154) false = box27135_7_gram4_left := by decide +kernel

private def box27135_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram4_run0 0 0 4 6 (-59749611115154) true).map Grid.toRows)
private def box27135_7_gram4_right : Option (Grid 12) := box27135_7_gram4_rightRows.map Grid.ofRows
private theorem box27135_7_gram4_right_eq : splitChild? row27135Orientation.signs box27135_7_gram4_run0 0 0 4 6 (-59749611115154) true = box27135_7_gram4_right := by decide +kernel

private theorem box27135_7_gram5_run : box27135_7_gram4_left.bind (run row27135Orientation.signs 0 0x0) = box27135_7_gram4_left :=
  run_from_zero row27135Orientation.signs 0 box27135_7_gram4_left

private def box27135_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram4_left 0 0 4 6 (-79051115936341) false).map Grid.toRows)
private def box27135_7_gram5_left : Option (Grid 12) := box27135_7_gram5_leftRows.map Grid.ofRows
private theorem box27135_7_gram5_left_eq : splitChild? row27135Orientation.signs box27135_7_gram4_left 0 0 4 6 (-79051115936341) false = box27135_7_gram5_left := by decide +kernel

private def box27135_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram4_left 0 0 4 6 (-79051115936341) true).map Grid.toRows)
private def box27135_7_gram5_right : Option (Grid 12) := box27135_7_gram5_rightRows.map Grid.ofRows
private theorem box27135_7_gram5_right_eq : splitChild? row27135Orientation.signs box27135_7_gram4_left 0 0 4 6 (-79051115936341) true = box27135_7_gram5_right := by decide +kernel

private def box27135_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_7_gram6_run0 : Option (Grid 12) := box27135_7_gram6_run0Rows.map Grid.ofRows
private theorem box27135_7_gram6_run0_eq : (box27135_7_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_7_gram6_run0 := by decide +kernel

private theorem box27135_7_gram6_run : box27135_7_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_7_gram6_run0 :=
  box27135_7_gram6_run0_eq

def box27135_7_gram6 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_7_gram6_checked : box27135_7_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram6_run (by decide +kernel)

private def box27135_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094))).map Grid.toRows)
private def box27135_7_gram7_run0 : Option (Grid 12) := box27135_7_gram7_run0Rows.map Grid.ofRows
private theorem box27135_7_gram7_run0_eq : (box27135_7_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094)) = box27135_7_gram7_run0 := by decide +kernel

private theorem box27135_7_gram7_run : box27135_7_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094) = box27135_7_gram7_run0 :=
  box27135_7_gram7_run0_eq

def box27135_7_gram7 : Tree 12 := .close 4 0x906292a6a6946094
private theorem box27135_7_gram7_checked : box27135_7_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram7_run (by decide +kernel)

def box27135_7_gram5 : Tree 12 := .split 0 0x0 4 6 (-79051115936341) box27135_7_gram6 box27135_7_gram7
private theorem box27135_7_gram5_checked : box27135_7_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_7_gram5_run box27135_7_gram5_left_eq box27135_7_gram5_right_eq box27135_7_gram6_checked box27135_7_gram7_checked

private def box27135_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram4_right.bind (run row27135Orientation.signs 3 0xa69461946094))).map Grid.toRows)
private def box27135_7_gram8_run0 : Option (Grid 12) := box27135_7_gram8_run0Rows.map Grid.ofRows
private theorem box27135_7_gram8_run0_eq : (box27135_7_gram4_right.bind (run row27135Orientation.signs 3 0xa69461946094)) = box27135_7_gram8_run0 := by decide +kernel

private theorem box27135_7_gram8_run : box27135_7_gram4_right.bind (run row27135Orientation.signs 3 0xa69461946094) = box27135_7_gram8_run0 :=
  box27135_7_gram8_run0_eq

private def box27135_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram8_run0 0 0 0 9 (-144104227083182) false).map Grid.toRows)
private def box27135_7_gram8_left : Option (Grid 12) := box27135_7_gram8_leftRows.map Grid.ofRows
private theorem box27135_7_gram8_left_eq : splitChild? row27135Orientation.signs box27135_7_gram8_run0 0 0 0 9 (-144104227083182) false = box27135_7_gram8_left := by decide +kernel

private def box27135_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram8_run0 0 0 0 9 (-144104227083182) true).map Grid.toRows)
private def box27135_7_gram8_right : Option (Grid 12) := box27135_7_gram8_rightRows.map Grid.ofRows
private theorem box27135_7_gram8_right_eq : splitChild? row27135Orientation.signs box27135_7_gram8_run0 0 0 0 9 (-144104227083182) true = box27135_7_gram8_right := by decide +kernel

private def box27135_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_7_gram9_run0 : Option (Grid 12) := box27135_7_gram9_run0Rows.map Grid.ofRows
private theorem box27135_7_gram9_run0_eq : (box27135_7_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_7_gram9_run0 := by decide +kernel

private theorem box27135_7_gram9_run : box27135_7_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_7_gram9_run0 :=
  box27135_7_gram9_run0_eq

def box27135_7_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_7_gram9_checked : box27135_7_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram9_run (by decide +kernel)

private def box27135_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram8_right.bind (run row27135Orientation.signs 6 0x6394a09495a3a19353919340))).map Grid.toRows)
private def box27135_7_gram10_run0 : Option (Grid 12) := box27135_7_gram10_run0Rows.map Grid.ofRows
private theorem box27135_7_gram10_run0_eq : (box27135_7_gram8_right.bind (run row27135Orientation.signs 6 0x6394a09495a3a19353919340)) = box27135_7_gram10_run0 := by decide +kernel

private theorem box27135_7_gram10_run : box27135_7_gram8_right.bind (run row27135Orientation.signs 6 0x6394a09495a3a19353919340) = box27135_7_gram10_run0 :=
  box27135_7_gram10_run0_eq

private def box27135_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram10_run0 0 0 4 6 (-40448106293967) false).map Grid.toRows)
private def box27135_7_gram10_left : Option (Grid 12) := box27135_7_gram10_leftRows.map Grid.ofRows
private theorem box27135_7_gram10_left_eq : splitChild? row27135Orientation.signs box27135_7_gram10_run0 0 0 4 6 (-40448106293967) false = box27135_7_gram10_left := by decide +kernel

private def box27135_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram10_run0 0 0 4 6 (-40448106293967) true).map Grid.toRows)
private def box27135_7_gram10_right : Option (Grid 12) := box27135_7_gram10_rightRows.map Grid.ofRows
private theorem box27135_7_gram10_right_eq : splitChild? row27135Orientation.signs box27135_7_gram10_run0 0 0 4 6 (-40448106293967) true = box27135_7_gram10_right := by decide +kernel

private def box27135_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram10_left.bind (run row27135Orientation.signs 32 0x40323241423142a032a0a2902190a26092503250a340914052b692a6a09465a352a3906253915091a26092a691a495a350a3a193a26353919340a1403210429691a4a094a364906221606340a140631092a661a4a694a064))).map Grid.toRows)
private def box27135_7_gram11_run0 : Option (Grid 12) := box27135_7_gram11_run0Rows.map Grid.ofRows
private theorem box27135_7_gram11_run0_eq : (box27135_7_gram10_left.bind (run row27135Orientation.signs 32 0x40323241423142a032a0a2902190a26092503250a340914052b692a6a09465a352a3906253915091a26092a691a495a350a3a193a26353919340a1403210429691a4a094a364906221606340a140631092a661a4a694a064)) = box27135_7_gram11_run0 := by decide +kernel

private def box27135_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram11_run0.bind (run row27135Orientation.signs 12 0x40323241423142a032a0a2902190a26092503250a3409140))).map Grid.toRows)
private def box27135_7_gram11_run32 : Option (Grid 12) := box27135_7_gram11_run32Rows.map Grid.ofRows
private theorem box27135_7_gram11_run32_eq : (box27135_7_gram11_run0.bind (run row27135Orientation.signs 12 0x40323241423142a032a0a2902190a26092503250a3409140)) = box27135_7_gram11_run32 := by decide +kernel

private theorem box27135_7_gram11_run : box27135_7_gram10_left.bind (run row27135Orientation.signs 44 0x40323241423142a032a0a2902190a26092503250a340914052b692a6a09465a352a3906253915091a26092a691a495a350a3a193a26353919340a1403210429691a4a094a364906221606340a140631092a661a4a694a064) = box27135_7_gram11_run32 :=
  run_from_eq row27135Orientation.signs 32 12 0x40323241423142a032a0a2902190a26092503250a340914052b692a6a09465a352a3906253915091a26092a691a495a350a3a193a26353919340a1403210429691a4a094a364906221606340a140631092a661a4a694a064 box27135_7_gram11_run0_eq (box27135_7_gram11_run32_eq)

def box27135_7_gram11 : Tree 12 := .close 44 0x40323241423142a032a0a2902190a26092503250a340914052b692a6a09465a352a3906253915091a26092a691a495a350a3a193a26353919340a1403210429691a4a094a364906221606340a140631092a661a4a694a064
private theorem box27135_7_gram11_checked : box27135_7_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram11_run (by decide +kernel)

private def box27135_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram10_right.bind (run row27135Orientation.signs 6 0x906292312160614061a46094))).map Grid.toRows)
private def box27135_7_gram12_run0 : Option (Grid 12) := box27135_7_gram12_run0Rows.map Grid.ofRows
private theorem box27135_7_gram12_run0_eq : (box27135_7_gram10_right.bind (run row27135Orientation.signs 6 0x906292312160614061a46094)) = box27135_7_gram12_run0 := by decide +kernel

private theorem box27135_7_gram12_run : box27135_7_gram10_right.bind (run row27135Orientation.signs 6 0x906292312160614061a46094) = box27135_7_gram12_run0 :=
  box27135_7_gram12_run0_eq

def box27135_7_gram12 : Tree 12 := .close 6 0x906292312160614061a46094
private theorem box27135_7_gram12_checked : box27135_7_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram12_run (by decide +kernel)

def box27135_7_gram10 : Tree 12 := .split 6 0x6394a09495a3a19353919340 4 6 (-40448106293967) box27135_7_gram11 box27135_7_gram12
private theorem box27135_7_gram10_checked : box27135_7_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram10_run box27135_7_gram10_left_eq box27135_7_gram10_right_eq box27135_7_gram11_checked box27135_7_gram12_checked

def box27135_7_gram8 : Tree 12 := .split 3 0xa69461946094 0 9 (-144104227083182) box27135_7_gram9 box27135_7_gram10
private theorem box27135_7_gram8_checked : box27135_7_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram8_run box27135_7_gram8_left_eq box27135_7_gram8_right_eq box27135_7_gram9_checked box27135_7_gram10_checked

def box27135_7_gram4 : Tree 12 := .split 1 0x6094 4 6 (-59749611115154) box27135_7_gram5 box27135_7_gram8
private theorem box27135_7_gram4_checked : box27135_7_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_7_gram4_run box27135_7_gram4_left_eq box27135_7_gram4_right_eq box27135_7_gram5_checked box27135_7_gram8_checked

private def box27135_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491))).map Grid.toRows)
private def box27135_7_gram13_run0 : Option (Grid 12) := box27135_7_gram13_run0Rows.map Grid.ofRows
private theorem box27135_7_gram13_run0_eq : (box27135_7_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491)) = box27135_7_gram13_run0 := by decide +kernel

private theorem box27135_7_gram13_run : box27135_7_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491) = box27135_7_gram13_run0 :=
  box27135_7_gram13_run0_eq

private def box27135_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram13_run0 0 0 4 6 (-59749611115154) false).map Grid.toRows)
private def box27135_7_gram13_left : Option (Grid 12) := box27135_7_gram13_leftRows.map Grid.ofRows
private theorem box27135_7_gram13_left_eq : splitChild? row27135Orientation.signs box27135_7_gram13_run0 0 0 4 6 (-59749611115154) false = box27135_7_gram13_left := by decide +kernel

private def box27135_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram13_run0 0 0 4 6 (-59749611115154) true).map Grid.toRows)
private def box27135_7_gram13_right : Option (Grid 12) := box27135_7_gram13_rightRows.map Grid.ofRows
private theorem box27135_7_gram13_right_eq : splitChild? row27135Orientation.signs box27135_7_gram13_run0 0 0 4 6 (-59749611115154) true = box27135_7_gram13_right := by decide +kernel

private def box27135_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram13_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_7_gram14_run0 : Option (Grid 12) := box27135_7_gram14_run0Rows.map Grid.ofRows
private theorem box27135_7_gram14_run0_eq : (box27135_7_gram13_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_7_gram14_run0 := by decide +kernel

private theorem box27135_7_gram14_run : box27135_7_gram13_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_7_gram14_run0 :=
  box27135_7_gram14_run0_eq

private def box27135_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram14_run0 0 0 0 9 (-94619204199374) false).map Grid.toRows)
private def box27135_7_gram14_left : Option (Grid 12) := box27135_7_gram14_leftRows.map Grid.ofRows
private theorem box27135_7_gram14_left_eq : splitChild? row27135Orientation.signs box27135_7_gram14_run0 0 0 0 9 (-94619204199374) false = box27135_7_gram14_left := by decide +kernel

private def box27135_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram14_run0 0 0 0 9 (-94619204199374) true).map Grid.toRows)
private def box27135_7_gram14_right : Option (Grid 12) := box27135_7_gram14_rightRows.map Grid.ofRows
private theorem box27135_7_gram14_right_eq : splitChild? row27135Orientation.signs box27135_7_gram14_run0 0 0 0 9 (-94619204199374) true = box27135_7_gram14_right := by decide +kernel

private def box27135_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140))).map Grid.toRows)
private def box27135_7_gram15_run0 : Option (Grid 12) := box27135_7_gram15_run0Rows.map Grid.ofRows
private theorem box27135_7_gram15_run0_eq : (box27135_7_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140)) = box27135_7_gram15_run0 := by decide +kernel

private theorem box27135_7_gram15_run : box27135_7_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140) = box27135_7_gram15_run0 :=
  box27135_7_gram15_run0_eq

private def box27135_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram15_run0 0 0 4 6 (-79051115936341) false).map Grid.toRows)
private def box27135_7_gram15_left : Option (Grid 12) := box27135_7_gram15_leftRows.map Grid.ofRows
private theorem box27135_7_gram15_left_eq : splitChild? row27135Orientation.signs box27135_7_gram15_run0 0 0 4 6 (-79051115936341) false = box27135_7_gram15_left := by decide +kernel

private def box27135_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram15_run0 0 0 4 6 (-79051115936341) true).map Grid.toRows)
private def box27135_7_gram15_right : Option (Grid 12) := box27135_7_gram15_rightRows.map Grid.ofRows
private theorem box27135_7_gram15_right_eq : splitChild? row27135Orientation.signs box27135_7_gram15_run0 0 0 4 6 (-79051115936341) true = box27135_7_gram15_right := by decide +kernel

private def box27135_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram15_left.bind (run row27135Orientation.signs 8 0xa670764070a997a676a4a69460946043))).map Grid.toRows)
private def box27135_7_gram16_run0 : Option (Grid 12) := box27135_7_gram16_run0Rows.map Grid.ofRows
private theorem box27135_7_gram16_run0_eq : (box27135_7_gram15_left.bind (run row27135Orientation.signs 8 0xa670764070a997a676a4a69460946043)) = box27135_7_gram16_run0 := by decide +kernel

private theorem box27135_7_gram16_run : box27135_7_gram15_left.bind (run row27135Orientation.signs 8 0xa670764070a997a676a4a69460946043) = box27135_7_gram16_run0 :=
  box27135_7_gram16_run0_eq

def box27135_7_gram16 : Tree 12 := .close 8 0xa670764070a997a676a4a69460946043
private theorem box27135_7_gram16_checked : box27135_7_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram16_run (by decide +kernel)

private def box27135_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram15_right.bind (run row27135Orientation.signs 4 0x906292a660946043))).map Grid.toRows)
private def box27135_7_gram17_run0 : Option (Grid 12) := box27135_7_gram17_run0Rows.map Grid.ofRows
private theorem box27135_7_gram17_run0_eq : (box27135_7_gram15_right.bind (run row27135Orientation.signs 4 0x906292a660946043)) = box27135_7_gram17_run0 := by decide +kernel

private theorem box27135_7_gram17_run : box27135_7_gram15_right.bind (run row27135Orientation.signs 4 0x906292a660946043) = box27135_7_gram17_run0 :=
  box27135_7_gram17_run0_eq

def box27135_7_gram17 : Tree 12 := .close 4 0x906292a660946043
private theorem box27135_7_gram17_checked : box27135_7_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram17_run (by decide +kernel)

def box27135_7_gram15 : Tree 12 := .split 5 0x639493409310a0949140 4 6 (-79051115936341) box27135_7_gram16 box27135_7_gram17
private theorem box27135_7_gram15_checked : box27135_7_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27135_7_gram15_run box27135_7_gram15_left_eq box27135_7_gram15_right_eq box27135_7_gram16_checked box27135_7_gram17_checked

private def box27135_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram14_right.bind (run row27135Orientation.signs 17 0x60a770a660946074706476a2a2313250a140521052b665a460a4a094509154909140))).map Grid.toRows)
private def box27135_7_gram18_run0 : Option (Grid 12) := box27135_7_gram18_run0Rows.map Grid.ofRows
private theorem box27135_7_gram18_run0_eq : (box27135_7_gram14_right.bind (run row27135Orientation.signs 17 0x60a770a660946074706476a2a2313250a140521052b665a460a4a094509154909140)) = box27135_7_gram18_run0 := by decide +kernel

private theorem box27135_7_gram18_run : box27135_7_gram14_right.bind (run row27135Orientation.signs 17 0x60a770a660946074706476a2a2313250a140521052b665a460a4a094509154909140) = box27135_7_gram18_run0 :=
  box27135_7_gram18_run0_eq

def box27135_7_gram18 : Tree 12 := .close 17 0x60a770a660946074706476a2a2313250a140521052b665a460a4a094509154909140
private theorem box27135_7_gram18_checked : box27135_7_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram18_run (by decide +kernel)

def box27135_7_gram14 : Tree 12 := .split 1 0xa694 0 9 (-94619204199374) box27135_7_gram15 box27135_7_gram18
private theorem box27135_7_gram14_checked : box27135_7_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_7_gram14_run box27135_7_gram14_left_eq box27135_7_gram14_right_eq box27135_7_gram15_checked box27135_7_gram18_checked

private theorem box27135_7_gram19_run : box27135_7_gram13_right.bind (run row27135Orientation.signs 0 0x0) = box27135_7_gram13_right :=
  run_from_zero row27135Orientation.signs 0 box27135_7_gram13_right

private def box27135_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram13_right 0 0 0 9 (-94619204199374) false).map Grid.toRows)
private def box27135_7_gram19_left : Option (Grid 12) := box27135_7_gram19_leftRows.map Grid.ofRows
private theorem box27135_7_gram19_left_eq : splitChild? row27135Orientation.signs box27135_7_gram13_right 0 0 0 9 (-94619204199374) false = box27135_7_gram19_left := by decide +kernel

private def box27135_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram13_right 0 0 0 9 (-94619204199374) true).map Grid.toRows)
private def box27135_7_gram19_right : Option (Grid 12) := box27135_7_gram19_rightRows.map Grid.ofRows
private theorem box27135_7_gram19_right_eq : splitChild? row27135Orientation.signs box27135_7_gram13_right 0 0 0 9 (-94619204199374) true = box27135_7_gram19_right := by decide +kernel

private def box27135_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram19_left.bind (run row27135Orientation.signs 9 0xa39493409310521060945391509193409140))).map Grid.toRows)
private def box27135_7_gram20_run0 : Option (Grid 12) := box27135_7_gram20_run0Rows.map Grid.ofRows
private theorem box27135_7_gram20_run0_eq : (box27135_7_gram19_left.bind (run row27135Orientation.signs 9 0xa39493409310521060945391509193409140)) = box27135_7_gram20_run0 := by decide +kernel

private theorem box27135_7_gram20_run : box27135_7_gram19_left.bind (run row27135Orientation.signs 9 0xa39493409310521060945391509193409140) = box27135_7_gram20_run0 :=
  box27135_7_gram20_run0_eq

private def box27135_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram20_run0 0 0 4 6 (-40448106293967) false).map Grid.toRows)
private def box27135_7_gram20_left : Option (Grid 12) := box27135_7_gram20_leftRows.map Grid.ofRows
private theorem box27135_7_gram20_left_eq : splitChild? row27135Orientation.signs box27135_7_gram20_run0 0 0 4 6 (-40448106293967) false = box27135_7_gram20_left := by decide +kernel

private def box27135_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram20_run0 0 0 4 6 (-40448106293967) true).map Grid.toRows)
private def box27135_7_gram20_right : Option (Grid 12) := box27135_7_gram20_rightRows.map Grid.ofRows
private theorem box27135_7_gram20_right_eq : splitChild? row27135Orientation.signs box27135_7_gram20_run0 0 0 4 6 (-40448106293967) true = box27135_7_gram20_right := by decide +kernel

private def box27135_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram20_left.bind (run row27135Orientation.signs 26 0x40214290219042609140423092103210609421439062429192503250521042969250213052b665a3325052b692a665a4a6946394))).map Grid.toRows)
private def box27135_7_gram21_run0 : Option (Grid 12) := box27135_7_gram21_run0Rows.map Grid.ofRows
private theorem box27135_7_gram21_run0_eq : (box27135_7_gram20_left.bind (run row27135Orientation.signs 26 0x40214290219042609140423092103210609421439062429192503250521042969250213052b665a3325052b692a665a4a6946394)) = box27135_7_gram21_run0 := by decide +kernel

private theorem box27135_7_gram21_run : box27135_7_gram20_left.bind (run row27135Orientation.signs 26 0x40214290219042609140423092103210609421439062429192503250521042969250213052b665a3325052b692a665a4a6946394) = box27135_7_gram21_run0 :=
  box27135_7_gram21_run0_eq

def box27135_7_gram21 : Tree 12 := .close 26 0x40214290219042609140423092103210609421439062429192503250521042969250213052b665a3325052b692a665a4a6946394
private theorem box27135_7_gram21_checked : box27135_7_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram21_run (by decide +kernel)

private def box27135_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram20_right.bind (run row27135Orientation.signs 5 0x52b67062a69460946540))).map Grid.toRows)
private def box27135_7_gram22_run0 : Option (Grid 12) := box27135_7_gram22_run0Rows.map Grid.ofRows
private theorem box27135_7_gram22_run0_eq : (box27135_7_gram20_right.bind (run row27135Orientation.signs 5 0x52b67062a69460946540)) = box27135_7_gram22_run0 := by decide +kernel

private theorem box27135_7_gram22_run : box27135_7_gram20_right.bind (run row27135Orientation.signs 5 0x52b67062a69460946540) = box27135_7_gram22_run0 :=
  box27135_7_gram22_run0_eq

private def box27135_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram22_run0 0 0 0 9 (-107012302610173) false).map Grid.toRows)
private def box27135_7_gram22_left : Option (Grid 12) := box27135_7_gram22_leftRows.map Grid.ofRows
private theorem box27135_7_gram22_left_eq : splitChild? row27135Orientation.signs box27135_7_gram22_run0 0 0 0 9 (-107012302610173) false = box27135_7_gram22_left := by decide +kernel

private def box27135_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram22_run0 0 0 0 9 (-107012302610173) true).map Grid.toRows)
private def box27135_7_gram22_right : Option (Grid 12) := box27135_7_gram22_rightRows.map Grid.ofRows
private theorem box27135_7_gram22_right_eq : splitChild? row27135Orientation.signs box27135_7_gram22_run0 0 0 0 9 (-107012302610173) true = box27135_7_gram22_right := by decide +kernel

private def box27135_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram22_left.bind (run row27135Orientation.signs 16 0x90629250521052b695a365a3a69392535391509163406394609495a393409140))).map Grid.toRows)
private def box27135_7_gram23_run0 : Option (Grid 12) := box27135_7_gram23_run0Rows.map Grid.ofRows
private theorem box27135_7_gram23_run0_eq : (box27135_7_gram22_left.bind (run row27135Orientation.signs 16 0x90629250521052b695a365a3a69392535391509163406394609495a393409140)) = box27135_7_gram23_run0 := by decide +kernel

private theorem box27135_7_gram23_run : box27135_7_gram22_left.bind (run row27135Orientation.signs 16 0x90629250521052b695a365a3a69392535391509163406394609495a393409140) = box27135_7_gram23_run0 :=
  box27135_7_gram23_run0_eq

def box27135_7_gram23 : Tree 12 := .close 16 0x90629250521052b695a365a3a69392535391509163406394609495a393409140
private theorem box27135_7_gram23_checked : box27135_7_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram23_run (by decide +kernel)

private def box27135_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram22_right.bind (run row27135Orientation.signs 21 0x90a4a0727062a2313250521052b66074706465a3539150916340a140762070a4a3946394a09493409140))).map Grid.toRows)
private def box27135_7_gram24_run0 : Option (Grid 12) := box27135_7_gram24_run0Rows.map Grid.ofRows
private theorem box27135_7_gram24_run0_eq : (box27135_7_gram22_right.bind (run row27135Orientation.signs 21 0x90a4a0727062a2313250521052b66074706465a3539150916340a140762070a4a3946394a09493409140)) = box27135_7_gram24_run0 := by decide +kernel

private theorem box27135_7_gram24_run : box27135_7_gram22_right.bind (run row27135Orientation.signs 21 0x90a4a0727062a2313250521052b66074706465a3539150916340a140762070a4a3946394a09493409140) = box27135_7_gram24_run0 :=
  box27135_7_gram24_run0_eq

def box27135_7_gram24 : Tree 12 := .close 21 0x90a4a0727062a2313250521052b66074706465a3539150916340a140762070a4a3946394a09493409140
private theorem box27135_7_gram24_checked : box27135_7_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram24_run (by decide +kernel)

def box27135_7_gram22 : Tree 12 := .split 5 0x52b67062a69460946540 0 9 (-107012302610173) box27135_7_gram23 box27135_7_gram24
private theorem box27135_7_gram22_checked : box27135_7_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram22_run box27135_7_gram22_left_eq box27135_7_gram22_right_eq box27135_7_gram23_checked box27135_7_gram24_checked

def box27135_7_gram20 : Tree 12 := .split 9 0xa39493409310521060945391509193409140 4 6 (-40448106293967) box27135_7_gram21 box27135_7_gram22
private theorem box27135_7_gram20_checked : box27135_7_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27135_7_gram20_run box27135_7_gram20_left_eq box27135_7_gram20_right_eq box27135_7_gram21_checked box27135_7_gram22_checked

private def box27135_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram19_right.bind (run row27135Orientation.signs 13 0x52105091a14095a3a053534154a070a4a394a094934091409310))).map Grid.toRows)
private def box27135_7_gram25_run0 : Option (Grid 12) := box27135_7_gram25_run0Rows.map Grid.ofRows
private theorem box27135_7_gram25_run0_eq : (box27135_7_gram19_right.bind (run row27135Orientation.signs 13 0x52105091a14095a3a053534154a070a4a394a094934091409310)) = box27135_7_gram25_run0 := by decide +kernel

private theorem box27135_7_gram25_run : box27135_7_gram19_right.bind (run row27135Orientation.signs 13 0x52105091a14095a3a053534154a070a4a394a094934091409310) = box27135_7_gram25_run0 :=
  box27135_7_gram25_run0_eq

private def box27135_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram25_run0 0 0 4 6 (-40448106293967) false).map Grid.toRows)
private def box27135_7_gram25_left : Option (Grid 12) := box27135_7_gram25_leftRows.map Grid.ofRows
private theorem box27135_7_gram25_left_eq : splitChild? row27135Orientation.signs box27135_7_gram25_run0 0 0 4 6 (-40448106293967) false = box27135_7_gram25_left := by decide +kernel

private def box27135_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram25_run0 0 0 4 6 (-40448106293967) true).map Grid.toRows)
private def box27135_7_gram25_right : Option (Grid 12) := box27135_7_gram25_rightRows.map Grid.ofRows
private theorem box27135_7_gram25_right_eq : splitChild? row27135Orientation.signs box27135_7_gram25_run0 0 0 4 6 (-40448106293967) true = box27135_7_gram25_right := by decide +kernel

private def box27135_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram25_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694))).map Grid.toRows)
private def box27135_7_gram26_run0 : Option (Grid 12) := box27135_7_gram26_run0Rows.map Grid.ofRows
private theorem box27135_7_gram26_run0_eq : (box27135_7_gram25_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694)) = box27135_7_gram26_run0 := by decide +kernel

private theorem box27135_7_gram26_run : box27135_7_gram25_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694) = box27135_7_gram26_run0 :=
  box27135_7_gram26_run0_eq

def box27135_7_gram26 : Tree 12 := .close 11 0x20966094607476a2a2319250325060a952b665a4a694
private theorem box27135_7_gram26_checked : box27135_7_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram26_run (by decide +kernel)

private def box27135_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram25_right.bind (run row27135Orientation.signs 8 0x7064925352b6607465a3a69463946094))).map Grid.toRows)
private def box27135_7_gram27_run0 : Option (Grid 12) := box27135_7_gram27_run0Rows.map Grid.ofRows
private theorem box27135_7_gram27_run0_eq : (box27135_7_gram25_right.bind (run row27135Orientation.signs 8 0x7064925352b6607465a3a69463946094)) = box27135_7_gram27_run0 := by decide +kernel

private theorem box27135_7_gram27_run : box27135_7_gram25_right.bind (run row27135Orientation.signs 8 0x7064925352b6607465a3a69463946094) = box27135_7_gram27_run0 :=
  box27135_7_gram27_run0_eq

private def box27135_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram27_run0 0 0 0 9 (-82226105788575) false).map Grid.toRows)
private def box27135_7_gram27_left : Option (Grid 12) := box27135_7_gram27_leftRows.map Grid.ofRows
private theorem box27135_7_gram27_left_eq : splitChild? row27135Orientation.signs box27135_7_gram27_run0 0 0 0 9 (-82226105788575) false = box27135_7_gram27_left := by decide +kernel

private def box27135_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram27_run0 0 0 0 9 (-82226105788575) true).map Grid.toRows)
private def box27135_7_gram27_right : Option (Grid 12) := box27135_7_gram27_rightRows.map Grid.ofRows
private theorem box27135_7_gram27_right_eq : splitChild? row27135Orientation.signs box27135_7_gram27_run0 0 0 0 9 (-82226105788575) true = box27135_7_gram27_right := by decide +kernel

private def box27135_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram27_left.bind (run row27135Orientation.signs 5 0xa094a072a23121909140))).map Grid.toRows)
private def box27135_7_gram28_run0 : Option (Grid 12) := box27135_7_gram28_run0Rows.map Grid.ofRows
private theorem box27135_7_gram28_run0_eq : (box27135_7_gram27_left.bind (run row27135Orientation.signs 5 0xa094a072a23121909140)) = box27135_7_gram28_run0 := by decide +kernel

private theorem box27135_7_gram28_run : box27135_7_gram27_left.bind (run row27135Orientation.signs 5 0xa094a072a23121909140) = box27135_7_gram28_run0 :=
  box27135_7_gram28_run0_eq

def box27135_7_gram28 : Tree 12 := .close 5 0xa094a072a23121909140
private theorem box27135_7_gram28_checked : box27135_7_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram28_run (by decide +kernel)

private def box27135_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram27_right.bind (run row27135Orientation.signs 9 0xa072a2313250a140521070a4a09450919140))).map Grid.toRows)
private def box27135_7_gram29_run0 : Option (Grid 12) := box27135_7_gram29_run0Rows.map Grid.ofRows
private theorem box27135_7_gram29_run0_eq : (box27135_7_gram27_right.bind (run row27135Orientation.signs 9 0xa072a2313250a140521070a4a09450919140)) = box27135_7_gram29_run0 := by decide +kernel

private theorem box27135_7_gram29_run : box27135_7_gram27_right.bind (run row27135Orientation.signs 9 0xa072a2313250a140521070a4a09450919140) = box27135_7_gram29_run0 :=
  box27135_7_gram29_run0_eq

def box27135_7_gram29 : Tree 12 := .close 9 0xa072a2313250a140521070a4a09450919140
private theorem box27135_7_gram29_checked : box27135_7_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram29_run (by decide +kernel)

def box27135_7_gram27 : Tree 12 := .split 8 0x7064925352b6607465a3a69463946094 0 9 (-82226105788575) box27135_7_gram28 box27135_7_gram29
private theorem box27135_7_gram27_checked : box27135_7_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram27_run box27135_7_gram27_left_eq box27135_7_gram27_right_eq box27135_7_gram28_checked box27135_7_gram29_checked

def box27135_7_gram25 : Tree 12 := .split 13 0x52105091a14095a3a053534154a070a4a394a094934091409310 4 6 (-40448106293967) box27135_7_gram26 box27135_7_gram27
private theorem box27135_7_gram25_checked : box27135_7_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram25_run box27135_7_gram25_left_eq box27135_7_gram25_right_eq box27135_7_gram26_checked box27135_7_gram27_checked

def box27135_7_gram19 : Tree 12 := .split 0 0x0 0 9 (-94619204199374) box27135_7_gram20 box27135_7_gram25
private theorem box27135_7_gram19_checked : box27135_7_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram19_run box27135_7_gram19_left_eq box27135_7_gram19_right_eq box27135_7_gram20_checked box27135_7_gram25_checked

def box27135_7_gram13 : Tree 12 := .split 5 0x504154a0a09450435491 4 6 (-59749611115154) box27135_7_gram14 box27135_7_gram19
private theorem box27135_7_gram13_checked : box27135_7_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram13_run box27135_7_gram13_left_eq box27135_7_gram13_right_eq box27135_7_gram14_checked box27135_7_gram19_checked

def box27135_7_gram3 : Tree 12 := .split 0 0x0 0 9 (-119405401020972) box27135_7_gram4 box27135_7_gram13
private theorem box27135_7_gram3_checked : box27135_7_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram3_run box27135_7_gram3_left_eq box27135_7_gram3_right_eq box27135_7_gram4_checked box27135_7_gram13_checked

def box27135_7_gram1 : Tree 12 := .split 0 0x0 4 6 (-98352620757527) box27135_7_gram2 box27135_7_gram3
private theorem box27135_7_gram1_checked : box27135_7_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_7_gram1_run box27135_7_gram1_left_eq box27135_7_gram1_right_eq box27135_7_gram2_checked box27135_7_gram3_checked

private def box27135_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a053534195a090a5a0945041549090a5a09490a5a0945041549090a5a094a05350919310))).map Grid.toRows)
private def box27135_7_gram30_run0 : Option (Grid 12) := box27135_7_gram30_run0Rows.map Grid.ofRows
private theorem box27135_7_gram30_run0_eq : (box27135_7_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a053534195a090a5a0945041549090a5a09490a5a0945041549090a5a094a05350919310)) = box27135_7_gram30_run0 := by decide +kernel

private def box27135_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram30_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094))).map Grid.toRows)
private def box27135_7_gram30_run32 : Option (Grid 12) := box27135_7_gram30_run32Rows.map Grid.ofRows
private theorem box27135_7_gram30_run32_eq : (box27135_7_gram30_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094)) = box27135_7_gram30_run32 := by decide +kernel

private def box27135_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram30_run32.bind (run row27135Orientation.signs 3 0x90a5a394a094))).map Grid.toRows)
private def box27135_7_gram30_run64 : Option (Grid 12) := box27135_7_gram30_run64Rows.map Grid.ofRows
private theorem box27135_7_gram30_run64_eq : (box27135_7_gram30_run32.bind (run row27135Orientation.signs 3 0x90a5a394a094)) = box27135_7_gram30_run64 := by decide +kernel

private theorem box27135_7_gram30_run : box27135_7_gram0_right.bind (run row27135Orientation.signs 67 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a053534195a090a5a0945041549090a5a09490a5a0945041549090a5a094a05350919310) = box27135_7_gram30_run64 :=
  run_from_eq row27135Orientation.signs 32 35 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a053534195a090a5a0945041549090a5a09490a5a0945041549090a5a094a05350919310 box27135_7_gram30_run0_eq (run_from_eq row27135Orientation.signs 32 3 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094 box27135_7_gram30_run32_eq (box27135_7_gram30_run64_eq))

private def box27135_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram30_run64 0 0 4 6 (-98352620757527) false).map Grid.toRows)
private def box27135_7_gram30_left : Option (Grid 12) := box27135_7_gram30_leftRows.map Grid.ofRows
private theorem box27135_7_gram30_left_eq : splitChild? row27135Orientation.signs box27135_7_gram30_run64 0 0 4 6 (-98352620757527) false = box27135_7_gram30_left := by decide +kernel

private def box27135_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram30_run64 0 0 4 6 (-98352620757527) true).map Grid.toRows)
private def box27135_7_gram30_right : Option (Grid 12) := box27135_7_gram30_rightRows.map Grid.ofRows
private theorem box27135_7_gram30_right_eq : splitChild? row27135Orientation.signs box27135_7_gram30_run64 0 0 4 6 (-98352620757527) true = box27135_7_gram30_right := by decide +kernel

private def box27135_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_7_gram31_run0 : Option (Grid 12) := box27135_7_gram31_run0Rows.map Grid.ofRows
private theorem box27135_7_gram31_run0_eq : (box27135_7_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_7_gram31_run0 := by decide +kernel

private theorem box27135_7_gram31_run : box27135_7_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_7_gram31_run0 :=
  box27135_7_gram31_run0_eq

def box27135_7_gram31 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_7_gram31_checked : box27135_7_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram31_run (by decide +kernel)

private def box27135_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram30_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_7_gram32_run0 : Option (Grid 12) := box27135_7_gram32_run0Rows.map Grid.ofRows
private theorem box27135_7_gram32_run0_eq : (box27135_7_gram30_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_7_gram32_run0 := by decide +kernel

private def box27135_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram32_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053))).map Grid.toRows)
private def box27135_7_gram32_run32 : Option (Grid 12) := box27135_7_gram32_run32Rows.map Grid.ofRows
private theorem box27135_7_gram32_run32_eq : (box27135_7_gram32_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053)) = box27135_7_gram32_run32 := by decide +kernel

private def box27135_7_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram32_run32.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340))).map Grid.toRows)
private def box27135_7_gram32_run64 : Option (Grid 12) := box27135_7_gram32_run64Rows.map Grid.ofRows
private theorem box27135_7_gram32_run64_eq : (box27135_7_gram32_run32.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340)) = box27135_7_gram32_run64 := by decide +kernel

private def box27135_7_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram32_run64.bind (run row27135Orientation.signs 16 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a05490))).map Grid.toRows)
private def box27135_7_gram32_run96 : Option (Grid 12) := box27135_7_gram32_run96Rows.map Grid.ofRows
private theorem box27135_7_gram32_run96_eq : (box27135_7_gram32_run64.bind (run row27135Orientation.signs 16 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a05490)) = box27135_7_gram32_run96 := by decide +kernel

private theorem box27135_7_gram32_run : box27135_7_gram30_right.bind (run row27135Orientation.signs 112 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_7_gram32_run96 :=
  run_from_eq row27135Orientation.signs 32 80 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_7_gram32_run0_eq (run_from_eq row27135Orientation.signs 32 48 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053 box27135_7_gram32_run32_eq (run_from_eq row27135Orientation.signs 32 16 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340 box27135_7_gram32_run64_eq (box27135_7_gram32_run96_eq)))

private def box27135_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram32_run96 0 0 4 6 (-59749611115154) false).map Grid.toRows)
private def box27135_7_gram32_left : Option (Grid 12) := box27135_7_gram32_leftRows.map Grid.ofRows
private theorem box27135_7_gram32_left_eq : splitChild? row27135Orientation.signs box27135_7_gram32_run96 0 0 4 6 (-59749611115154) false = box27135_7_gram32_left := by decide +kernel

private def box27135_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_7_gram32_run96 0 0 4 6 (-59749611115154) true).map Grid.toRows)
private def box27135_7_gram32_right : Option (Grid 12) := box27135_7_gram32_rightRows.map Grid.ofRows
private theorem box27135_7_gram32_right_eq : splitChild? row27135Orientation.signs box27135_7_gram32_run96 0 0 4 6 (-59749611115154) true = box27135_7_gram32_right := by decide +kernel

private def box27135_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram32_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694))).map Grid.toRows)
private def box27135_7_gram33_run0 : Option (Grid 12) := box27135_7_gram33_run0Rows.map Grid.ofRows
private theorem box27135_7_gram33_run0_eq : (box27135_7_gram32_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694)) = box27135_7_gram33_run0 := by decide +kernel

private theorem box27135_7_gram33_run : box27135_7_gram32_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694) = box27135_7_gram33_run0 :=
  box27135_7_gram33_run0_eq

def box27135_7_gram33 : Tree 12 := .close 9 0xa072a2313250a140521052b665a470a4a694
private theorem box27135_7_gram33_checked : box27135_7_gram33.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box27135_7_gram33_run (by decide +kernel)

private def box27135_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram32_right.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a0535341504195a0659054909540934090a5a394a094a05360725341504195a054909540934090a570a4a394a094504195a0549095409340))).map Grid.toRows)
private def box27135_7_gram34_run0 : Option (Grid 12) := box27135_7_gram34_run0Rows.map Grid.ofRows
private theorem box27135_7_gram34_run0_eq : (box27135_7_gram32_right.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a0535341504195a0659054909540934090a5a394a094a05360725341504195a054909540934090a570a4a394a094504195a0549095409340)) = box27135_7_gram34_run0 := by decide +kernel

private def box27135_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_7_gram34_run0.bind (run row27135Orientation.signs 6 0xa072a2313250a140521050a9))).map Grid.toRows)
private def box27135_7_gram34_run32 : Option (Grid 12) := box27135_7_gram34_run32Rows.map Grid.ofRows
private theorem box27135_7_gram34_run32_eq : (box27135_7_gram34_run0.bind (run row27135Orientation.signs 6 0xa072a2313250a140521050a9)) = box27135_7_gram34_run32 := by decide +kernel

private theorem box27135_7_gram34_run : box27135_7_gram32_right.bind (run row27135Orientation.signs 38 0xa072a2313250a140521050a952b690a5a394a094a0535341504195a0659054909540934090a5a394a094a05360725341504195a054909540934090a570a4a394a094504195a0549095409340) = box27135_7_gram34_run32 :=
  run_from_eq row27135Orientation.signs 32 6 0xa072a2313250a140521050a952b690a5a394a094a0535341504195a0659054909540934090a5a394a094a05360725341504195a054909540934090a570a4a394a094504195a0549095409340 box27135_7_gram34_run0_eq (box27135_7_gram34_run32_eq)

def box27135_7_gram34 : Tree 12 := .close 38 0xa072a2313250a140521050a952b690a5a394a094a0535341504195a0659054909540934090a5a394a094a05360725341504195a054909540934090a570a4a394a094504195a0549095409340
private theorem box27135_7_gram34_checked : box27135_7_gram34.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box27135_7_gram34_run (by decide +kernel)

def box27135_7_gram32 : Tree 12 := .split 112 0x90a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 4 6 (-59749611115154) box27135_7_gram33 box27135_7_gram34
private theorem box27135_7_gram32_checked : box27135_7_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram32_run box27135_7_gram32_left_eq box27135_7_gram32_right_eq box27135_7_gram33_checked box27135_7_gram34_checked

def box27135_7_gram30 : Tree 12 := .split 67 0x90a5a394a094a0535341504195a0549090a5a094504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a053534195a090a5a0945041549090a5a09490a5a0945041549090a5a094a05350919310 4 6 (-98352620757527) box27135_7_gram31 box27135_7_gram32
private theorem box27135_7_gram30_checked : box27135_7_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_7_gram30_run box27135_7_gram30_left_eq box27135_7_gram30_right_eq box27135_7_gram31_checked box27135_7_gram32_checked

def box27135_7_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a9a04390412130 0 9 (-69833007377776) box27135_7_gram1 box27135_7_gram30
private theorem box27135_7_gram0_checked : box27135_7_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_7_start = true :=
  Tree.checkToFrom_split_eq box27135_7_gram0_run box27135_7_gram0_left_eq box27135_7_gram0_right_eq box27135_7_gram1_checked box27135_7_gram30_checked

def box27135_7 : CoherenceTree 12 := .box box27135_7_gram0

theorem box27135_7_checked : box27135_7.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27135_7_gram0)
    box27135_7_start_eq box27135_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
