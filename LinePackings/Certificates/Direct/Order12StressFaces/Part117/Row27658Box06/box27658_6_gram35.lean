module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_6_gram35_run : box27658_6_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram1_right

private def box27658_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram1_right 0 0 0 7 (101072408403544) false).map Grid.toRows)
private def box27658_6_gram35_left : Option (Grid 12) := box27658_6_gram35_leftRows.map Grid.ofRows
private theorem box27658_6_gram35_left_eq : splitChild? row27658Orientation.signs box27658_6_gram1_right 0 0 0 7 (101072408403544) false = box27658_6_gram35_left := by decide +kernel

private def box27658_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram1_right 0 0 0 7 (101072408403544) true).map Grid.toRows)
private def box27658_6_gram35_right : Option (Grid 12) := box27658_6_gram35_rightRows.map Grid.ofRows
private theorem box27658_6_gram35_right_eq : splitChild? row27658Orientation.signs box27658_6_gram1_right 0 0 0 7 (101072408403544) true = box27658_6_gram35_right := by decide +kernel

private theorem box27658_6_gram36_run : box27658_6_gram35_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram35_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram35_left

private def box27658_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram35_left 0 0 0 7 (91311333643861) false).map Grid.toRows)
private def box27658_6_gram36_left : Option (Grid 12) := box27658_6_gram36_leftRows.map Grid.ofRows
private theorem box27658_6_gram36_left_eq : splitChild? row27658Orientation.signs box27658_6_gram35_left 0 0 0 7 (91311333643861) false = box27658_6_gram36_left := by decide +kernel

private def box27658_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram35_left 0 0 0 7 (91311333643861) true).map Grid.toRows)
private def box27658_6_gram36_right : Option (Grid 12) := box27658_6_gram36_rightRows.map Grid.ofRows
private theorem box27658_6_gram36_right_eq : splitChild? row27658Orientation.signs box27658_6_gram35_left 0 0 0 7 (91311333643861) true = box27658_6_gram36_right := by decide +kernel

private def box27658_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram36_left.bind (run row27658Orientation.signs 32 0xa9b6b6a5a3514051427065baa165b59365735273907360735073763261324251954065ba63979740b59390735341403197409540437553414031b384957361732173507376325471437150714370327071307310))).map Grid.toRows)
private def box27658_6_gram37_run0 : Option (Grid 12) := box27658_6_gram37_run0Rows.map Grid.ofRows
private theorem box27658_6_gram37_run0_eq : (box27658_6_gram36_left.bind (run row27658Orientation.signs 32 0xa9b6b6a5a3514051427065baa165b59365735273907360735073763261324251954065ba63979740b59390735341403197409540437553414031b384957361732173507376325471437150714370327071307310)) = box27658_6_gram37_run0 := by decide +kernel

private def box27658_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram37_run0.bind (run row27658Orientation.signs 10 0xa9b6b6a5a3514051427065baa165b59365735273))).map Grid.toRows)
private def box27658_6_gram37_run32 : Option (Grid 12) := box27658_6_gram37_run32Rows.map Grid.ofRows
private theorem box27658_6_gram37_run32_eq : (box27658_6_gram37_run0.bind (run row27658Orientation.signs 10 0xa9b6b6a5a3514051427065baa165b59365735273)) = box27658_6_gram37_run32 := by decide +kernel

private theorem box27658_6_gram37_run : box27658_6_gram36_left.bind (run row27658Orientation.signs 42 0xa9b6b6a5a3514051427065baa165b59365735273907360735073763261324251954065ba63979740b59390735341403197409540437553414031b384957361732173507376325471437150714370327071307310) = box27658_6_gram37_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xa9b6b6a5a3514051427065baa165b59365735273907360735073763261324251954065ba63979740b59390735341403197409540437553414031b384957361732173507376325471437150714370327071307310 box27658_6_gram37_run0_eq (box27658_6_gram37_run32_eq)

private def box27658_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram37_run32 0 0 1 7 (-120394129360350) false).map Grid.toRows)
private def box27658_6_gram37_left : Option (Grid 12) := box27658_6_gram37_leftRows.map Grid.ofRows
private theorem box27658_6_gram37_left_eq : splitChild? row27658Orientation.signs box27658_6_gram37_run32 0 0 1 7 (-120394129360350) false = box27658_6_gram37_left := by decide +kernel

private def box27658_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram37_run32 0 0 1 7 (-120394129360350) true).map Grid.toRows)
private def box27658_6_gram37_right : Option (Grid 12) := box27658_6_gram37_rightRows.map Grid.ofRows
private theorem box27658_6_gram37_right_eq : splitChild? row27658Orientation.signs box27658_6_gram37_run32 0 0 1 7 (-120394129360350) true = box27658_6_gram37_right := by decide +kernel

private def box27658_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram37_left.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_6_gram38_run0 : Option (Grid 12) := box27658_6_gram38_run0Rows.map Grid.ofRows
private theorem box27658_6_gram38_run0_eq : (box27658_6_gram37_left.bind (run row27658Orientation.signs 1 0x3071)) = box27658_6_gram38_run0 := by decide +kernel

private theorem box27658_6_gram38_run : box27658_6_gram37_left.bind (run row27658Orientation.signs 1 0x3071) = box27658_6_gram38_run0 :=
  box27658_6_gram38_run0_eq

def box27658_6_gram38 : Tree 12 := .close 1 0x3071
private theorem box27658_6_gram38_checked : box27658_6_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram38_run (by decide +kernel)

private def box27658_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram37_right.bind (run row27658Orientation.signs 32 0xa296a97676a5a975926565a3a763a753a2539253a352a32197409540a3b9a9b6a296b6a5a165b59365735273925353414031a9509540b3842174a062547143715071))).map Grid.toRows)
private def box27658_6_gram39_run0 : Option (Grid 12) := box27658_6_gram39_run0Rows.map Grid.ofRows
private theorem box27658_6_gram39_run0_eq : (box27658_6_gram37_right.bind (run row27658Orientation.signs 32 0xa296a97676a5a975926565a3a763a753a2539253a352a32197409540a3b9a9b6a296b6a5a165b59365735273925353414031a9509540b3842174a062547143715071)) = box27658_6_gram39_run0 := by decide +kernel

private def box27658_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram39_run0.bind (run row27658Orientation.signs 1 0xa296))).map Grid.toRows)
private def box27658_6_gram39_run32 : Option (Grid 12) := box27658_6_gram39_run32Rows.map Grid.ofRows
private theorem box27658_6_gram39_run32_eq : (box27658_6_gram39_run0.bind (run row27658Orientation.signs 1 0xa296)) = box27658_6_gram39_run32 := by decide +kernel

private theorem box27658_6_gram39_run : box27658_6_gram37_right.bind (run row27658Orientation.signs 33 0xa296a97676a5a975926565a3a763a753a2539253a352a32197409540a3b9a9b6a296b6a5a165b59365735273925353414031a9509540b3842174a062547143715071) = box27658_6_gram39_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xa296a97676a5a975926565a3a763a753a2539253a352a32197409540a3b9a9b6a296b6a5a165b59365735273925353414031a9509540b3842174a062547143715071 box27658_6_gram39_run0_eq (box27658_6_gram39_run32_eq)

def box27658_6_gram39 : Tree 12 := .close 33 0xa296a97676a5a975926565a3a763a753a2539253a352a32197409540a3b9a9b6a296b6a5a165b59365735273925353414031a9509540b3842174a062547143715071
private theorem box27658_6_gram39_checked : box27658_6_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram39_run (by decide +kernel)

def box27658_6_gram37 : Tree 12 := .split 42 0xa9b6b6a5a3514051427065baa165b59365735273907360735073763261324251954065ba63979740b59390735341403197409540437553414031b384957361732173507376325471437150714370327071307310 1 7 (-120394129360350) box27658_6_gram38 box27658_6_gram39
private theorem box27658_6_gram37_checked : box27658_6_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram37_run box27658_6_gram37_left_eq box27658_6_gram37_right_eq box27658_6_gram38_checked box27658_6_gram39_checked

private def box27658_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram36_right.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_6_gram40_run0 : Option (Grid 12) := box27658_6_gram40_run0Rows.map Grid.ofRows
private theorem box27658_6_gram40_run0_eq : (box27658_6_gram36_right.bind (run row27658Orientation.signs 1 0x7310)) = box27658_6_gram40_run0 := by decide +kernel

private theorem box27658_6_gram40_run : box27658_6_gram36_right.bind (run row27658Orientation.signs 1 0x7310) = box27658_6_gram40_run0 :=
  box27658_6_gram40_run0_eq

def box27658_6_gram40 : Tree 12 := .close 1 0x7310
private theorem box27658_6_gram40_checked : box27658_6_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram40_run (by decide +kernel)

def box27658_6_gram36 : Tree 12 := .split 0 0x0 0 7 (91311333643861) box27658_6_gram37 box27658_6_gram40
private theorem box27658_6_gram36_checked : box27658_6_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram36_run box27658_6_gram36_left_eq box27658_6_gram36_right_eq box27658_6_gram37_checked box27658_6_gram40_checked

private def box27658_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram35_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_6_gram41_run0 : Option (Grid 12) := box27658_6_gram41_run0Rows.map Grid.ofRows
private theorem box27658_6_gram41_run0_eq : (box27658_6_gram35_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_6_gram41_run0 := by decide +kernel

private theorem box27658_6_gram41_run : box27658_6_gram35_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_6_gram41_run0 :=
  box27658_6_gram41_run0_eq

def box27658_6_gram41 : Tree 12 := .close 1 0x7210
private theorem box27658_6_gram41_checked : box27658_6_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram41_run (by decide +kernel)

def box27658_6_gram35 : Tree 12 := .split 0 0x0 0 7 (101072408403544) box27658_6_gram36 box27658_6_gram41
theorem box27658_6_gram35_checked : box27658_6_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram35_run box27658_6_gram35_left_eq box27658_6_gram35_right_eq box27658_6_gram36_checked box27658_6_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
