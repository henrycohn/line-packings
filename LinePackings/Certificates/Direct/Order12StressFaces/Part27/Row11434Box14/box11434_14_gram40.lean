module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds

/-! # Gram checks for row 11434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram0_right.bind (run row11434Orientation.signs 5 0x97b68695976595647654))).map Grid.toRows)
private def box11434_14_gram40_run0 : Option (Grid 12) := box11434_14_gram40_run0Rows.map Grid.ofRows
private theorem box11434_14_gram40_run0_eq : (box11434_14_gram0_right.bind (run row11434Orientation.signs 5 0x97b68695976595647654)) = box11434_14_gram40_run0 := by decide +kernel

private theorem box11434_14_gram40_run : box11434_14_gram0_right.bind (run row11434Orientation.signs 5 0x97b68695976595647654) = box11434_14_gram40_run0 :=
  box11434_14_gram40_run0_eq

private def box11434_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram40_run0 0 0 5 9 (81516711778298) false).map Grid.toRows)
private def box11434_14_gram40_left : Option (Grid 12) := box11434_14_gram40_leftRows.map Grid.ofRows
private theorem box11434_14_gram40_left_eq : splitChild? row11434Orientation.signs box11434_14_gram40_run0 0 0 5 9 (81516711778298) false = box11434_14_gram40_left := by decide +kernel

private def box11434_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram40_run0 0 0 5 9 (81516711778298) true).map Grid.toRows)
private def box11434_14_gram40_right : Option (Grid 12) := box11434_14_gram40_rightRows.map Grid.ofRows
private theorem box11434_14_gram40_right_eq : splitChild? row11434Orientation.signs box11434_14_gram40_run0 0 0 5 9 (81516711778298) true = box11434_14_gram40_right := by decide +kernel

private def box11434_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram40_left.bind (run row11434Orientation.signs 3 0x82a6a26565b9))).map Grid.toRows)
private def box11434_14_gram41_run0 : Option (Grid 12) := box11434_14_gram41_run0Rows.map Grid.ofRows
private theorem box11434_14_gram41_run0_eq : (box11434_14_gram40_left.bind (run row11434Orientation.signs 3 0x82a6a26565b9)) = box11434_14_gram41_run0 := by decide +kernel

private theorem box11434_14_gram41_run : box11434_14_gram40_left.bind (run row11434Orientation.signs 3 0x82a6a26565b9) = box11434_14_gram41_run0 :=
  box11434_14_gram41_run0_eq

private def box11434_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram41_run0 0 0 5 9 (55147537018504) false).map Grid.toRows)
private def box11434_14_gram41_left : Option (Grid 12) := box11434_14_gram41_leftRows.map Grid.ofRows
private theorem box11434_14_gram41_left_eq : splitChild? row11434Orientation.signs box11434_14_gram41_run0 0 0 5 9 (55147537018504) false = box11434_14_gram41_left := by decide +kernel

private def box11434_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram41_run0 0 0 5 9 (55147537018504) true).map Grid.toRows)
private def box11434_14_gram41_right : Option (Grid 12) := box11434_14_gram41_rightRows.map Grid.ofRows
private theorem box11434_14_gram41_right_eq : splitChild? row11434Orientation.signs box11434_14_gram41_run0 0 0 5 9 (55147537018504) true = box11434_14_gram41_right := by decide +kernel

private theorem box11434_14_gram42_run : box11434_14_gram41_left.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram41_left :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram41_left

private def box11434_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram41_left 0 0 5 6 (133329356167972) false).map Grid.toRows)
private def box11434_14_gram42_left : Option (Grid 12) := box11434_14_gram42_leftRows.map Grid.ofRows
private theorem box11434_14_gram42_left_eq : splitChild? row11434Orientation.signs box11434_14_gram41_left 0 0 5 6 (133329356167972) false = box11434_14_gram42_left := by decide +kernel

private def box11434_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram41_left 0 0 5 6 (133329356167972) true).map Grid.toRows)
private def box11434_14_gram42_right : Option (Grid 12) := box11434_14_gram42_rightRows.map Grid.ofRows
private theorem box11434_14_gram42_right_eq : splitChild? row11434Orientation.signs box11434_14_gram41_left 0 0 5 6 (133329356167972) true = box11434_14_gram42_right := by decide +kernel

private def box11434_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram42_left.bind (run row11434Orientation.signs 3 0x879282a6a265))).map Grid.toRows)
private def box11434_14_gram43_run0 : Option (Grid 12) := box11434_14_gram43_run0Rows.map Grid.ofRows
private theorem box11434_14_gram43_run0_eq : (box11434_14_gram42_left.bind (run row11434Orientation.signs 3 0x879282a6a265)) = box11434_14_gram43_run0 := by decide +kernel

private theorem box11434_14_gram43_run : box11434_14_gram42_left.bind (run row11434Orientation.signs 3 0x879282a6a265) = box11434_14_gram43_run0 :=
  box11434_14_gram43_run0_eq

private def box11434_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram43_run0 0 0 5 9 (41962949638607) false).map Grid.toRows)
private def box11434_14_gram43_left : Option (Grid 12) := box11434_14_gram43_leftRows.map Grid.ofRows
private theorem box11434_14_gram43_left_eq : splitChild? row11434Orientation.signs box11434_14_gram43_run0 0 0 5 9 (41962949638607) false = box11434_14_gram43_left := by decide +kernel

private def box11434_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram43_run0 0 0 5 9 (41962949638607) true).map Grid.toRows)
private def box11434_14_gram43_right : Option (Grid 12) := box11434_14_gram43_rightRows.map Grid.ofRows
private theorem box11434_14_gram43_right_eq : splitChild? row11434Orientation.signs box11434_14_gram43_run0 0 0 5 9 (41962949638607) true = box11434_14_gram43_right := by decide +kernel

private def box11434_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram43_left.bind (run row11434Orientation.signs 19 0x823121303210218381722130321082ba2187ba968792a95282ba92a6ba96b2768295a965a952))).map Grid.toRows)
private def box11434_14_gram44_run0 : Option (Grid 12) := box11434_14_gram44_run0Rows.map Grid.ofRows
private theorem box11434_14_gram44_run0_eq : (box11434_14_gram43_left.bind (run row11434Orientation.signs 19 0x823121303210218381722130321082ba2187ba968792a95282ba92a6ba96b2768295a965a952)) = box11434_14_gram44_run0 := by decide +kernel

private theorem box11434_14_gram44_run : box11434_14_gram43_left.bind (run row11434Orientation.signs 19 0x823121303210218381722130321082ba2187ba968792a95282ba92a6ba96b2768295a965a952) = box11434_14_gram44_run0 :=
  box11434_14_gram44_run0_eq

def box11434_14_gram44 : Tree 12 := .close 19 0x823121303210218381722130321082ba2187ba968792a95282ba92a6ba96b2768295a965a952
private theorem box11434_14_gram44_checked : box11434_14_gram44.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram44_run (by decide +kernel)

private def box11434_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram43_right.bind (run row11434Orientation.signs 17 0x83218230213032102183813282312130321021878792817282bab276769582959765))).map Grid.toRows)
private def box11434_14_gram45_run0 : Option (Grid 12) := box11434_14_gram45_run0Rows.map Grid.ofRows
private theorem box11434_14_gram45_run0_eq : (box11434_14_gram43_right.bind (run row11434Orientation.signs 17 0x83218230213032102183813282312130321021878792817282bab276769582959765)) = box11434_14_gram45_run0 := by decide +kernel

private theorem box11434_14_gram45_run : box11434_14_gram43_right.bind (run row11434Orientation.signs 17 0x83218230213032102183813282312130321021878792817282bab276769582959765) = box11434_14_gram45_run0 :=
  box11434_14_gram45_run0_eq

def box11434_14_gram45 : Tree 12 := .close 17 0x83218230213032102183813282312130321021878792817282bab276769582959765
private theorem box11434_14_gram45_checked : box11434_14_gram45.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram45_run (by decide +kernel)

def box11434_14_gram43 : Tree 12 := .split 3 0x879282a6a265 5 9 (41962949638607) box11434_14_gram44 box11434_14_gram45
private theorem box11434_14_gram43_checked : box11434_14_gram43.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram43_run box11434_14_gram43_left_eq box11434_14_gram43_right_eq box11434_14_gram44_checked box11434_14_gram45_checked

private def box11434_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram42_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_14_gram46_run0 : Option (Grid 12) := box11434_14_gram46_run0Rows.map Grid.ofRows
private theorem box11434_14_gram46_run0_eq : (box11434_14_gram42_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_14_gram46_run0 := by decide +kernel

private theorem box11434_14_gram46_run : box11434_14_gram42_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_14_gram46_run0 :=
  box11434_14_gram46_run0_eq

def box11434_14_gram46 : Tree 12 := .close 2 0x70417465
private theorem box11434_14_gram46_checked : box11434_14_gram46.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram46_run (by decide +kernel)

def box11434_14_gram42 : Tree 12 := .split 0 0x0 5 6 (133329356167972) box11434_14_gram43 box11434_14_gram46
private theorem box11434_14_gram42_checked : box11434_14_gram42.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram42_run box11434_14_gram42_left_eq box11434_14_gram42_right_eq box11434_14_gram43_checked box11434_14_gram46_checked

private def box11434_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram41_right.bind (run row11434Orientation.signs 32 0x975272818231872182302130321082ba218797b6b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b88796b276869582959765))).map Grid.toRows)
private def box11434_14_gram47_run0 : Option (Grid 12) := box11434_14_gram47_run0Rows.map Grid.ofRows
private theorem box11434_14_gram47_run0_eq : (box11434_14_gram41_right.bind (run row11434Orientation.signs 32 0x975272818231872182302130321082ba218797b6b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b88796b276869582959765)) = box11434_14_gram47_run0 := by decide +kernel

private def box11434_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram47_run0.bind (run row11434Orientation.signs 2 0x97527281))).map Grid.toRows)
private def box11434_14_gram47_run32 : Option (Grid 12) := box11434_14_gram47_run32Rows.map Grid.ofRows
private theorem box11434_14_gram47_run32_eq : (box11434_14_gram47_run0.bind (run row11434Orientation.signs 2 0x97527281)) = box11434_14_gram47_run32 := by decide +kernel

private theorem box11434_14_gram47_run : box11434_14_gram41_right.bind (run row11434Orientation.signs 34 0x975272818231872182302130321082ba218797b6b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b88796b276869582959765) = box11434_14_gram47_run32 :=
  run_from_eq row11434Orientation.signs 32 2 0x975272818231872182302130321082ba218797b6b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b88796b276869582959765 box11434_14_gram47_run0_eq (box11434_14_gram47_run32_eq)

def box11434_14_gram47 : Tree 12 := .close 34 0x975272818231872182302130321082ba218797b6b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b88796b276869582959765
private theorem box11434_14_gram47_checked : box11434_14_gram47.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram47_run (by decide +kernel)

def box11434_14_gram41 : Tree 12 := .split 3 0x82a6a26565b9 5 9 (55147537018504) box11434_14_gram42 box11434_14_gram47
private theorem box11434_14_gram41_checked : box11434_14_gram41.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram41_run box11434_14_gram41_left_eq box11434_14_gram41_right_eq box11434_14_gram42_checked box11434_14_gram47_checked

private def box11434_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram40_right.bind (run row11434Orientation.signs 9 0x9083907393727032329797b6769597656592))).map Grid.toRows)
private def box11434_14_gram48_run0 : Option (Grid 12) := box11434_14_gram48_run0Rows.map Grid.ofRows
private theorem box11434_14_gram48_run0_eq : (box11434_14_gram40_right.bind (run row11434Orientation.signs 9 0x9083907393727032329797b6769597656592)) = box11434_14_gram48_run0 := by decide +kernel

private theorem box11434_14_gram48_run : box11434_14_gram40_right.bind (run row11434Orientation.signs 9 0x9083907393727032329797b6769597656592) = box11434_14_gram48_run0 :=
  box11434_14_gram48_run0_eq

def box11434_14_gram48 : Tree 12 := .close 9 0x9083907393727032329797b6769597656592
private theorem box11434_14_gram48_checked : box11434_14_gram48.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram48_run (by decide +kernel)

def box11434_14_gram40 : Tree 12 := .split 5 0x97b68695976595647654 5 9 (81516711778298) box11434_14_gram41 box11434_14_gram48
theorem box11434_14_gram40_checked : box11434_14_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram40_run box11434_14_gram40_left_eq box11434_14_gram40_right_eq box11434_14_gram41_checked box11434_14_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
