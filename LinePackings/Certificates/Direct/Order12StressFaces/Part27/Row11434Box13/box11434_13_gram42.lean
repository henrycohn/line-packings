module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.Bounds

/-! # Gram checks for row 11434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869597657654))).map Grid.toRows)
private def box11434_13_gram42_run0 : Option (Grid 12) := box11434_13_gram42_run0Rows.map Grid.ofRows
private theorem box11434_13_gram42_run0_eq : (box11434_13_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869597657654)) = box11434_13_gram42_run0 := by decide +kernel

private theorem box11434_13_gram42_run : box11434_13_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869597657654) = box11434_13_gram42_run0 :=
  box11434_13_gram42_run0_eq

private def box11434_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram42_run0 0 0 5 9 (80966069470434) false).map Grid.toRows)
private def box11434_13_gram42_left : Option (Grid 12) := box11434_13_gram42_leftRows.map Grid.ofRows
private theorem box11434_13_gram42_left_eq : splitChild? row11434Orientation.signs box11434_13_gram42_run0 0 0 5 9 (80966069470434) false = box11434_13_gram42_left := by decide +kernel

private def box11434_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram42_run0 0 0 5 9 (80966069470434) true).map Grid.toRows)
private def box11434_13_gram42_right : Option (Grid 12) := box11434_13_gram42_rightRows.map Grid.ofRows
private theorem box11434_13_gram42_right_eq : splitChild? row11434Orientation.signs box11434_13_gram42_run0 0 0 5 9 (80966069470434) true = box11434_13_gram42_right := by decide +kernel

private def box11434_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram42_left.bind (run row11434Orientation.signs 4 0x82ba82a6a26565b9))).map Grid.toRows)
private def box11434_13_gram43_run0 : Option (Grid 12) := box11434_13_gram43_run0Rows.map Grid.ofRows
private theorem box11434_13_gram43_run0_eq : (box11434_13_gram42_left.bind (run row11434Orientation.signs 4 0x82ba82a6a26565b9)) = box11434_13_gram43_run0 := by decide +kernel

private theorem box11434_13_gram43_run : box11434_13_gram42_left.bind (run row11434Orientation.signs 4 0x82ba82a6a26565b9) = box11434_13_gram43_run0 :=
  box11434_13_gram43_run0_eq

private def box11434_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram43_run0 0 0 5 9 (54324180786381) false).map Grid.toRows)
private def box11434_13_gram43_left : Option (Grid 12) := box11434_13_gram43_leftRows.map Grid.ofRows
private theorem box11434_13_gram43_left_eq : splitChild? row11434Orientation.signs box11434_13_gram43_run0 0 0 5 9 (54324180786381) false = box11434_13_gram43_left := by decide +kernel

private def box11434_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram43_run0 0 0 5 9 (54324180786381) true).map Grid.toRows)
private def box11434_13_gram43_right : Option (Grid 12) := box11434_13_gram43_rightRows.map Grid.ofRows
private theorem box11434_13_gram43_right_eq : splitChild? row11434Orientation.signs box11434_13_gram43_run0 0 0 5 9 (54324180786381) true = box11434_13_gram43_right := by decide +kernel

private theorem box11434_13_gram44_run : box11434_13_gram43_left.bind (run row11434Orientation.signs 0 0x0) = box11434_13_gram43_left :=
  run_from_zero row11434Orientation.signs 0 box11434_13_gram43_left

private def box11434_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram43_left 0 0 5 6 (134287346492549) false).map Grid.toRows)
private def box11434_13_gram44_left : Option (Grid 12) := box11434_13_gram44_leftRows.map Grid.ofRows
private theorem box11434_13_gram44_left_eq : splitChild? row11434Orientation.signs box11434_13_gram43_left 0 0 5 6 (134287346492549) false = box11434_13_gram44_left := by decide +kernel

private def box11434_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram43_left 0 0 5 6 (134287346492549) true).map Grid.toRows)
private def box11434_13_gram44_right : Option (Grid 12) := box11434_13_gram44_rightRows.map Grid.ofRows
private theorem box11434_13_gram44_right_eq : splitChild? row11434Orientation.signs box11434_13_gram43_left 0 0 5 6 (134287346492549) true = box11434_13_gram44_right := by decide +kernel

private def box11434_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram44_left.bind (run row11434Orientation.signs 3 0x879282baa265))).map Grid.toRows)
private def box11434_13_gram45_run0 : Option (Grid 12) := box11434_13_gram45_run0Rows.map Grid.ofRows
private theorem box11434_13_gram45_run0_eq : (box11434_13_gram44_left.bind (run row11434Orientation.signs 3 0x879282baa265)) = box11434_13_gram45_run0 := by decide +kernel

private theorem box11434_13_gram45_run : box11434_13_gram44_left.bind (run row11434Orientation.signs 3 0x879282baa265) = box11434_13_gram45_run0 :=
  box11434_13_gram45_run0_eq

private def box11434_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram45_run0 0 0 5 9 (41003236444354) false).map Grid.toRows)
private def box11434_13_gram45_left : Option (Grid 12) := box11434_13_gram45_leftRows.map Grid.ofRows
private theorem box11434_13_gram45_left_eq : splitChild? row11434Orientation.signs box11434_13_gram45_run0 0 0 5 9 (41003236444354) false = box11434_13_gram45_left := by decide +kernel

private def box11434_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram45_run0 0 0 5 9 (41003236444354) true).map Grid.toRows)
private def box11434_13_gram45_right : Option (Grid 12) := box11434_13_gram45_rightRows.map Grid.ofRows
private theorem box11434_13_gram45_right_eq : splitChild? row11434Orientation.signs box11434_13_gram45_run0 0 0 5 9 (41003236444354) true = box11434_13_gram45_right := by decide +kernel

private def box11434_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram45_left.bind (run row11434Orientation.signs 15 0x82312130321021838172213032102187879282ba92a6ba968295a965a952))).map Grid.toRows)
private def box11434_13_gram46_run0 : Option (Grid 12) := box11434_13_gram46_run0Rows.map Grid.ofRows
private theorem box11434_13_gram46_run0_eq : (box11434_13_gram45_left.bind (run row11434Orientation.signs 15 0x82312130321021838172213032102187879282ba92a6ba968295a965a952)) = box11434_13_gram46_run0 := by decide +kernel

private theorem box11434_13_gram46_run : box11434_13_gram45_left.bind (run row11434Orientation.signs 15 0x82312130321021838172213032102187879282ba92a6ba968295a965a952) = box11434_13_gram46_run0 :=
  box11434_13_gram46_run0_eq

def box11434_13_gram46 : Tree 12 := .close 15 0x82312130321021838172213032102187879282ba92a6ba968295a965a952
private theorem box11434_13_gram46_checked : box11434_13_gram46.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram46_run (by decide +kernel)

private def box11434_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram45_right.bind (run row11434Orientation.signs 13 0x8321213032102183813282312130321021878792817282959765))).map Grid.toRows)
private def box11434_13_gram47_run0 : Option (Grid 12) := box11434_13_gram47_run0Rows.map Grid.ofRows
private theorem box11434_13_gram47_run0_eq : (box11434_13_gram45_right.bind (run row11434Orientation.signs 13 0x8321213032102183813282312130321021878792817282959765)) = box11434_13_gram47_run0 := by decide +kernel

private theorem box11434_13_gram47_run : box11434_13_gram45_right.bind (run row11434Orientation.signs 13 0x8321213032102183813282312130321021878792817282959765) = box11434_13_gram47_run0 :=
  box11434_13_gram47_run0_eq

def box11434_13_gram47 : Tree 12 := .close 13 0x8321213032102183813282312130321021878792817282959765
private theorem box11434_13_gram47_checked : box11434_13_gram47.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram47_run (by decide +kernel)

def box11434_13_gram45 : Tree 12 := .split 3 0x879282baa265 5 9 (41003236444354) box11434_13_gram46 box11434_13_gram47
private theorem box11434_13_gram45_checked : box11434_13_gram45.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram45_run box11434_13_gram45_left_eq box11434_13_gram45_right_eq box11434_13_gram46_checked box11434_13_gram47_checked

private def box11434_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram44_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_13_gram48_run0 : Option (Grid 12) := box11434_13_gram48_run0Rows.map Grid.ofRows
private theorem box11434_13_gram48_run0_eq : (box11434_13_gram44_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_13_gram48_run0 := by decide +kernel

private theorem box11434_13_gram48_run : box11434_13_gram44_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_13_gram48_run0 :=
  box11434_13_gram48_run0_eq

def box11434_13_gram48 : Tree 12 := .close 2 0x70417465
private theorem box11434_13_gram48_checked : box11434_13_gram48.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram48_run (by decide +kernel)

def box11434_13_gram44 : Tree 12 := .split 0 0x0 5 6 (134287346492549) box11434_13_gram45 box11434_13_gram48
private theorem box11434_13_gram44_checked : box11434_13_gram44.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram44_run box11434_13_gram44_left_eq box11434_13_gram44_right_eq box11434_13_gram45_checked box11434_13_gram48_checked

private def box11434_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram43_right.bind (run row11434Orientation.signs 32 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b2768695769582959765))).map Grid.toRows)
private def box11434_13_gram49_run0 : Option (Grid 12) := box11434_13_gram49_run0Rows.map Grid.ofRows
private theorem box11434_13_gram49_run0_eq : (box11434_13_gram43_right.bind (run row11434Orientation.signs 32 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b2768695769582959765)) = box11434_13_gram49_run0 := by decide +kernel

private theorem box11434_13_gram49_run : box11434_13_gram43_right.bind (run row11434Orientation.signs 32 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b2768695769582959765) = box11434_13_gram49_run0 :=
  box11434_13_gram49_run0_eq

def box11434_13_gram49 : Tree 12 := .close 32 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b2768695769582959765
private theorem box11434_13_gram49_checked : box11434_13_gram49.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram49_run (by decide +kernel)

def box11434_13_gram43 : Tree 12 := .split 4 0x82ba82a6a26565b9 5 9 (54324180786381) box11434_13_gram44 box11434_13_gram49
private theorem box11434_13_gram43_checked : box11434_13_gram43.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram43_run box11434_13_gram43_left_eq box11434_13_gram43_right_eq box11434_13_gram44_checked box11434_13_gram49_checked

private def box11434_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram42_right.bind (run row11434Orientation.signs 3 0x97b676b99765))).map Grid.toRows)
private def box11434_13_gram50_run0 : Option (Grid 12) := box11434_13_gram50_run0Rows.map Grid.ofRows
private theorem box11434_13_gram50_run0_eq : (box11434_13_gram42_right.bind (run row11434Orientation.signs 3 0x97b676b99765)) = box11434_13_gram50_run0 := by decide +kernel

private theorem box11434_13_gram50_run : box11434_13_gram42_right.bind (run row11434Orientation.signs 3 0x97b676b99765) = box11434_13_gram50_run0 :=
  box11434_13_gram50_run0_eq

def box11434_13_gram50 : Tree 12 := .close 3 0x97b676b99765
private theorem box11434_13_gram50_checked : box11434_13_gram50.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram50_run (by decide +kernel)

def box11434_13_gram42 : Tree 12 := .split 5 0x97b6b276869597657654 5 9 (80966069470434) box11434_13_gram43 box11434_13_gram50
theorem box11434_13_gram42_checked : box11434_13_gram42.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram42_run box11434_13_gram42_left_eq box11434_13_gram42_right_eq box11434_13_gram43_checked box11434_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
