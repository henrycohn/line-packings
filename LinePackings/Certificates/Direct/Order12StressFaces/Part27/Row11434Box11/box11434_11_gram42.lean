module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds

/-! # Gram checks for row 11434 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram0_right.bind (run row11434Orientation.signs 3 0xb27697657654))).map Grid.toRows)
private def box11434_11_gram42_run0 : Option (Grid 12) := box11434_11_gram42_run0Rows.map Grid.ofRows
private theorem box11434_11_gram42_run0_eq : (box11434_11_gram0_right.bind (run row11434Orientation.signs 3 0xb27697657654)) = box11434_11_gram42_run0 := by decide +kernel

private theorem box11434_11_gram42_run : box11434_11_gram0_right.bind (run row11434Orientation.signs 3 0xb27697657654) = box11434_11_gram42_run0 :=
  box11434_11_gram42_run0_eq

private def box11434_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram42_run0 0 0 5 9 (79866356387678) false).map Grid.toRows)
private def box11434_11_gram42_left : Option (Grid 12) := box11434_11_gram42_leftRows.map Grid.ofRows
private theorem box11434_11_gram42_left_eq : splitChild? row11434Orientation.signs box11434_11_gram42_run0 0 0 5 9 (79866356387678) false = box11434_11_gram42_left := by decide +kernel

private def box11434_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram42_run0 0 0 5 9 (79866356387678) true).map Grid.toRows)
private def box11434_11_gram42_right : Option (Grid 12) := box11434_11_gram42_rightRows.map Grid.ofRows
private theorem box11434_11_gram42_right_eq : splitChild? row11434Orientation.signs box11434_11_gram42_run0 0 0 5 9 (79866356387678) true = box11434_11_gram42_right := by decide +kernel

private theorem box11434_11_gram43_run : box11434_11_gram42_left.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram42_left :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram42_left

private def box11434_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram42_left 0 0 5 6 (140499364075759) false).map Grid.toRows)
private def box11434_11_gram43_left : Option (Grid 12) := box11434_11_gram43_leftRows.map Grid.ofRows
private theorem box11434_11_gram43_left_eq : splitChild? row11434Orientation.signs box11434_11_gram42_left 0 0 5 6 (140499364075759) false = box11434_11_gram43_left := by decide +kernel

private def box11434_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram42_left 0 0 5 6 (140499364075759) true).map Grid.toRows)
private def box11434_11_gram43_right : Option (Grid 12) := box11434_11_gram43_rightRows.map Grid.ofRows
private theorem box11434_11_gram43_right_eq : splitChild? row11434Orientation.signs box11434_11_gram42_left 0 0 5 6 (140499364075759) true = box11434_11_gram43_right := by decide +kernel

private def box11434_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram43_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box11434_11_gram44_run0 : Option (Grid 12) := box11434_11_gram44_run0Rows.map Grid.ofRows
private theorem box11434_11_gram44_run0_eq : (box11434_11_gram43_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_11_gram44_run0 := by decide +kernel

private theorem box11434_11_gram44_run : box11434_11_gram43_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_11_gram44_run0 :=
  box11434_11_gram44_run0_eq

private def box11434_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram44_run0 0 0 5 9 (52681163396388) false).map Grid.toRows)
private def box11434_11_gram44_left : Option (Grid 12) := box11434_11_gram44_leftRows.map Grid.ofRows
private theorem box11434_11_gram44_left_eq : splitChild? row11434Orientation.signs box11434_11_gram44_run0 0 0 5 9 (52681163396388) false = box11434_11_gram44_left := by decide +kernel

private def box11434_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram44_run0 0 0 5 9 (52681163396388) true).map Grid.toRows)
private def box11434_11_gram44_right : Option (Grid 12) := box11434_11_gram44_rightRows.map Grid.ofRows
private theorem box11434_11_gram44_right_eq : splitChild? row11434Orientation.signs box11434_11_gram44_run0 0 0 5 9 (52681163396388) true = box11434_11_gram44_right := by decide +kernel

private def box11434_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram44_left.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_11_gram45_run0 : Option (Grid 12) := box11434_11_gram45_run0Rows.map Grid.ofRows
private theorem box11434_11_gram45_run0_eq : (box11434_11_gram44_left.bind (run row11434Orientation.signs 1 0x8295)) = box11434_11_gram45_run0 := by decide +kernel

private theorem box11434_11_gram45_run : box11434_11_gram44_left.bind (run row11434Orientation.signs 1 0x8295) = box11434_11_gram45_run0 :=
  box11434_11_gram45_run0_eq

private def box11434_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram45_run0 0 0 5 6 (126832875055125) false).map Grid.toRows)
private def box11434_11_gram45_left : Option (Grid 12) := box11434_11_gram45_leftRows.map Grid.ofRows
private theorem box11434_11_gram45_left_eq : splitChild? row11434Orientation.signs box11434_11_gram45_run0 0 0 5 6 (126832875055125) false = box11434_11_gram45_left := by decide +kernel

private def box11434_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram45_run0 0 0 5 6 (126832875055125) true).map Grid.toRows)
private def box11434_11_gram45_right : Option (Grid 12) := box11434_11_gram45_rightRows.map Grid.ofRows
private theorem box11434_11_gram45_right_eq : splitChild? row11434Orientation.signs box11434_11_gram45_run0 0 0 5 6 (126832875055125) true = box11434_11_gram45_right := by decide +kernel

private def box11434_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram45_left.bind (run row11434Orientation.signs 11 0x82312130321021838172213032102187879282baa265))).map Grid.toRows)
private def box11434_11_gram46_run0 : Option (Grid 12) := box11434_11_gram46_run0Rows.map Grid.ofRows
private theorem box11434_11_gram46_run0_eq : (box11434_11_gram45_left.bind (run row11434Orientation.signs 11 0x82312130321021838172213032102187879282baa265)) = box11434_11_gram46_run0 := by decide +kernel

private theorem box11434_11_gram46_run : box11434_11_gram45_left.bind (run row11434Orientation.signs 11 0x82312130321021838172213032102187879282baa265) = box11434_11_gram46_run0 :=
  box11434_11_gram46_run0_eq

def box11434_11_gram46 : Tree 12 := .close 11 0x82312130321021838172213032102187879282baa265
private theorem box11434_11_gram46_checked : box11434_11_gram46.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram46_run (by decide +kernel)

private def box11434_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram45_right.bind (run row11434Orientation.signs 19 0x8721823021308120321082ba2187ba96b276a965a9b2879282ba76b997b6b2769765a2657654))).map Grid.toRows)
private def box11434_11_gram47_run0 : Option (Grid 12) := box11434_11_gram47_run0Rows.map Grid.ofRows
private theorem box11434_11_gram47_run0_eq : (box11434_11_gram45_right.bind (run row11434Orientation.signs 19 0x8721823021308120321082ba2187ba96b276a965a9b2879282ba76b997b6b2769765a2657654)) = box11434_11_gram47_run0 := by decide +kernel

private theorem box11434_11_gram47_run : box11434_11_gram45_right.bind (run row11434Orientation.signs 19 0x8721823021308120321082ba2187ba96b276a965a9b2879282ba76b997b6b2769765a2657654) = box11434_11_gram47_run0 :=
  box11434_11_gram47_run0_eq

def box11434_11_gram47 : Tree 12 := .close 19 0x8721823021308120321082ba2187ba96b276a965a9b2879282ba76b997b6b2769765a2657654
private theorem box11434_11_gram47_checked : box11434_11_gram47.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram47_run (by decide +kernel)

def box11434_11_gram45 : Tree 12 := .split 1 0x8295 5 6 (126832875055125) box11434_11_gram46 box11434_11_gram47
private theorem box11434_11_gram45_checked : box11434_11_gram45.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram45_run box11434_11_gram45_left_eq box11434_11_gram45_right_eq box11434_11_gram46_checked box11434_11_gram47_checked

private def box11434_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram44_right.bind (run row11434Orientation.signs 11 0x3182813282312130321021878792817282ba82959765))).map Grid.toRows)
private def box11434_11_gram48_run0 : Option (Grid 12) := box11434_11_gram48_run0Rows.map Grid.ofRows
private theorem box11434_11_gram48_run0_eq : (box11434_11_gram44_right.bind (run row11434Orientation.signs 11 0x3182813282312130321021878792817282ba82959765)) = box11434_11_gram48_run0 := by decide +kernel

private theorem box11434_11_gram48_run : box11434_11_gram44_right.bind (run row11434Orientation.signs 11 0x3182813282312130321021878792817282ba82959765) = box11434_11_gram48_run0 :=
  box11434_11_gram48_run0_eq

def box11434_11_gram48 : Tree 12 := .close 11 0x3182813282312130321021878792817282ba82959765
private theorem box11434_11_gram48_checked : box11434_11_gram48.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram48_run (by decide +kernel)

def box11434_11_gram44 : Tree 12 := .split 2 0x82a6a265 5 9 (52681163396388) box11434_11_gram45 box11434_11_gram48
private theorem box11434_11_gram44_checked : box11434_11_gram44.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram44_run box11434_11_gram44_left_eq box11434_11_gram44_right_eq box11434_11_gram45_checked box11434_11_gram48_checked

private def box11434_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram43_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_11_gram49_run0 : Option (Grid 12) := box11434_11_gram49_run0Rows.map Grid.ofRows
private theorem box11434_11_gram49_run0_eq : (box11434_11_gram43_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_11_gram49_run0 := by decide +kernel

private theorem box11434_11_gram49_run : box11434_11_gram43_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_11_gram49_run0 :=
  box11434_11_gram49_run0_eq

def box11434_11_gram49 : Tree 12 := .close 2 0x70417465
private theorem box11434_11_gram49_checked : box11434_11_gram49.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram49_run (by decide +kernel)

def box11434_11_gram43 : Tree 12 := .split 0 0x0 5 6 (140499364075759) box11434_11_gram44 box11434_11_gram49
private theorem box11434_11_gram43_checked : box11434_11_gram43.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram43_run box11434_11_gram43_left_eq box11434_11_gram43_right_eq box11434_11_gram44_checked box11434_11_gram49_checked

private def box11434_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram42_right.bind (run row11434Orientation.signs 4 0x97b676b997b69765))).map Grid.toRows)
private def box11434_11_gram50_run0 : Option (Grid 12) := box11434_11_gram50_run0Rows.map Grid.ofRows
private theorem box11434_11_gram50_run0_eq : (box11434_11_gram42_right.bind (run row11434Orientation.signs 4 0x97b676b997b69765)) = box11434_11_gram50_run0 := by decide +kernel

private theorem box11434_11_gram50_run : box11434_11_gram42_right.bind (run row11434Orientation.signs 4 0x97b676b997b69765) = box11434_11_gram50_run0 :=
  box11434_11_gram50_run0_eq

def box11434_11_gram50 : Tree 12 := .close 4 0x97b676b997b69765
private theorem box11434_11_gram50_checked : box11434_11_gram50.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram50_run (by decide +kernel)

def box11434_11_gram42 : Tree 12 := .split 3 0xb27697657654 5 9 (79866356387678) box11434_11_gram43 box11434_11_gram50
theorem box11434_11_gram42_checked : box11434_11_gram42.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram42_run box11434_11_gram42_left_eq box11434_11_gram42_right_eq box11434_11_gram43_checked box11434_11_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
