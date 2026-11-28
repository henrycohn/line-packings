module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09.Bounds

/-! # Gram checks for row 27928 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_9_gram52_run : box27928_9_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_9_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_9_gram0_right

private def box27928_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram0_right 0 0 1 6 (75513640927244) false).map Grid.toRows)
private def box27928_9_gram52_left : Option (Grid 12) := box27928_9_gram52_leftRows.map Grid.ofRows
private theorem box27928_9_gram52_left_eq : splitChild? row27928Orientation.signs box27928_9_gram0_right 0 0 1 6 (75513640927244) false = box27928_9_gram52_left := by decide +kernel

private def box27928_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram0_right 0 0 1 6 (75513640927244) true).map Grid.toRows)
private def box27928_9_gram52_right : Option (Grid 12) := box27928_9_gram52_rightRows.map Grid.ofRows
private theorem box27928_9_gram52_right_eq : splitChild? row27928Orientation.signs box27928_9_gram0_right 0 0 1 6 (75513640927244) true = box27928_9_gram52_right := by decide +kernel

private theorem box27928_9_gram53_run : box27928_9_gram52_left.bind (run row27928Orientation.signs 0 0x0) = box27928_9_gram52_left :=
  run_from_zero row27928Orientation.signs 0 box27928_9_gram52_left

private def box27928_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram52_left 0 0 1 9 (159531431668894) false).map Grid.toRows)
private def box27928_9_gram53_left : Option (Grid 12) := box27928_9_gram53_leftRows.map Grid.ofRows
private theorem box27928_9_gram53_left_eq : splitChild? row27928Orientation.signs box27928_9_gram52_left 0 0 1 9 (159531431668894) false = box27928_9_gram53_left := by decide +kernel

private def box27928_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram52_left 0 0 1 9 (159531431668894) true).map Grid.toRows)
private def box27928_9_gram53_right : Option (Grid 12) := box27928_9_gram53_rightRows.map Grid.ofRows
private theorem box27928_9_gram53_right_eq : splitChild? row27928Orientation.signs box27928_9_gram52_left 0 0 1 9 (159531431668894) true = box27928_9_gram53_right := by decide +kernel

private def box27928_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram53_left.bind (run row27928Orientation.signs 2 0x21909031))).map Grid.toRows)
private def box27928_9_gram54_run0 : Option (Grid 12) := box27928_9_gram54_run0Rows.map Grid.ofRows
private theorem box27928_9_gram54_run0_eq : (box27928_9_gram53_left.bind (run row27928Orientation.signs 2 0x21909031)) = box27928_9_gram54_run0 := by decide +kernel

private theorem box27928_9_gram54_run : box27928_9_gram53_left.bind (run row27928Orientation.signs 2 0x21909031) = box27928_9_gram54_run0 :=
  box27928_9_gram54_run0_eq

private def box27928_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram54_run0 0 0 1 6 (49415523894579) false).map Grid.toRows)
private def box27928_9_gram54_left : Option (Grid 12) := box27928_9_gram54_leftRows.map Grid.ofRows
private theorem box27928_9_gram54_left_eq : splitChild? row27928Orientation.signs box27928_9_gram54_run0 0 0 1 6 (49415523894579) false = box27928_9_gram54_left := by decide +kernel

private def box27928_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram54_run0 0 0 1 6 (49415523894579) true).map Grid.toRows)
private def box27928_9_gram54_right : Option (Grid 12) := box27928_9_gram54_rightRows.map Grid.ofRows
private theorem box27928_9_gram54_right_eq : splitChild? row27928Orientation.signs box27928_9_gram54_run0 0 0 1 6 (49415523894579) true = box27928_9_gram54_right := by decide +kernel

private def box27928_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram54_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_9_gram55_run0 : Option (Grid 12) := box27928_9_gram55_run0Rows.map Grid.ofRows
private theorem box27928_9_gram55_run0_eq : (box27928_9_gram54_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_9_gram55_run0 := by decide +kernel

private theorem box27928_9_gram55_run : box27928_9_gram54_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_9_gram55_run0 :=
  box27928_9_gram55_run0_eq

private def box27928_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram55_run0 0 0 1 9 (137538675716094) false).map Grid.toRows)
private def box27928_9_gram55_left : Option (Grid 12) := box27928_9_gram55_leftRows.map Grid.ofRows
private theorem box27928_9_gram55_left_eq : splitChild? row27928Orientation.signs box27928_9_gram55_run0 0 0 1 9 (137538675716094) false = box27928_9_gram55_left := by decide +kernel

private def box27928_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram55_run0 0 0 1 9 (137538675716094) true).map Grid.toRows)
private def box27928_9_gram55_right : Option (Grid 12) := box27928_9_gram55_rightRows.map Grid.ofRows
private theorem box27928_9_gram55_right_eq : splitChild? row27928Orientation.signs box27928_9_gram55_run0 0 0 1 9 (137538675716094) true = box27928_9_gram55_right := by decide +kernel

private def box27928_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram55_left.bind (run row27928Orientation.signs 32 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132923121303210a2966092329182619231602184a084902130321086913291a0918091a081843121303210a1968193a0624391a291329180918231903160212190))).map Grid.toRows)
private def box27928_9_gram56_run0 : Option (Grid 12) := box27928_9_gram56_run0Rows.map Grid.ofRows
private theorem box27928_9_gram56_run0_eq : (box27928_9_gram55_left.bind (run row27928Orientation.signs 32 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132923121303210a2966092329182619231602184a084902130321086913291a0918091a081843121303210a1968193a0624391a291329180918231903160212190)) = box27928_9_gram56_run0 := by decide +kernel

private def box27928_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram56_run0.bind (run row27928Orientation.signs 22 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132))).map Grid.toRows)
private def box27928_9_gram56_run32 : Option (Grid 12) := box27928_9_gram56_run32Rows.map Grid.ofRows
private theorem box27928_9_gram56_run32_eq : (box27928_9_gram56_run0.bind (run row27928Orientation.signs 22 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132)) = box27928_9_gram56_run32 := by decide +kernel

private theorem box27928_9_gram56_run : box27928_9_gram55_left.bind (run row27928Orientation.signs 54 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132923121303210a2966092329182619231602184a084902130321086913291a0918091a081843121303210a1968193a0624391a291329180918231903160212190) = box27928_9_gram56_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132923121303210a2966092329182619231602184a084902130321086913291a0918091a081843121303210a1968193a0624391a291329180918231903160212190 box27928_9_gram56_run0_eq (box27928_9_gram56_run32_eq)

def box27928_9_gram56 : Tree 12 := .close 54 0x64214287829321938472849164918291429132919231872194a0321071a4829381932193a762a162a0629132923121303210a2966092329182619231602184a084902130321086913291a0918091a081843121303210a1968193a0624391a291329180918231903160212190
private theorem box27928_9_gram56_checked : box27928_9_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram56_run (by decide +kernel)

private def box27928_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram55_right.bind (run row27928Orientation.signs 5 0x93212130321021963291))).map Grid.toRows)
private def box27928_9_gram57_run0 : Option (Grid 12) := box27928_9_gram57_run0Rows.map Grid.ofRows
private theorem box27928_9_gram57_run0_eq : (box27928_9_gram55_right.bind (run row27928Orientation.signs 5 0x93212130321021963291)) = box27928_9_gram57_run0 := by decide +kernel

private theorem box27928_9_gram57_run : box27928_9_gram55_right.bind (run row27928Orientation.signs 5 0x93212130321021963291) = box27928_9_gram57_run0 :=
  box27928_9_gram57_run0_eq

def box27928_9_gram57 : Tree 12 := .close 5 0x93212130321021963291
private theorem box27928_9_gram57_checked : box27928_9_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram57_run (by decide +kernel)

def box27928_9_gram55 : Tree 12 := .split 1 0x6031 1 9 (137538675716094) box27928_9_gram56 box27928_9_gram57
private theorem box27928_9_gram55_checked : box27928_9_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram55_run box27928_9_gram55_left_eq box27928_9_gram55_right_eq box27928_9_gram56_checked box27928_9_gram57_checked

private def box27928_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram54_right.bind (run row27928Orientation.signs 6 0x902191209210219691629261))).map Grid.toRows)
private def box27928_9_gram58_run0 : Option (Grid 12) := box27928_9_gram58_run0Rows.map Grid.ofRows
private theorem box27928_9_gram58_run0_eq : (box27928_9_gram54_right.bind (run row27928Orientation.signs 6 0x902191209210219691629261)) = box27928_9_gram58_run0 := by decide +kernel

private theorem box27928_9_gram58_run : box27928_9_gram54_right.bind (run row27928Orientation.signs 6 0x902191209210219691629261) = box27928_9_gram58_run0 :=
  box27928_9_gram58_run0_eq

def box27928_9_gram58 : Tree 12 := .close 6 0x902191209210219691629261
private theorem box27928_9_gram58_checked : box27928_9_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram58_run (by decide +kernel)

def box27928_9_gram54 : Tree 12 := .split 2 0x21909031 1 6 (49415523894579) box27928_9_gram55 box27928_9_gram58
private theorem box27928_9_gram54_checked : box27928_9_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram54_run box27928_9_gram54_left_eq box27928_9_gram54_right_eq box27928_9_gram55_checked box27928_9_gram58_checked

private def box27928_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram53_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_9_gram59_run0 : Option (Grid 12) := box27928_9_gram59_run0Rows.map Grid.ofRows
private theorem box27928_9_gram59_run0_eq : (box27928_9_gram53_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_9_gram59_run0 := by decide +kernel

private theorem box27928_9_gram59_run : box27928_9_gram53_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_9_gram59_run0 :=
  box27928_9_gram59_run0_eq

def box27928_9_gram59 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_9_gram59_checked : box27928_9_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram59_run (by decide +kernel)

def box27928_9_gram53 : Tree 12 := .split 0 0x0 1 9 (159531431668894) box27928_9_gram54 box27928_9_gram59
private theorem box27928_9_gram53_checked : box27928_9_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram53_run box27928_9_gram53_left_eq box27928_9_gram53_right_eq box27928_9_gram54_checked box27928_9_gram59_checked

private def box27928_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram52_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_9_gram60_run0 : Option (Grid 12) := box27928_9_gram60_run0Rows.map Grid.ofRows
private theorem box27928_9_gram60_run0_eq : (box27928_9_gram52_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_9_gram60_run0 := by decide +kernel

private theorem box27928_9_gram60_run : box27928_9_gram52_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_9_gram60_run0 :=
  box27928_9_gram60_run0_eq

def box27928_9_gram60 : Tree 12 := .close 2 0x31202196
private theorem box27928_9_gram60_checked : box27928_9_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram60_run (by decide +kernel)

def box27928_9_gram52 : Tree 12 := .split 0 0x0 1 6 (75513640927244) box27928_9_gram53 box27928_9_gram60
theorem box27928_9_gram52_checked : box27928_9_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram52_run box27928_9_gram52_left_eq box27928_9_gram52_right_eq box27928_9_gram53_checked box27928_9_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
