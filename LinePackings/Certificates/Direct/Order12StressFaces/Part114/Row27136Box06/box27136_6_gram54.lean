module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

/-! # Gram checks for row 27136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram28_right.bind (run row27136Orientation.signs 10 0x8273213032108043607271302130328784737043))).map Grid.toRows)
private def box27136_6_gram54_run0 : Option (Grid 12) := box27136_6_gram54_run0Rows.map Grid.ofRows
private theorem box27136_6_gram54_run0_eq : (box27136_6_gram28_right.bind (run row27136Orientation.signs 10 0x8273213032108043607271302130328784737043)) = box27136_6_gram54_run0 := by decide +kernel

private theorem box27136_6_gram54_run : box27136_6_gram28_right.bind (run row27136Orientation.signs 10 0x8273213032108043607271302130328784737043) = box27136_6_gram54_run0 :=
  box27136_6_gram54_run0_eq

private def box27136_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram54_run0 0 0 4 7 (-43093700770098) false).map Grid.toRows)
private def box27136_6_gram54_left : Option (Grid 12) := box27136_6_gram54_leftRows.map Grid.ofRows
private theorem box27136_6_gram54_left_eq : splitChild? row27136Orientation.signs box27136_6_gram54_run0 0 0 4 7 (-43093700770098) false = box27136_6_gram54_left := by decide +kernel

private def box27136_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram54_run0 0 0 4 7 (-43093700770098) true).map Grid.toRows)
private def box27136_6_gram54_right : Option (Grid 12) := box27136_6_gram54_rightRows.map Grid.ofRows
private theorem box27136_6_gram54_right_eq : splitChild? row27136Orientation.signs box27136_6_gram54_run0 0 0 4 7 (-43093700770098) true = box27136_6_gram54_right := by decide +kernel

private def box27136_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram54_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_6_gram55_run0 : Option (Grid 12) := box27136_6_gram55_run0Rows.map Grid.ofRows
private theorem box27136_6_gram55_run0_eq : (box27136_6_gram54_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_6_gram55_run0 := by decide +kernel

private theorem box27136_6_gram55_run : box27136_6_gram54_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_6_gram55_run0 :=
  box27136_6_gram55_run0_eq

def box27136_6_gram55 : Tree 12 := .close 1 0x7043
private theorem box27136_6_gram55_checked : box27136_6_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram55_run (by decide +kernel)

private def box27136_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram54_right.bind (run row27136Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27136_6_gram56_run0 : Option (Grid 12) := box27136_6_gram56_run0Rows.map Grid.ofRows
private theorem box27136_6_gram56_run0_eq : (box27136_6_gram54_right.bind (run row27136Orientation.signs 1 0x7140)) = box27136_6_gram56_run0 := by decide +kernel

private theorem box27136_6_gram56_run : box27136_6_gram54_right.bind (run row27136Orientation.signs 1 0x7140) = box27136_6_gram56_run0 :=
  box27136_6_gram56_run0_eq

private def box27136_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram56_run0 0 0 3 7 (183308289014390) false).map Grid.toRows)
private def box27136_6_gram56_left : Option (Grid 12) := box27136_6_gram56_leftRows.map Grid.ofRows
private theorem box27136_6_gram56_left_eq : splitChild? row27136Orientation.signs box27136_6_gram56_run0 0 0 3 7 (183308289014390) false = box27136_6_gram56_left := by decide +kernel

private def box27136_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram56_run0 0 0 3 7 (183308289014390) true).map Grid.toRows)
private def box27136_6_gram56_right : Option (Grid 12) := box27136_6_gram56_rightRows.map Grid.ofRows
private theorem box27136_6_gram56_right_eq : splitChild? row27136Orientation.signs box27136_6_gram56_run0 0 0 3 7 (183308289014390) true = box27136_6_gram56_right := by decide +kernel

private def box27136_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram56_left.bind (run row27136Orientation.signs 32 0x8721714082308130713021307320321032877083804382918271849091402130321032879276906282919281827121807640649792766074769282919281827121806497927680437692978192818271218092768473807371437692927182717130))).map Grid.toRows)
private def box27136_6_gram57_run0 : Option (Grid 12) := box27136_6_gram57_run0Rows.map Grid.ofRows
private theorem box27136_6_gram57_run0_eq : (box27136_6_gram56_left.bind (run row27136Orientation.signs 32 0x8721714082308130713021307320321032877083804382918271849091402130321032879276906282919281827121807640649792766074769282919281827121806497927680437692978192818271218092768473807371437692927182717130)) = box27136_6_gram57_run0 := by decide +kernel

private def box27136_6_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram57_run0.bind (run row27136Orientation.signs 17 0x87217140823081307130213073203210328770838043829182718490914021303210))).map Grid.toRows)
private def box27136_6_gram57_run32 : Option (Grid 12) := box27136_6_gram57_run32Rows.map Grid.ofRows
private theorem box27136_6_gram57_run32_eq : (box27136_6_gram57_run0.bind (run row27136Orientation.signs 17 0x87217140823081307130213073203210328770838043829182718490914021303210)) = box27136_6_gram57_run32 := by decide +kernel

private theorem box27136_6_gram57_run : box27136_6_gram56_left.bind (run row27136Orientation.signs 49 0x8721714082308130713021307320321032877083804382918271849091402130321032879276906282919281827121807640649792766074769282919281827121806497927680437692978192818271218092768473807371437692927182717130) = box27136_6_gram57_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x8721714082308130713021307320321032877083804382918271849091402130321032879276906282919281827121807640649792766074769282919281827121806497927680437692978192818271218092768473807371437692927182717130 box27136_6_gram57_run0_eq (box27136_6_gram57_run32_eq)

def box27136_6_gram57 : Tree 12 := .close 49 0x8721714082308130713021307320321032877083804382918271849091402130321032879276906282919281827121807640649792766074769282919281827121806497927680437692978192818271218092768473807371437692927182717130
private theorem box27136_6_gram57_checked : box27136_6_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram57_run (by decide +kernel)

private def box27136_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram56_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_6_gram58_run0 : Option (Grid 12) := box27136_6_gram58_run0Rows.map Grid.ofRows
private theorem box27136_6_gram58_run0_eq : (box27136_6_gram56_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_6_gram58_run0 := by decide +kernel

private theorem box27136_6_gram58_run : box27136_6_gram56_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_6_gram58_run0 :=
  box27136_6_gram58_run0_eq

def box27136_6_gram58 : Tree 12 := .close 1 0x7043
private theorem box27136_6_gram58_checked : box27136_6_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram58_run (by decide +kernel)

def box27136_6_gram56 : Tree 12 := .split 1 0x7140 3 7 (183308289014390) box27136_6_gram57 box27136_6_gram58
private theorem box27136_6_gram56_checked : box27136_6_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram56_run box27136_6_gram56_left_eq box27136_6_gram56_right_eq box27136_6_gram57_checked box27136_6_gram58_checked

def box27136_6_gram54 : Tree 12 := .split 10 0x8273213032108043607271302130328784737043 4 7 (-43093700770098) box27136_6_gram55 box27136_6_gram56
theorem box27136_6_gram54_checked : box27136_6_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram54_run box27136_6_gram54_left_eq box27136_6_gram54_right_eq box27136_6_gram55_checked box27136_6_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
