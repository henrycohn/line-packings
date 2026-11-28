module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds

/-! # Gram checks for row 23791 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram1_left.bind (run row23791Orientation.signs 20 0x87618061615221303210976021602130762060727062769097607620807260727681975071307320))).map Grid.toRows)
private def box23791_10_gram2_run0 : Option (Grid 12) := box23791_10_gram2_run0Rows.map Grid.ofRows
private theorem box23791_10_gram2_run0_eq : (box23791_10_gram1_left.bind (run row23791Orientation.signs 20 0x87618061615221303210976021602130762060727062769097607620807260727681975071307320)) = box23791_10_gram2_run0 := by decide +kernel

private theorem box23791_10_gram2_run : box23791_10_gram1_left.bind (run row23791Orientation.signs 20 0x87618061615221303210976021602130762060727062769097607620807260727681975071307320) = box23791_10_gram2_run0 :=
  box23791_10_gram2_run0_eq

private def box23791_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram2_run0 0 0 1 2 (86448073272207) false).map Grid.toRows)
private def box23791_10_gram2_left : Option (Grid 12) := box23791_10_gram2_leftRows.map Grid.ofRows
private theorem box23791_10_gram2_left_eq : splitChild? row23791Orientation.signs box23791_10_gram2_run0 0 0 1 2 (86448073272207) false = box23791_10_gram2_left := by decide +kernel

private def box23791_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram2_run0 0 0 1 2 (86448073272207) true).map Grid.toRows)
private def box23791_10_gram2_right : Option (Grid 12) := box23791_10_gram2_rightRows.map Grid.ofRows
private theorem box23791_10_gram2_right_eq : splitChild? row23791Orientation.signs box23791_10_gram2_run0 0 0 1 2 (86448073272207) true = box23791_10_gram2_right := by decide +kernel

private def box23791_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram2_left.bind (run row23791Orientation.signs 32 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a562756284b17681a8417180976087207620a8b7a697a297b184928398639253915370826352605287618261806184216321532150217180618084708160612042103210))).map Grid.toRows)
private def box23791_10_gram3_run0 : Option (Grid 12) := box23791_10_gram3_run0Rows.map Grid.ofRows
private theorem box23791_10_gram3_run0_eq : (box23791_10_gram2_left.bind (run row23791Orientation.signs 32 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a562756284b17681a8417180976087207620a8b7a697a297b184928398639253915370826352605287618261806184216321532150217180618084708160612042103210)) = box23791_10_gram3_run0 := by decide +kernel

private def box23791_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram3_run0.bind (run row23791Orientation.signs 18 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a5627562))).map Grid.toRows)
private def box23791_10_gram3_run32 : Option (Grid 12) := box23791_10_gram3_run32Rows.map Grid.ofRows
private theorem box23791_10_gram3_run32_eq : (box23791_10_gram3_run0.bind (run row23791Orientation.signs 18 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a5627562)) = box23791_10_gram3_run32 := by decide +kernel

private theorem box23791_10_gram3_run : box23791_10_gram2_left.bind (run row23791Orientation.signs 50 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a562756284b17681a8417180976087207620a8b7a697a297b184928398639253915370826352605287618261806184216321532150217180618084708160612042103210) = box23791_10_gram3_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a562756284b17681a8417180976087207620a8b7a697a297b184928398639253915370826352605287618261806184216321532150217180618084708160612042103210 box23791_10_gram3_run0_eq (box23791_10_gram3_run32_eq)

def box23791_10_gram3 : Tree 12 := .close 50 0x31a991a7a176a37571a47351a5417480918054709760a697a597a176a1827182a562756284b17681a8417180976087207620a8b7a697a297b184928398639253915370826352605287618261806184216321532150217180618084708160612042103210
private theorem box23791_10_gram3_checked : box23791_10_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram3_run (by decide +kernel)

private def box23791_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram2_right.bind (run row23791Orientation.signs 9 0x816282618160821080726152213082103210))).map Grid.toRows)
private def box23791_10_gram4_run0 : Option (Grid 12) := box23791_10_gram4_run0Rows.map Grid.ofRows
private theorem box23791_10_gram4_run0_eq : (box23791_10_gram2_right.bind (run row23791Orientation.signs 9 0x816282618160821080726152213082103210)) = box23791_10_gram4_run0 := by decide +kernel

private theorem box23791_10_gram4_run : box23791_10_gram2_right.bind (run row23791Orientation.signs 9 0x816282618160821080726152213082103210) = box23791_10_gram4_run0 :=
  box23791_10_gram4_run0_eq

def box23791_10_gram4 : Tree 12 := .close 9 0x816282618160821080726152213082103210
private theorem box23791_10_gram4_checked : box23791_10_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram4_run (by decide +kernel)

def box23791_10_gram2 : Tree 12 := .split 20 0x87618061615221303210976021602130762060727062769097607620807260727681975071307320 1 2 (86448073272207) box23791_10_gram3 box23791_10_gram4
theorem box23791_10_gram2_checked : box23791_10_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram2_run box23791_10_gram2_left_eq box23791_10_gram2_right_eq box23791_10_gram3_checked box23791_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
