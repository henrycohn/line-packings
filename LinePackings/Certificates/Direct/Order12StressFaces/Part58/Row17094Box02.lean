module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17094_2_start : Option (Grid 12) := box17094_2_startRows.map Grid.ofRows
private theorem box17094_2_start_eq : (some (angleStart row17094Pattern row17094Cuts (206004498580110, 206373934487043))) = box17094_2_start := by decide +kernel

private def box17094_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_start.bind (run row17094Orientation.signs 23 0x7496879594609840a041403143219460213043104382863240813210b8a2b1428032402121303210b27621842140))).map Grid.toRows)
private def box17094_2_gram0_run0 : Option (Grid 12) := box17094_2_gram0_run0Rows.map Grid.ofRows
private theorem box17094_2_gram0_run0_eq : (box17094_2_start.bind (run row17094Orientation.signs 23 0x7496879594609840a041403143219460213043104382863240813210b8a2b1428032402121303210b27621842140)) = box17094_2_gram0_run0 := by decide +kernel

private theorem box17094_2_gram0_run : box17094_2_start.bind (run row17094Orientation.signs 23 0x7496879594609840a041403143219460213043104382863240813210b8a2b1428032402121303210b27621842140) = box17094_2_gram0_run0 :=
  box17094_2_gram0_run0_eq

private def box17094_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_2_gram0_run0 0 0 4 7 (-132009323261337) false).map Grid.toRows)
private def box17094_2_gram0_left : Option (Grid 12) := box17094_2_gram0_leftRows.map Grid.ofRows
private theorem box17094_2_gram0_left_eq : splitChild? row17094Orientation.signs box17094_2_gram0_run0 0 0 4 7 (-132009323261337) false = box17094_2_gram0_left := by decide +kernel

private def box17094_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_2_gram0_run0 0 0 4 7 (-132009323261337) true).map Grid.toRows)
private def box17094_2_gram0_right : Option (Grid 12) := box17094_2_gram0_rightRows.map Grid.ofRows
private theorem box17094_2_gram0_right_eq : splitChild? row17094Orientation.signs box17094_2_gram0_run0 0 0 4 7 (-132009323261337) true = box17094_2_gram0_right := by decide +kernel

private def box17094_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_gram0_left.bind (run row17094Orientation.signs 5 0xb841b1a8b841b1a8b841))).map Grid.toRows)
private def box17094_2_gram1_run0 : Option (Grid 12) := box17094_2_gram1_run0Rows.map Grid.ofRows
private theorem box17094_2_gram1_run0_eq : (box17094_2_gram0_left.bind (run row17094Orientation.signs 5 0xb841b1a8b841b1a8b841)) = box17094_2_gram1_run0 := by decide +kernel

private theorem box17094_2_gram1_run : box17094_2_gram0_left.bind (run row17094Orientation.signs 5 0xb841b1a8b841b1a8b841) = box17094_2_gram1_run0 :=
  box17094_2_gram1_run0_eq

private def box17094_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_2_gram1_run0 0 0 4 7 (-169191628874190) false).map Grid.toRows)
private def box17094_2_gram1_left : Option (Grid 12) := box17094_2_gram1_leftRows.map Grid.ofRows
private theorem box17094_2_gram1_left_eq : splitChild? row17094Orientation.signs box17094_2_gram1_run0 0 0 4 7 (-169191628874190) false = box17094_2_gram1_left := by decide +kernel

private def box17094_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_2_gram1_run0 0 0 4 7 (-169191628874190) true).map Grid.toRows)
private def box17094_2_gram1_right : Option (Grid 12) := box17094_2_gram1_rightRows.map Grid.ofRows
private theorem box17094_2_gram1_right_eq : splitChild? row17094Orientation.signs box17094_2_gram1_run0 0 0 4 7 (-169191628874190) true = box17094_2_gram1_right := by decide +kernel

private def box17094_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_gram1_left.bind (run row17094Orientation.signs 32 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897a28797b68795b985987521844382b841a321a96084ba98b7b875b1747382a04287a1a27171a8a96471648762614286baa6b7b276a2764276b7a471a461a4a674))).map Grid.toRows)
private def box17094_2_gram2_run0 : Option (Grid 12) := box17094_2_gram2_run0Rows.map Grid.ofRows
private theorem box17094_2_gram2_run0_eq : (box17094_2_gram1_left.bind (run row17094Orientation.signs 32 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897a28797b68795b985987521844382b841a321a96084ba98b7b875b1747382a04287a1a27171a8a96471648762614286baa6b7b276a2764276b7a471a461a4a674)) = box17094_2_gram2_run0 := by decide +kernel

private def box17094_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_gram2_run0.bind (run row17094Orientation.signs 32 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897))).map Grid.toRows)
private def box17094_2_gram2_run32 : Option (Grid 12) := box17094_2_gram2_run32Rows.map Grid.ofRows
private theorem box17094_2_gram2_run32_eq : (box17094_2_gram2_run0.bind (run row17094Orientation.signs 32 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897)) = box17094_2_gram2_run32 := by decide +kernel

private def box17094_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_gram2_run32.bind (run row17094Orientation.signs 6 0x948797b6749694768795b985))).map Grid.toRows)
private def box17094_2_gram2_run64 : Option (Grid 12) := box17094_2_gram2_run64Rows.map Grid.ofRows
private theorem box17094_2_gram2_run64_eq : (box17094_2_gram2_run32.bind (run row17094Orientation.signs 6 0x948797b6749694768795b985)) = box17094_2_gram2_run64 := by decide +kernel

private theorem box17094_2_gram2_run : box17094_2_gram1_left.bind (run row17094Orientation.signs 70 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897a28797b68795b985987521844382b841a321a96084ba98b7b875b1747382a04287a1a27171a8a96471648762614286baa6b7b276a2764276b7a471a461a4a674) = box17094_2_gram2_run64 :=
  run_from_eq row17094Orientation.signs 32 38 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897a28797b68795b985987521844382b841a321a96084ba98b7b875b1747382a04287a1a27171a8a96471648762614286baa6b7b276a2764276b7a471a461a4a674 box17094_2_gram2_run0_eq (run_from_eq row17094Orientation.signs 32 6 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897 box17094_2_gram2_run32_eq (box17094_2_gram2_run64_eq))

def box17094_2_gram2 : Tree 12 := .close 70 0x948797b6749694768795b985b875b6a49783738287a194607120321094baa6b973b9b897a9b697b682b58795b9852184a983a382b34170314031a321732143212130321084bab3a871a8b897a28797b68795b985987521844382b841a321a96084ba98b7b875b1747382a04287a1a27171a8a96471648762614286baa6b7b276a2764276b7a471a461a4a674
private theorem box17094_2_gram2_checked : box17094_2_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17094_2_gram2_run (by decide +kernel)

private def box17094_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_gram1_right.bind (run row17094Orientation.signs 10 0x1083804381428042403143212130321021844276))).map Grid.toRows)
private def box17094_2_gram3_run0 : Option (Grid 12) := box17094_2_gram3_run0Rows.map Grid.ofRows
private theorem box17094_2_gram3_run0_eq : (box17094_2_gram1_right.bind (run row17094Orientation.signs 10 0x1083804381428042403143212130321021844276)) = box17094_2_gram3_run0 := by decide +kernel

private theorem box17094_2_gram3_run : box17094_2_gram1_right.bind (run row17094Orientation.signs 10 0x1083804381428042403143212130321021844276) = box17094_2_gram3_run0 :=
  box17094_2_gram3_run0_eq

def box17094_2_gram3 : Tree 12 := .close 10 0x1083804381428042403143212130321021844276
private theorem box17094_2_gram3_checked : box17094_2_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_2_gram3_run (by decide +kernel)

def box17094_2_gram1 : Tree 12 := .split 5 0xb841b1a8b841b1a8b841 4 7 (-169191628874190) box17094_2_gram2 box17094_2_gram3
private theorem box17094_2_gram1_checked : box17094_2_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_2_gram1_run box17094_2_gram1_left_eq box17094_2_gram1_right_eq box17094_2_gram2_checked box17094_2_gram3_checked

private def box17094_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_2_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_2_gram4_run0 : Option (Grid 12) := box17094_2_gram4_run0Rows.map Grid.ofRows
private theorem box17094_2_gram4_run0_eq : (box17094_2_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_2_gram4_run0 := by decide +kernel

private theorem box17094_2_gram4_run : box17094_2_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_2_gram4_run0 :=
  box17094_2_gram4_run0_eq

def box17094_2_gram4 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_2_gram4_checked : box17094_2_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_2_gram4_run (by decide +kernel)

def box17094_2_gram0 : Tree 12 := .split 23 0x7496879594609840a041403143219460213043104382863240813210b8a2b1428032402121303210b27621842140 4 7 (-132009323261337) box17094_2_gram1 box17094_2_gram4
private theorem box17094_2_gram0_checked : box17094_2_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_2_start = true :=
  Tree.checkToFrom_split_eq box17094_2_gram0_run box17094_2_gram0_left_eq box17094_2_gram0_right_eq box17094_2_gram1_checked box17094_2_gram4_checked

def box17094_2 : CoherenceTree 12 := .box box17094_2_gram0

theorem box17094_2_checked : box17094_2.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17094_2_gram0)
    box17094_2_start_eq box17094_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
