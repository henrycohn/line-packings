module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17459_7_start : Option (Grid 12) := box17459_7_startRows.map Grid.ofRows
private theorem box17459_7_start_eq : (some (angleStart row17459Pattern row17459Cuts (208590549928640, 208959985835573))) = box17459_7_start := by decide +kernel

private def box17459_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_7_start.bind (run row17459Orientation.signs 8 0x97a5a9b4ba42403143b94253b0825082))).map Grid.toRows)
private def box17459_7_gram0_run0 : Option (Grid 12) := box17459_7_gram0_run0Rows.map Grid.ofRows
private theorem box17459_7_gram0_run0_eq : (box17459_7_start.bind (run row17459Orientation.signs 8 0x97a5a9b4ba42403143b94253b0825082)) = box17459_7_gram0_run0 := by decide +kernel

private theorem box17459_7_gram0_run : box17459_7_start.bind (run row17459Orientation.signs 8 0x97a5a9b4ba42403143b94253b0825082) = box17459_7_gram0_run0 :=
  box17459_7_gram0_run0_eq

private def box17459_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_7_gram0_run0 0 0 0 5 (103968197367000) false).map Grid.toRows)
private def box17459_7_gram0_left : Option (Grid 12) := box17459_7_gram0_leftRows.map Grid.ofRows
private theorem box17459_7_gram0_left_eq : splitChild? row17459Orientation.signs box17459_7_gram0_run0 0 0 0 5 (103968197367000) false = box17459_7_gram0_left := by decide +kernel

private def box17459_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_7_gram0_run0 0 0 0 5 (103968197367000) true).map Grid.toRows)
private def box17459_7_gram0_right : Option (Grid 12) := box17459_7_gram0_rightRows.map Grid.ofRows
private theorem box17459_7_gram0_right_eq : splitChild? row17459Orientation.signs box17459_7_gram0_run0 0 0 0 5 (103968197367000) true = box17459_7_gram0_right := by decide +kernel

private def box17459_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_7_gram0_left.bind (run row17459Orientation.signs 2 0x90537052))).map Grid.toRows)
private def box17459_7_gram1_run0 : Option (Grid 12) := box17459_7_gram1_run0Rows.map Grid.ofRows
private theorem box17459_7_gram1_run0_eq : (box17459_7_gram0_left.bind (run row17459Orientation.signs 2 0x90537052)) = box17459_7_gram1_run0 := by decide +kernel

private theorem box17459_7_gram1_run : box17459_7_gram0_left.bind (run row17459Orientation.signs 2 0x90537052) = box17459_7_gram1_run0 :=
  box17459_7_gram1_run0_eq

private def box17459_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_7_gram1_run0 0 0 0 5 (67825979754534) false).map Grid.toRows)
private def box17459_7_gram1_left : Option (Grid 12) := box17459_7_gram1_leftRows.map Grid.ofRows
private theorem box17459_7_gram1_left_eq : splitChild? row17459Orientation.signs box17459_7_gram1_run0 0 0 0 5 (67825979754534) false = box17459_7_gram1_left := by decide +kernel

private def box17459_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_7_gram1_run0 0 0 0 5 (67825979754534) true).map Grid.toRows)
private def box17459_7_gram1_right : Option (Grid 12) := box17459_7_gram1_rightRows.map Grid.ofRows
private theorem box17459_7_gram1_right_eq : splitChild? row17459Orientation.signs box17459_7_gram1_run0 0 0 0 5 (67825979754534) true = box17459_7_gram1_right := by decide +kernel

private def box17459_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_7_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520))).map Grid.toRows)
private def box17459_7_gram2_run0 : Option (Grid 12) := box17459_7_gram2_run0Rows.map Grid.ofRows
private theorem box17459_7_gram2_run0_eq : (box17459_7_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520)) = box17459_7_gram2_run0 := by decide +kernel

private theorem box17459_7_gram2_run : box17459_7_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520) = box17459_7_gram2_run0 :=
  box17459_7_gram2_run0_eq

def box17459_7_gram2 : Tree 12 := .close 5 0x60959053506265906520
private theorem box17459_7_gram2_checked : box17459_7_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_7_gram2_run (by decide +kernel)

private def box17459_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_7_gram1_right.bind (run row17459Orientation.signs 32 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba74925382536052b0816590975076508130321074b997a6a985a87592657065b0949083745380537382876260526590975076502130321080959053b6426590215051306520))).map Grid.toRows)
private def box17459_7_gram3_run0 : Option (Grid 12) := box17459_7_gram3_run0Rows.map Grid.ofRows
private theorem box17459_7_gram3_run0_eq : (box17459_7_gram1_right.bind (run row17459Orientation.signs 32 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba74925382536052b0816590975076508130321074b997a6a985a87592657065b0949083745380537382876260526590975076502130321080959053b6426590215051306520)) = box17459_7_gram3_run0 := by decide +kernel

private def box17459_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_7_gram3_run0.bind (run row17459Orientation.signs 20 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba7492538253))).map Grid.toRows)
private def box17459_7_gram3_run32 : Option (Grid 12) := box17459_7_gram3_run32Rows.map Grid.ofRows
private theorem box17459_7_gram3_run32_eq : (box17459_7_gram3_run0.bind (run row17459Orientation.signs 20 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba7492538253)) = box17459_7_gram3_run32 := by decide +kernel

private theorem box17459_7_gram3_run : box17459_7_gram1_right.bind (run row17459Orientation.signs 52 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba74925382536052b0816590975076508130321074b997a6a985a87592657065b0949083745380537382876260526590975076502130321080959053b6426590215051306520) = box17459_7_gram3_run32 :=
  run_from_eq row17459Orientation.signs 32 20 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba74925382536052b0816590975076508130321074b997a6a985a87592657065b0949083745380537382876260526590975076502130321080959053b6426590215051306520 box17459_7_gram3_run0_eq (box17459_7_gram3_run32_eq)

def box17459_7_gram3 : Tree 12 := .close 52 0x80b7b09790b680b697a6b096a975a9b4ba74708297628762b690869074b9b6a797a6ba74925382536052b0816590975076508130321074b997a6a985a87592657065b0949083745380537382876260526590975076502130321080959053b6426590215051306520
private theorem box17459_7_gram3_checked : box17459_7_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_7_gram3_run (by decide +kernel)

def box17459_7_gram1 : Tree 12 := .split 2 0x90537052 0 5 (67825979754534) box17459_7_gram2 box17459_7_gram3
private theorem box17459_7_gram1_checked : box17459_7_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_7_gram1_run box17459_7_gram1_left_eq box17459_7_gram1_right_eq box17459_7_gram2_checked box17459_7_gram3_checked

private def box17459_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_7_gram0_right.bind (run row17459Orientation.signs 32 0xa096a9b49043b981a0414031ba90a9604310a0869485a8b4a194b094a0948193945384539143a04190314031849091804310a154805340539143403143505130))).map Grid.toRows)
private def box17459_7_gram4_run0 : Option (Grid 12) := box17459_7_gram4_run0Rows.map Grid.ofRows
private theorem box17459_7_gram4_run0_eq : (box17459_7_gram0_right.bind (run row17459Orientation.signs 32 0xa096a9b49043b981a0414031ba90a9604310a0869485a8b4a194b094a0948193945384539143a04190314031849091804310a154805340539143403143505130)) = box17459_7_gram4_run0 := by decide +kernel

private theorem box17459_7_gram4_run : box17459_7_gram0_right.bind (run row17459Orientation.signs 32 0xa096a9b49043b981a0414031ba90a9604310a0869485a8b4a194b094a0948193945384539143a04190314031849091804310a154805340539143403143505130) = box17459_7_gram4_run0 :=
  box17459_7_gram4_run0_eq

def box17459_7_gram4 : Tree 12 := .close 32 0xa096a9b49043b981a0414031ba90a9604310a0869485a8b4a194b094a0948193945384539143a04190314031849091804310a154805340539143403143505130
private theorem box17459_7_gram4_checked : box17459_7_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_7_gram4_run (by decide +kernel)

def box17459_7_gram0 : Tree 12 := .split 8 0x97a5a9b4ba42403143b94253b0825082 0 5 (103968197367000) box17459_7_gram1 box17459_7_gram4
private theorem box17459_7_gram0_checked : box17459_7_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_7_start = true :=
  Tree.checkToFrom_split_eq box17459_7_gram0_run box17459_7_gram0_left_eq box17459_7_gram0_right_eq box17459_7_gram1_checked box17459_7_gram4_checked

def box17459_7 : CoherenceTree 12 := .box box17459_7_gram0

theorem box17459_7_checked : box17459_7.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17459_7_gram0)
    box17459_7_start_eq box17459_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
