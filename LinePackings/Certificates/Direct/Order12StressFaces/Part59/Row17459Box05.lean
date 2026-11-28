module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box17459_5_start : Option (Grid 12) := box17459_5_startRows.map Grid.ofRows
private theorem box17459_5_start_eq : (some (angleStart row17459Pattern row17459Cuts (207482242207841, 208221114021707))) = box17459_5_start := by decide +kernel

private def box17459_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_5_start.bind (run row17459Orientation.signs 16 0x50b9ba42b09180914031213043b9b6986194a3544253b5439143b382b0824391))).map Grid.toRows)
private def box17459_5_gram0_run0 : Option (Grid 12) := box17459_5_gram0_run0Rows.map Grid.ofRows
private theorem box17459_5_gram0_run0_eq : (box17459_5_start.bind (run row17459Orientation.signs 16 0x50b9ba42b09180914031213043b9b6986194a3544253b5439143b382b0824391)) = box17459_5_gram0_run0 := by decide +kernel

private theorem box17459_5_gram0_run : box17459_5_start.bind (run row17459Orientation.signs 16 0x50b9ba42b09180914031213043b9b6986194a3544253b5439143b382b0824391) = box17459_5_gram0_run0 :=
  box17459_5_gram0_run0_eq

private def box17459_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_5_gram0_run0 0 0 0 5 (105740008686132) false).map Grid.toRows)
private def box17459_5_gram0_left : Option (Grid 12) := box17459_5_gram0_leftRows.map Grid.ofRows
private theorem box17459_5_gram0_left_eq : splitChild? row17459Orientation.signs box17459_5_gram0_run0 0 0 0 5 (105740008686132) false = box17459_5_gram0_left := by decide +kernel

private def box17459_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_5_gram0_run0 0 0 0 5 (105740008686132) true).map Grid.toRows)
private def box17459_5_gram0_right : Option (Grid 12) := box17459_5_gram0_rightRows.map Grid.ofRows
private theorem box17459_5_gram0_right_eq : splitChild? row17459Orientation.signs box17459_5_gram0_run0 0 0 0 5 (105740008686132) true = box17459_5_gram0_right := by decide +kernel

private theorem box17459_5_gram1_run : box17459_5_gram0_left.bind (run row17459Orientation.signs 0 0x0) = box17459_5_gram0_left :=
  run_from_zero row17459Orientation.signs 0 box17459_5_gram0_left

private def box17459_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_5_gram0_left 0 0 0 5 (67169094543237) false).map Grid.toRows)
private def box17459_5_gram1_left : Option (Grid 12) := box17459_5_gram1_leftRows.map Grid.ofRows
private theorem box17459_5_gram1_left_eq : splitChild? row17459Orientation.signs box17459_5_gram0_left 0 0 0 5 (67169094543237) false = box17459_5_gram1_left := by decide +kernel

private def box17459_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_5_gram0_left 0 0 0 5 (67169094543237) true).map Grid.toRows)
private def box17459_5_gram1_right : Option (Grid 12) := box17459_5_gram1_rightRows.map Grid.ofRows
private theorem box17459_5_gram1_right_eq : splitChild? row17459Orientation.signs box17459_5_gram0_left 0 0 0 5 (67169094543237) true = box17459_5_gram1_right := by decide +kernel

private def box17459_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_5_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520))).map Grid.toRows)
private def box17459_5_gram2_run0 : Option (Grid 12) := box17459_5_gram2_run0Rows.map Grid.ofRows
private theorem box17459_5_gram2_run0_eq : (box17459_5_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520)) = box17459_5_gram2_run0 := by decide +kernel

private theorem box17459_5_gram2_run : box17459_5_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520) = box17459_5_gram2_run0 :=
  box17459_5_gram2_run0_eq

def box17459_5_gram2 : Tree 12 := .close 5 0x60959053506265906520
private theorem box17459_5_gram2_checked : box17459_5_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_5_gram2_run (by decide +kernel)

private def box17459_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_5_gram1_right.bind (run row17459Orientation.signs 32 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975a9b4ba7492537650321074b97065745373829762876292536052b0816590765081302130321092657065b0949083805365902130321080959053215051306520))).map Grid.toRows)
private def box17459_5_gram3_run0 : Option (Grid 12) := box17459_5_gram3_run0Rows.map Grid.ofRows
private theorem box17459_5_gram3_run0_eq : (box17459_5_gram1_right.bind (run row17459Orientation.signs 32 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975a9b4ba7492537650321074b97065745373829762876292536052b0816590765081302130321092657065b0949083805365902130321080959053215051306520)) = box17459_5_gram3_run0 := by decide +kernel

private def box17459_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_5_gram3_run0.bind (run row17459Orientation.signs 17 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975))).map Grid.toRows)
private def box17459_5_gram3_run32 : Option (Grid 12) := box17459_5_gram3_run32Rows.map Grid.ofRows
private theorem box17459_5_gram3_run32_eq : (box17459_5_gram3_run0.bind (run row17459Orientation.signs 17 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975)) = box17459_5_gram3_run32 := by decide +kernel

private theorem box17459_5_gram3_run : box17459_5_gram1_right.bind (run row17459Orientation.signs 49 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975a9b4ba7492537650321074b97065745373829762876292536052b0816590765081302130321092657065b0949083805365902130321080959053215051306520) = box17459_5_gram3_run32 :=
  run_from_eq row17459Orientation.signs 32 17 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975a9b4ba7492537650321074b97065745373829762876292536052b0816590765081302130321092657065b0949083805365902130321080959053215051306520 box17459_5_gram3_run0_eq (box17459_5_gram3_run32_eq)

def box17459_5_gram3 : Tree 12 := .close 49 0x60b880b7b6a7b09797a6b096a97576a28762b6908690b6a797a6a29697a58295a975a9b4ba7492537650321074b97065745373829762876292536052b0816590765081302130321092657065b0949083805365902130321080959053215051306520
private theorem box17459_5_gram3_checked : box17459_5_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_5_gram3_run (by decide +kernel)

def box17459_5_gram1 : Tree 12 := .split 0 0x0 0 5 (67169094543237) box17459_5_gram2 box17459_5_gram3
private theorem box17459_5_gram1_checked : box17459_5_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_5_gram1_run box17459_5_gram1_left_eq box17459_5_gram1_right_eq box17459_5_gram2_checked box17459_5_gram3_checked

private def box17459_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_5_gram0_right.bind (run row17459Orientation.signs 32 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485a875a8b4b094a094a1548193519394538453a25391435043876280913241a041903140318490918061802180431076a5a1548053405391434031659043505130))).map Grid.toRows)
private def box17459_5_gram4_run0 : Option (Grid 12) := box17459_5_gram4_run0Rows.map Grid.ofRows
private theorem box17459_5_gram4_run0_eq : (box17459_5_gram0_right.bind (run row17459Orientation.signs 32 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485a875a8b4b094a094a1548193519394538453a25391435043876280913241a041903140318490918061802180431076a5a1548053405391434031659043505130)) = box17459_5_gram4_run0 := by decide +kernel

private def box17459_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_5_gram4_run0.bind (run row17459Orientation.signs 32 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485))).map Grid.toRows)
private def box17459_5_gram4_run32 : Option (Grid 12) := box17459_5_gram4_run32Rows.map Grid.ofRows
private theorem box17459_5_gram4_run32_eq : (box17459_5_gram4_run0.bind (run row17459Orientation.signs 32 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485)) = box17459_5_gram4_run32 := by decide +kernel

private theorem box17459_5_gram4_run : box17459_5_gram0_right.bind (run row17459Orientation.signs 64 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485a875a8b4b094a094a1548193519394538453a25391435043876280913241a041903140318490918061802180431076a5a1548053405391434031659043505130) = box17459_5_gram4_run32 :=
  run_from_eq row17459Orientation.signs 32 32 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485a875a8b4b094a094a1548193519394538453a25391435043876280913241a041903140318490918061802180431076a5a1548053405391434031659043505130 box17459_5_gram4_run0_eq (box17459_5_gram4_run32_eq)

def box17459_5_gram4 : Tree 12 := .close 64 0x65936532634164a032406310431061b960b961b8b6a7a086ba85a8b4b594b0948453904376a2ba42b981b281a0414031b69064909180a86042504310a2869485a875a8b4b094a094a1548193519394538453a25391435043876280913241a041903140318490918061802180431076a5a1548053405391434031659043505130
private theorem box17459_5_gram4_checked : box17459_5_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_5_gram4_run (by decide +kernel)

def box17459_5_gram0 : Tree 12 := .split 16 0x50b9ba42b09180914031213043b9b6986194a3544253b5439143b382b0824391 0 5 (105740008686132) box17459_5_gram1 box17459_5_gram4
private theorem box17459_5_gram0_checked : box17459_5_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_5_start = true :=
  Tree.checkToFrom_split_eq box17459_5_gram0_run box17459_5_gram0_left_eq box17459_5_gram0_right_eq box17459_5_gram1_checked box17459_5_gram4_checked

def box17459_5 : CoherenceTree 12 := .box box17459_5_gram0

theorem box17459_5_checked : box17459_5.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box17459_5_gram0)
    box17459_5_start_eq box17459_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
