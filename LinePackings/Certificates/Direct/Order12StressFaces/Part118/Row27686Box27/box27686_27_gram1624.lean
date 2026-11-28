module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1623_left.bind (run row27686Orientation.signs 8 0x3210a27321303210a471a37132718731))).map Grid.toRows)
private def box27686_27_gram1624_run0 : Option (Grid 12) := box27686_27_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1624_run0_eq : (box27686_27_gram1623_left.bind (run row27686Orientation.signs 8 0x3210a27321303210a471a37132718731)) = box27686_27_gram1624_run0 := by decide +kernel

private theorem box27686_27_gram1624_run : box27686_27_gram1623_left.bind (run row27686Orientation.signs 8 0x3210a27321303210a471a37132718731) = box27686_27_gram1624_run0 :=
  box27686_27_gram1624_run0_eq

private def box27686_27_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1624_run0 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram1624_left : Option (Grid 12) := box27686_27_gram1624_leftRows.map Grid.ofRows
private theorem box27686_27_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1624_run0 0 0 3 7 (102968586979595) false = box27686_27_gram1624_left := by decide +kernel

private def box27686_27_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1624_run0 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram1624_right : Option (Grid 12) := box27686_27_gram1624_rightRows.map Grid.ofRows
private theorem box27686_27_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1624_run0 0 0 3 7 (102968586979595) true = box27686_27_gram1624_right := by decide +kernel

private def box27686_27_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1624_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_27_gram1625_run0 : Option (Grid 12) := box27686_27_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1625_run0_eq : (box27686_27_gram1624_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_27_gram1625_run0 := by decide +kernel

private theorem box27686_27_gram1625_run : box27686_27_gram1624_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_27_gram1625_run0 :=
  box27686_27_gram1625_run0_eq

private def box27686_27_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1625_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
private def box27686_27_gram1625_left : Option (Grid 12) := box27686_27_gram1625_leftRows.map Grid.ofRows
private theorem box27686_27_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1625_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1625_left := by decide +kernel

private def box27686_27_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1625_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
private def box27686_27_gram1625_right : Option (Grid 12) := box27686_27_gram1625_rightRows.map Grid.ofRows
private theorem box27686_27_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1625_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1625_right := by decide +kernel

private def box27686_27_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1625_left.bind (run row27686Orientation.signs 29 0x873187a0a09881938073a9719871a94197418741903170317194917497839183817387a184a1a08184909180983084a78173a073807387a1a471))).map Grid.toRows)
private def box27686_27_gram1626_run0 : Option (Grid 12) := box27686_27_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1626_run0_eq : (box27686_27_gram1625_left.bind (run row27686Orientation.signs 29 0x873187a0a09881938073a9719871a94197418741903170317194917497839183817387a184a1a08184909180983084a78173a073807387a1a471)) = box27686_27_gram1626_run0 := by decide +kernel

private theorem box27686_27_gram1626_run : box27686_27_gram1625_left.bind (run row27686Orientation.signs 29 0x873187a0a09881938073a9719871a94197418741903170317194917497839183817387a184a1a08184909180983084a78173a073807387a1a471) = box27686_27_gram1626_run0 :=
  box27686_27_gram1626_run0_eq

def box27686_27_gram1626 : Tree 12 := .close 29 0x873187a0a09881938073a9719871a94197418741903170317194917497839183817387a184a1a08184909180983084a78173a073807387a1a471
private theorem box27686_27_gram1626_checked : box27686_27_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1625_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1626_run (by decide +kernel)

private def box27686_27_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1625_right.bind (run row27686Orientation.signs 20 0x87a18791978197417194917497839183817387a18731819391739174978387a198308173807387a1))).map Grid.toRows)
private def box27686_27_gram1627_run0 : Option (Grid 12) := box27686_27_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1627_run0_eq : (box27686_27_gram1625_right.bind (run row27686Orientation.signs 20 0x87a18791978197417194917497839183817387a18731819391739174978387a198308173807387a1)) = box27686_27_gram1627_run0 := by decide +kernel

private theorem box27686_27_gram1627_run : box27686_27_gram1625_right.bind (run row27686Orientation.signs 20 0x87a18791978197417194917497839183817387a18731819391739174978387a198308173807387a1) = box27686_27_gram1627_run0 :=
  box27686_27_gram1627_run0_eq

def box27686_27_gram1627 : Tree 12 := .close 20 0x87a18791978197417194917497839183817387a18731819391739174978387a198308173807387a1
private theorem box27686_27_gram1627_checked : box27686_27_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1625_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1627_run (by decide +kernel)

def box27686_27_gram1625 : Tree 12 := .split 3 0x87a3a3717031 1 10 (84708178831131) box27686_27_gram1626 box27686_27_gram1627
private theorem box27686_27_gram1625_checked : box27686_27_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1624_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1625_run box27686_27_gram1625_left_eq box27686_27_gram1625_right_eq box27686_27_gram1626_checked box27686_27_gram1627_checked

private def box27686_27_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1624_right.bind (run row27686Orientation.signs 32 0x87a18791978198719741a18791748174978391837183817387a187318490984081938173807387a140818471903184909174978391839173817387a1983084a78173807387a187a282a1a2712130827332102130327187317031))).map Grid.toRows)
private def box27686_27_gram1628_run0 : Option (Grid 12) := box27686_27_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1628_run0_eq : (box27686_27_gram1624_right.bind (run row27686Orientation.signs 32 0x87a18791978198719741a18791748174978391837183817387a187318490984081938173807387a140818471903184909174978391839173817387a1983084a78173807387a187a282a1a2712130827332102130327187317031)) = box27686_27_gram1628_run0 := by decide +kernel

private def box27686_27_gram1628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1628_run0.bind (run row27686Orientation.signs 13 0x87a18791978198719741a18791748174978391837183817387a1))).map Grid.toRows)
private def box27686_27_gram1628_run32 : Option (Grid 12) := box27686_27_gram1628_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1628_run32_eq : (box27686_27_gram1628_run0.bind (run row27686Orientation.signs 13 0x87a18791978198719741a18791748174978391837183817387a1)) = box27686_27_gram1628_run32 := by decide +kernel

private theorem box27686_27_gram1628_run : box27686_27_gram1624_right.bind (run row27686Orientation.signs 45 0x87a18791978198719741a18791748174978391837183817387a187318490984081938173807387a140818471903184909174978391839173817387a1983084a78173807387a187a282a1a2712130827332102130327187317031) = box27686_27_gram1628_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x87a18791978198719741a18791748174978391837183817387a187318490984081938173807387a140818471903184909174978391839173817387a1983084a78173807387a187a282a1a2712130827332102130327187317031 box27686_27_gram1628_run0_eq (box27686_27_gram1628_run32_eq)

def box27686_27_gram1628 : Tree 12 := .close 45 0x87a18791978198719741a18791748174978391837183817387a187318490984081938173807387a140818471903184909174978391839173817387a1983084a78173807387a187a282a1a2712130827332102130327187317031
private theorem box27686_27_gram1628_checked : box27686_27_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1624_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1628_run (by decide +kernel)

def box27686_27_gram1624 : Tree 12 := .split 8 0x3210a27321303210a471a37132718731 3 7 (102968586979595) box27686_27_gram1625 box27686_27_gram1628
theorem box27686_27_gram1624_checked : box27686_27_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1623_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1624_run box27686_27_gram1624_left_eq box27686_27_gram1624_right_eq box27686_27_gram1625_checked box27686_27_gram1628_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
