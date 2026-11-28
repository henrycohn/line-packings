module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1585_run : box27686_28_gram1584_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1584_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1584_left

private def box27686_28_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1584_left 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1585_left : Option (Grid 12) := box27686_28_gram1585_leftRows.map Grid.ofRows
private theorem box27686_28_gram1585_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1584_left 0 0 3 7 (79764736570182) false = box27686_28_gram1585_left := by decide +kernel

private def box27686_28_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1584_left 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1585_right : Option (Grid 12) := box27686_28_gram1585_rightRows.map Grid.ofRows
private theorem box27686_28_gram1585_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1584_left 0 0 3 7 (79764736570182) true = box27686_28_gram1585_right := by decide +kernel

private def box27686_28_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1585_left.bind (run row27686Orientation.signs 32 0xa87187317194819397839173817387a19871973171949174819397839173817387a17194917481939783917387a198719731917481939783917387a19871819397839173987197319180917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1586_run0 : Option (Grid 12) := box27686_28_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1586_run0_eq : (box27686_28_gram1585_left.bind (run row27686Orientation.signs 32 0xa87187317194819397839173817387a19871973171949174819397839173817387a17194917481939783917387a198719731917481939783917387a19871819397839173987197319180917497839830807387a187a3a3717031)) = box27686_28_gram1586_run0 := by decide +kernel

private def box27686_28_gram1586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1586_run0.bind (run row27686Orientation.signs 13 0xa87187317194819397839173817387a198719731719491748193))).map Grid.toRows)
private def box27686_28_gram1586_run32 : Option (Grid 12) := box27686_28_gram1586_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1586_run32_eq : (box27686_28_gram1586_run0.bind (run row27686Orientation.signs 13 0xa87187317194819397839173817387a198719731719491748193)) = box27686_28_gram1586_run32 := by decide +kernel

private theorem box27686_28_gram1586_run : box27686_28_gram1585_left.bind (run row27686Orientation.signs 45 0xa87187317194819397839173817387a19871973171949174819397839173817387a17194917481939783917387a198719731917481939783917387a19871819397839173987197319180917497839830807387a187a3a3717031) = box27686_28_gram1586_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa87187317194819397839173817387a19871973171949174819397839173817387a17194917481939783917387a198719731917481939783917387a19871819397839173987197319180917497839830807387a187a3a3717031 box27686_28_gram1586_run0_eq (box27686_28_gram1586_run32_eq)

def box27686_28_gram1586 : Tree 12 := .close 45 0xa87187317194819397839173817387a19871973171949174819397839173817387a17194917481939783917387a198719731917481939783917387a19871819397839173987197319180917497839830807387a187a3a3717031
private theorem box27686_28_gram1586_checked : box27686_28_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1585_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1586_run (by decide +kernel)

private def box27686_28_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1585_right.bind (run row27686Orientation.signs 18 0x87a18731819391739174978387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1587_run0 : Option (Grid 12) := box27686_28_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1587_run0_eq : (box27686_28_gram1585_right.bind (run row27686Orientation.signs 18 0x87a18731819391739174978387a1873181939173917497839830807387a187a3a3717031)) = box27686_28_gram1587_run0 := by decide +kernel

private theorem box27686_28_gram1587_run : box27686_28_gram1585_right.bind (run row27686Orientation.signs 18 0x87a18731819391739174978387a1873181939173917497839830807387a187a3a3717031) = box27686_28_gram1587_run0 :=
  box27686_28_gram1587_run0_eq

def box27686_28_gram1587 : Tree 12 := .close 18 0x87a18731819391739174978387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_28_gram1587_checked : box27686_28_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1585_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1587_run (by decide +kernel)

def box27686_28_gram1585 : Tree 12 := .split 0 0x0 3 7 (79764736570182) box27686_28_gram1586 box27686_28_gram1587
theorem box27686_28_gram1585_checked : box27686_28_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1584_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1585_run box27686_28_gram1585_left_eq box27686_28_gram1585_right_eq box27686_28_gram1586_checked box27686_28_gram1587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
