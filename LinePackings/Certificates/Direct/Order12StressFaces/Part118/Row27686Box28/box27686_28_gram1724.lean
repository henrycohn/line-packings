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
private def box27686_28_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1723_left.bind (run row27686Orientation.signs 7 0x3210a27321303210a37132718731))).map Grid.toRows)
private def box27686_28_gram1724_run0 : Option (Grid 12) := box27686_28_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1724_run0_eq : (box27686_28_gram1723_left.bind (run row27686Orientation.signs 7 0x3210a27321303210a37132718731)) = box27686_28_gram1724_run0 := by decide +kernel

private theorem box27686_28_gram1724_run : box27686_28_gram1723_left.bind (run row27686Orientation.signs 7 0x3210a27321303210a37132718731) = box27686_28_gram1724_run0 :=
  box27686_28_gram1724_run0_eq

private def box27686_28_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1724_run0 0 0 3 7 (103288366973610) false).map Grid.toRows)
private def box27686_28_gram1724_left : Option (Grid 12) := box27686_28_gram1724_leftRows.map Grid.ofRows
private theorem box27686_28_gram1724_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1724_run0 0 0 3 7 (103288366973610) false = box27686_28_gram1724_left := by decide +kernel

private def box27686_28_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1724_run0 0 0 3 7 (103288366973610) true).map Grid.toRows)
private def box27686_28_gram1724_right : Option (Grid 12) := box27686_28_gram1724_rightRows.map Grid.ofRows
private theorem box27686_28_gram1724_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1724_run0 0 0 3 7 (103288366973610) true = box27686_28_gram1724_right := by decide +kernel

private def box27686_28_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1724_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_28_gram1725_run0 : Option (Grid 12) := box27686_28_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1725_run0_eq : (box27686_28_gram1724_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram1725_run0 := by decide +kernel

private theorem box27686_28_gram1725_run : box27686_28_gram1724_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram1725_run0 :=
  box27686_28_gram1725_run0_eq

private def box27686_28_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1725_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
private def box27686_28_gram1725_left : Option (Grid 12) := box27686_28_gram1725_leftRows.map Grid.ofRows
private theorem box27686_28_gram1725_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1725_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1725_left := by decide +kernel

private def box27686_28_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1725_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
private def box27686_28_gram1725_right : Option (Grid 12) := box27686_28_gram1725_rightRows.map Grid.ofRows
private theorem box27686_28_gram1725_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1725_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1725_right := by decide +kernel

private def box27686_28_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1725_left.bind (run row27686Orientation.signs 18 0xa8718731719481939783973187317194917497839183817387a1918098308173807387a1))).map Grid.toRows)
private def box27686_28_gram1726_run0 : Option (Grid 12) := box27686_28_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1726_run0_eq : (box27686_28_gram1725_left.bind (run row27686Orientation.signs 18 0xa8718731719481939783973187317194917497839183817387a1918098308173807387a1)) = box27686_28_gram1726_run0 := by decide +kernel

private theorem box27686_28_gram1726_run : box27686_28_gram1725_left.bind (run row27686Orientation.signs 18 0xa8718731719481939783973187317194917497839183817387a1918098308173807387a1) = box27686_28_gram1726_run0 :=
  box27686_28_gram1726_run0_eq

def box27686_28_gram1726 : Tree 12 := .close 18 0xa8718731719481939783973187317194917497839183817387a1918098308173807387a1
private theorem box27686_28_gram1726_checked : box27686_28_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1725_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1726_run (by decide +kernel)

private def box27686_28_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1725_right.bind (run row27686Orientation.signs 20 0x87317194819387a1917497839173817387a18731819391749783918098308173807387a187a3a371))).map Grid.toRows)
private def box27686_28_gram1727_run0 : Option (Grid 12) := box27686_28_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1727_run0_eq : (box27686_28_gram1725_right.bind (run row27686Orientation.signs 20 0x87317194819387a1917497839173817387a18731819391749783918098308173807387a187a3a371)) = box27686_28_gram1727_run0 := by decide +kernel

private theorem box27686_28_gram1727_run : box27686_28_gram1725_right.bind (run row27686Orientation.signs 20 0x87317194819387a1917497839173817387a18731819391749783918098308173807387a187a3a371) = box27686_28_gram1727_run0 :=
  box27686_28_gram1727_run0_eq

def box27686_28_gram1727 : Tree 12 := .close 20 0x87317194819387a1917497839173817387a18731819391749783918098308173807387a187a3a371
private theorem box27686_28_gram1727_checked : box27686_28_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1725_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1727_run (by decide +kernel)

def box27686_28_gram1725 : Tree 12 := .split 1 0x7031 1 10 (85142843986937) box27686_28_gram1726 box27686_28_gram1727
private theorem box27686_28_gram1725_checked : box27686_28_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1724_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1725_run box27686_28_gram1725_left_eq box27686_28_gram1725_right_eq box27686_28_gram1726_checked box27686_28_gram1727_checked

private def box27686_28_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1724_right.bind (run row27686Orientation.signs 28 0x87a187318193718381739174978387a18193917497839173817387a198308173807387a187a282a1a2718273213032102130327187317031))).map Grid.toRows)
private def box27686_28_gram1728_run0 : Option (Grid 12) := box27686_28_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1728_run0_eq : (box27686_28_gram1724_right.bind (run row27686Orientation.signs 28 0x87a187318193718381739174978387a18193917497839173817387a198308173807387a187a282a1a2718273213032102130327187317031)) = box27686_28_gram1728_run0 := by decide +kernel

private theorem box27686_28_gram1728_run : box27686_28_gram1724_right.bind (run row27686Orientation.signs 28 0x87a187318193718381739174978387a18193917497839173817387a198308173807387a187a282a1a2718273213032102130327187317031) = box27686_28_gram1728_run0 :=
  box27686_28_gram1728_run0_eq

def box27686_28_gram1728 : Tree 12 := .close 28 0x87a187318193718381739174978387a18193917497839173817387a198308173807387a187a282a1a2718273213032102130327187317031
private theorem box27686_28_gram1728_checked : box27686_28_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1724_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1728_run (by decide +kernel)

def box27686_28_gram1724 : Tree 12 := .split 7 0x3210a27321303210a37132718731 3 7 (103288366973610) box27686_28_gram1725 box27686_28_gram1728
theorem box27686_28_gram1724_checked : box27686_28_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1723_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1724_run box27686_28_gram1724_left_eq box27686_28_gram1724_right_eq box27686_28_gram1725_checked box27686_28_gram1728_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
