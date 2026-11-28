module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1656_left.bind (run row27686Orientation.signs 19 0x73212130321082732130321080737032a2512130321092408230213043713271873175317031))).map Grid.toRows)
private def box27686_19_gram1657_run0 : Option (Grid 12) := box27686_19_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1657_run0_eq : (box27686_19_gram1656_left.bind (run row27686Orientation.signs 19 0x73212130321082732130321080737032a2512130321092408230213043713271873175317031)) = box27686_19_gram1657_run0 := by decide +kernel

private theorem box27686_19_gram1657_run : box27686_19_gram1656_left.bind (run row27686Orientation.signs 19 0x73212130321082732130321080737032a2512130321092408230213043713271873175317031) = box27686_19_gram1657_run0 :=
  box27686_19_gram1657_run0_eq

private def box27686_19_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1657_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram1657_left : Option (Grid 12) := box27686_19_gram1657_leftRows.map Grid.ofRows
private theorem box27686_19_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1657_run0 0 0 1 10 (92719166090920) false = box27686_19_gram1657_left := by decide +kernel

private def box27686_19_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1657_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram1657_right : Option (Grid 12) := box27686_19_gram1657_rightRows.map Grid.ofRows
private theorem box27686_19_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1657_run0 0 0 1 10 (92719166090920) true = box27686_19_gram1657_right := by decide +kernel

private def box27686_19_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1657_left.bind (run row27686Orientation.signs 24 0x409884a7a487804387a184a14081a47184714371873180318490984071a884a781a78493807387a282a1a471a2719830))).map Grid.toRows)
private def box27686_19_gram1658_run0 : Option (Grid 12) := box27686_19_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1658_run0_eq : (box27686_19_gram1657_left.bind (run row27686Orientation.signs 24 0x409884a7a487804387a184a14081a47184714371873180318490984071a884a781a78493807387a282a1a471a2719830)) = box27686_19_gram1658_run0 := by decide +kernel

private theorem box27686_19_gram1658_run : box27686_19_gram1657_left.bind (run row27686Orientation.signs 24 0x409884a7a487804387a184a14081a47184714371873180318490984071a884a781a78493807387a282a1a471a2719830) = box27686_19_gram1658_run0 :=
  box27686_19_gram1658_run0_eq

def box27686_19_gram1658 : Tree 12 := .close 24 0x409884a7a487804387a184a14081a47184714371873180318490984071a884a781a78493807387a282a1a471a2719830
private theorem box27686_19_gram1658_checked : box27686_19_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1657_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1658_run (by decide +kernel)

private def box27686_19_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1657_right.bind (run row27686Orientation.signs 7 0xa051a321502175a152a1a471a271))).map Grid.toRows)
private def box27686_19_gram1659_run0 : Option (Grid 12) := box27686_19_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1659_run0_eq : (box27686_19_gram1657_right.bind (run row27686Orientation.signs 7 0xa051a321502175a152a1a471a271)) = box27686_19_gram1659_run0 := by decide +kernel

private theorem box27686_19_gram1659_run : box27686_19_gram1657_right.bind (run row27686Orientation.signs 7 0xa051a321502175a152a1a471a271) = box27686_19_gram1659_run0 :=
  box27686_19_gram1659_run0_eq

private def box27686_19_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1659_run0 0 0 3 7 (134120852688185) false).map Grid.toRows)
private def box27686_19_gram1659_left : Option (Grid 12) := box27686_19_gram1659_leftRows.map Grid.ofRows
private theorem box27686_19_gram1659_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1659_run0 0 0 3 7 (134120852688185) false = box27686_19_gram1659_left := by decide +kernel

private def box27686_19_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1659_run0 0 0 3 7 (134120852688185) true).map Grid.toRows)
private def box27686_19_gram1659_right : Option (Grid 12) := box27686_19_gram1659_rightRows.map Grid.ofRows
private theorem box27686_19_gram1659_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1659_run0 0 0 3 7 (134120852688185) true = box27686_19_gram1659_right := by decide +kernel

private def box27686_19_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1659_left.bind (run row27686Orientation.signs 28 0x96b8602192a08490a980a480a9409840862061734081923184a06320408160218490984084a78273807387a187a282a182739173a0737031))).map Grid.toRows)
private def box27686_19_gram1660_run0 : Option (Grid 12) := box27686_19_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1660_run0_eq : (box27686_19_gram1659_left.bind (run row27686Orientation.signs 28 0x96b8602192a08490a980a480a9409840862061734081923184a06320408160218490984084a78273807387a187a282a182739173a0737031)) = box27686_19_gram1660_run0 := by decide +kernel

private theorem box27686_19_gram1660_run : box27686_19_gram1659_left.bind (run row27686Orientation.signs 28 0x96b8602192a08490a980a480a9409840862061734081923184a06320408160218490984084a78273807387a187a282a182739173a0737031) = box27686_19_gram1660_run0 :=
  box27686_19_gram1660_run0_eq

private def box27686_19_gram1660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1660_run0 0 0 1 7 (-68789992870503) false).map Grid.toRows)
private def box27686_19_gram1660_left : Option (Grid 12) := box27686_19_gram1660_leftRows.map Grid.ofRows
private theorem box27686_19_gram1660_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1660_run0 0 0 1 7 (-68789992870503) false = box27686_19_gram1660_left := by decide +kernel

private def box27686_19_gram1660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1660_run0 0 0 1 7 (-68789992870503) true).map Grid.toRows)
private def box27686_19_gram1660_right : Option (Grid 12) := box27686_19_gram1660_rightRows.map Grid.ofRows
private theorem box27686_19_gram1660_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1660_run0 0 0 1 7 (-68789992870503) true = box27686_19_gram1660_right := by decide +kernel

private def box27686_19_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1660_left.bind (run row27686Orientation.signs 8 0xa084807387a14081a471847170517031))).map Grid.toRows)
private def box27686_19_gram1661_run0 : Option (Grid 12) := box27686_19_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1661_run0_eq : (box27686_19_gram1660_left.bind (run row27686Orientation.signs 8 0xa084807387a14081a471847170517031)) = box27686_19_gram1661_run0 := by decide +kernel

private theorem box27686_19_gram1661_run : box27686_19_gram1660_left.bind (run row27686Orientation.signs 8 0xa084807387a14081a471847170517031) = box27686_19_gram1661_run0 :=
  box27686_19_gram1661_run0_eq

def box27686_19_gram1661 : Tree 12 := .close 8 0xa084807387a14081a471847170517031
private theorem box27686_19_gram1661_checked : box27686_19_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1660_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1661_run (by decide +kernel)

private def box27686_19_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1660_right.bind (run row27686Orientation.signs 32 0x98b69675978387a1957195418621762182a0984096b861759783408154715431762184a09840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031))).map Grid.toRows)
private def box27686_19_gram1662_run0 : Option (Grid 12) := box27686_19_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1662_run0_eq : (box27686_19_gram1660_right.bind (run row27686Orientation.signs 32 0x98b69675978387a1957195418621762182a0984096b861759783408154715431762184a09840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031)) = box27686_19_gram1662_run0 := by decide +kernel

private def box27686_19_gram1662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1662_run0.bind (run row27686Orientation.signs 5 0x98b69675978387a19571))).map Grid.toRows)
private def box27686_19_gram1662_run32 : Option (Grid 12) := box27686_19_gram1662_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1662_run32_eq : (box27686_19_gram1662_run0.bind (run row27686Orientation.signs 5 0x98b69675978387a19571)) = box27686_19_gram1662_run32 := by decide +kernel

private theorem box27686_19_gram1662_run : box27686_19_gram1660_right.bind (run row27686Orientation.signs 37 0x98b69675978387a1957195418621762182a0984096b861759783408154715431762184a09840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031) = box27686_19_gram1662_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69675978387a1957195418621762182a0984096b861759783408154715431762184a09840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031 box27686_19_gram1662_run0_eq (box27686_19_gram1662_run32_eq)

def box27686_19_gram1662 : Tree 12 := .close 37 0x98b69675978387a1957195418621762182a0984096b861759783408154715431762184a09840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031
private theorem box27686_19_gram1662_checked : box27686_19_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1660_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1662_run (by decide +kernel)

def box27686_19_gram1660 : Tree 12 := .split 28 0x96b8602192a08490a980a480a9409840862061734081923184a06320408160218490984084a78273807387a187a282a182739173a0737031 1 7 (-68789992870503) box27686_19_gram1661 box27686_19_gram1662
private theorem box27686_19_gram1660_checked : box27686_19_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1659_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1660_run box27686_19_gram1660_left_eq box27686_19_gram1660_right_eq box27686_19_gram1661_checked box27686_19_gram1662_checked

private def box27686_19_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1659_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_19_gram1663_run0 : Option (Grid 12) := box27686_19_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1663_run0_eq : (box27686_19_gram1659_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_19_gram1663_run0 := by decide +kernel

private theorem box27686_19_gram1663_run : box27686_19_gram1659_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_19_gram1663_run0 :=
  box27686_19_gram1663_run0_eq

def box27686_19_gram1663 : Tree 12 := .close 2 0xa1757531
private theorem box27686_19_gram1663_checked : box27686_19_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1659_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1663_run (by decide +kernel)

def box27686_19_gram1659 : Tree 12 := .split 7 0xa051a321502175a152a1a471a271 3 7 (134120852688185) box27686_19_gram1660 box27686_19_gram1663
private theorem box27686_19_gram1659_checked : box27686_19_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1657_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1659_run box27686_19_gram1659_left_eq box27686_19_gram1659_right_eq box27686_19_gram1660_checked box27686_19_gram1663_checked

def box27686_19_gram1657 : Tree 12 := .split 19 0x73212130321082732130321080737032a2512130321092408230213043713271873175317031 1 10 (92719166090920) box27686_19_gram1658 box27686_19_gram1659
theorem box27686_19_gram1657_checked : box27686_19_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1656_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1657_run box27686_19_gram1657_left_eq box27686_19_gram1657_right_eq box27686_19_gram1658_checked box27686_19_gram1659_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
