module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18908_14_start : Option (Grid 12) := box18908_14_startRows.map Grid.ofRows
private theorem box18908_14_start_eq : (some (angleStart row18908Pattern row18908Cuts (208959985835573, 209329421742506))) = box18908_14_start := by decide +kernel

private def box18908_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_14_start.bind (run row18908Orientation.signs 32 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a471547121303210b1a775a471a4a174215374a1a47154712130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a154a1a471547121303210))).map Grid.toRows)
private def box18908_14_gram0_run0 : Option (Grid 12) := box18908_14_gram0_run0Rows.map Grid.ofRows
private theorem box18908_14_gram0_run0_eq : (box18908_14_start.bind (run row18908Orientation.signs 32 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a471547121303210b1a775a471a4a174215374a1a47154712130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a154a1a471547121303210)) = box18908_14_gram0_run0 := by decide +kernel

private def box18908_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_14_gram0_run0.bind (run row18908Orientation.signs 27 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a4715471))).map Grid.toRows)
private def box18908_14_gram0_run32 : Option (Grid 12) := box18908_14_gram0_run32Rows.map Grid.ofRows
private theorem box18908_14_gram0_run32_eq : (box18908_14_gram0_run0.bind (run row18908Orientation.signs 27 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a4715471)) = box18908_14_gram0_run32 := by decide +kernel

private theorem box18908_14_gram0_run : box18908_14_start.bind (run row18908Orientation.signs 59 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a471547121303210b1a775a471a4a174215374a1a47154712130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a154a1a471547121303210) = box18908_14_gram0_run32 :=
  run_from_eq row18908Orientation.signs 32 27 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a471547121303210b1a775a471a4a174215374a1a47154712130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a154a1a471547121303210 box18908_14_gram0_run0_eq (box18908_14_gram0_run32_eq)

private def box18908_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_14_gram0_run32 0 0 2 8 (-25894622247796) false).map Grid.toRows)
private def box18908_14_gram0_left : Option (Grid 12) := box18908_14_gram0_leftRows.map Grid.ofRows
private theorem box18908_14_gram0_left_eq : splitChild? row18908Orientation.signs box18908_14_gram0_run32 0 0 2 8 (-25894622247796) false = box18908_14_gram0_left := by decide +kernel

private def box18908_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_14_gram0_run32 0 0 2 8 (-25894622247796) true).map Grid.toRows)
private def box18908_14_gram0_right : Option (Grid 12) := box18908_14_gram0_rightRows.map Grid.ofRows
private theorem box18908_14_gram0_right_eq : splitChild? row18908Orientation.signs box18908_14_gram0_run32 0 0 2 8 (-25894622247796) true = box18908_14_gram0_right := by decide +kernel

private def box18908_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_14_gram0_left.bind (run row18908Orientation.signs 23 0x213032102153321072a5213032102153a25121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18908_14_gram1_run0 : Option (Grid 12) := box18908_14_gram1_run0Rows.map Grid.ofRows
private theorem box18908_14_gram1_run0_eq : (box18908_14_gram0_left.bind (run row18908Orientation.signs 23 0x213032102153321072a5213032102153a25121303210215321303210215321303210215321303210215321303210)) = box18908_14_gram1_run0 := by decide +kernel

private theorem box18908_14_gram1_run : box18908_14_gram0_left.bind (run row18908Orientation.signs 23 0x213032102153321072a5213032102153a25121303210215321303210215321303210215321303210215321303210) = box18908_14_gram1_run0 :=
  box18908_14_gram1_run0_eq

private def box18908_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_14_gram1_run0 0 0 2 7 (29434489260625) false).map Grid.toRows)
private def box18908_14_gram1_left : Option (Grid 12) := box18908_14_gram1_leftRows.map Grid.ofRows
private theorem box18908_14_gram1_left_eq : splitChild? row18908Orientation.signs box18908_14_gram1_run0 0 0 2 7 (29434489260625) false = box18908_14_gram1_left := by decide +kernel

private def box18908_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_14_gram1_run0 0 0 2 7 (29434489260625) true).map Grid.toRows)
private def box18908_14_gram1_right : Option (Grid 12) := box18908_14_gram1_rightRows.map Grid.ofRows
private theorem box18908_14_gram1_right_eq : splitChild? row18908Orientation.signs box18908_14_gram1_run0 0 0 2 7 (29434489260625) true = box18908_14_gram1_right := by decide +kernel

private def box18908_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_14_gram1_left.bind (run row18908Orientation.signs 30 0xa741a42121303210a2b842b721b74275b18472b38253b172b7a172a1b471b271a27142712130321082ba81ba21b7b17272a1b271a27172a572b3a271))).map Grid.toRows)
private def box18908_14_gram2_run0 : Option (Grid 12) := box18908_14_gram2_run0Rows.map Grid.ofRows
private theorem box18908_14_gram2_run0_eq : (box18908_14_gram1_left.bind (run row18908Orientation.signs 30 0xa741a42121303210a2b842b721b74275b18472b38253b172b7a172a1b471b271a27142712130321082ba81ba21b7b17272a1b271a27172a572b3a271)) = box18908_14_gram2_run0 := by decide +kernel

private theorem box18908_14_gram2_run : box18908_14_gram1_left.bind (run row18908Orientation.signs 30 0xa741a42121303210a2b842b721b74275b18472b38253b172b7a172a1b471b271a27142712130321082ba81ba21b7b17272a1b271a27172a572b3a271) = box18908_14_gram2_run0 :=
  box18908_14_gram2_run0_eq

def box18908_14_gram2 : Tree 12 := .close 30 0xa741a42121303210a2b842b721b74275b18472b38253b172b7a172a1b471b271a27142712130321082ba81ba21b7b17272a1b271a27172a572b3a271
private theorem box18908_14_gram2_checked : box18908_14_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box18908_14_gram2_run (by decide +kernel)

private def box18908_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_14_gram1_right.bind (run row18908Orientation.signs 16 0x83528532321082ba217572b3b273a27382537532a251725121303210217572b3))).map Grid.toRows)
private def box18908_14_gram3_run0 : Option (Grid 12) := box18908_14_gram3_run0Rows.map Grid.ofRows
private theorem box18908_14_gram3_run0_eq : (box18908_14_gram1_right.bind (run row18908Orientation.signs 16 0x83528532321082ba217572b3b273a27382537532a251725121303210217572b3)) = box18908_14_gram3_run0 := by decide +kernel

private theorem box18908_14_gram3_run : box18908_14_gram1_right.bind (run row18908Orientation.signs 16 0x83528532321082ba217572b3b273a27382537532a251725121303210217572b3) = box18908_14_gram3_run0 :=
  box18908_14_gram3_run0_eq

def box18908_14_gram3 : Tree 12 := .close 16 0x83528532321082ba217572b3b273a27382537532a251725121303210217572b3
private theorem box18908_14_gram3_checked : box18908_14_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_14_gram3_run (by decide +kernel)

def box18908_14_gram1 : Tree 12 := .split 23 0x213032102153321072a5213032102153a25121303210215321303210215321303210215321303210215321303210 2 7 (29434489260625) box18908_14_gram2 box18908_14_gram3
private theorem box18908_14_gram1_checked : box18908_14_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_14_gram1_run box18908_14_gram1_left_eq box18908_14_gram1_right_eq box18908_14_gram2_checked box18908_14_gram3_checked

private def box18908_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_14_gram0_right.bind (run row18908Orientation.signs 3 0x813282318120))).map Grid.toRows)
private def box18908_14_gram4_run0 : Option (Grid 12) := box18908_14_gram4_run0Rows.map Grid.ofRows
private theorem box18908_14_gram4_run0_eq : (box18908_14_gram0_right.bind (run row18908Orientation.signs 3 0x813282318120)) = box18908_14_gram4_run0 := by decide +kernel

private theorem box18908_14_gram4_run : box18908_14_gram0_right.bind (run row18908Orientation.signs 3 0x813282318120) = box18908_14_gram4_run0 :=
  box18908_14_gram4_run0_eq

def box18908_14_gram4 : Tree 12 := .close 3 0x813282318120
private theorem box18908_14_gram4_checked : box18908_14_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_14_gram4_run (by decide +kernel)

def box18908_14_gram0 : Tree 12 := .split 59 0x2130321075a48174215354712130321075a4a174215375a174a154a15471823021303210b4a8b1a575a481a4a174215374a1a471547121303210b1a775a471a4a174215374a1a47154712130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a154a1a471547121303210 2 8 (-25894622247796) box18908_14_gram1 box18908_14_gram4
private theorem box18908_14_gram0_checked : box18908_14_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_14_start = true :=
  Tree.checkToFrom_split_eq box18908_14_gram0_run box18908_14_gram0_left_eq box18908_14_gram0_right_eq box18908_14_gram1_checked box18908_14_gram4_checked

def box18908_14 : CoherenceTree 12 := .box box18908_14_gram0

theorem box18908_14_checked : box18908_14.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18908_14_gram0)
    box18908_14_start_eq box18908_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
