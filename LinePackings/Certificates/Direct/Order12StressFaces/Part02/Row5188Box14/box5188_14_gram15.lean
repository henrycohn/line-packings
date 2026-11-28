module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds

/-! # Gram checks for row 5188 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_14_gram15_run : box5188_14_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram1_right

private def box5188_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram1_right 0 0 2 9 (72029283308753) false).map Grid.toRows)
private def box5188_14_gram15_left : Option (Grid 12) := box5188_14_gram15_leftRows.map Grid.ofRows
private theorem box5188_14_gram15_left_eq : splitChild? row5188Orientation.signs box5188_14_gram1_right 0 0 2 9 (72029283308753) false = box5188_14_gram15_left := by decide +kernel

private def box5188_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram1_right 0 0 2 9 (72029283308753) true).map Grid.toRows)
private def box5188_14_gram15_right : Option (Grid 12) := box5188_14_gram15_rightRows.map Grid.ofRows
private theorem box5188_14_gram15_right_eq : splitChild? row5188Orientation.signs box5188_14_gram1_right 0 0 2 9 (72029283308753) true = box5188_14_gram15_right := by decide +kernel

private theorem box5188_14_gram16_run : box5188_14_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram15_left

private def box5188_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram15_left 0 0 3 9 (-69545953183994) false).map Grid.toRows)
private def box5188_14_gram16_left : Option (Grid 12) := box5188_14_gram16_leftRows.map Grid.ofRows
private theorem box5188_14_gram16_left_eq : splitChild? row5188Orientation.signs box5188_14_gram15_left 0 0 3 9 (-69545953183994) false = box5188_14_gram16_left := by decide +kernel

private def box5188_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram15_left 0 0 3 9 (-69545953183994) true).map Grid.toRows)
private def box5188_14_gram16_right : Option (Grid 12) := box5188_14_gram16_rightRows.map Grid.ofRows
private theorem box5188_14_gram16_right_eq : splitChild? row5188Orientation.signs box5188_14_gram15_left 0 0 3 9 (-69545953183994) true = box5188_14_gram16_right := by decide +kernel

private def box5188_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_14_gram17_run0 : Option (Grid 12) := box5188_14_gram17_run0Rows.map Grid.ofRows
private theorem box5188_14_gram17_run0_eq : (box5188_14_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_14_gram17_run0 := by decide +kernel

private theorem box5188_14_gram17_run : box5188_14_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_14_gram17_run0 :=
  box5188_14_gram17_run0_eq

private def box5188_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram17_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram17_left : Option (Grid 12) := box5188_14_gram17_leftRows.map Grid.ofRows
private theorem box5188_14_gram17_left_eq : splitChild? row5188Orientation.signs box5188_14_gram17_run0 0 0 2 3 (87413832829098) false = box5188_14_gram17_left := by decide +kernel

private def box5188_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram17_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram17_right : Option (Grid 12) := box5188_14_gram17_rightRows.map Grid.ofRows
private theorem box5188_14_gram17_right_eq : splitChild? row5188Orientation.signs box5188_14_gram17_run0 0 0 2 3 (87413832829098) true = box5188_14_gram17_right := by decide +kernel

private def box5188_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram17_left.bind (run row5188Orientation.signs 8 0x2130512032616130213060323261613021639063506296326032326172302130))).map Grid.toRows)
private def box5188_14_gram18_run0 : Option (Grid 12) := box5188_14_gram18_run0Rows.map Grid.ofRows
private theorem box5188_14_gram18_run0_eq : (box5188_14_gram17_left.bind (run row5188Orientation.signs 8 0x2130512032616130213060323261613021639063506296326032326172302130)) = box5188_14_gram18_run0 := by decide +kernel

private def box5188_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram18_run0.bind (run row5188Orientation.signs 8 0x21305120326161302130603232616130))).map Grid.toRows)
private def box5188_14_gram18_run8 : Option (Grid 12) := box5188_14_gram18_run8Rows.map Grid.ofRows
private theorem box5188_14_gram18_run8_eq : (box5188_14_gram18_run0.bind (run row5188Orientation.signs 8 0x21305120326161302130603232616130)) = box5188_14_gram18_run8 := by decide +kernel

private theorem box5188_14_gram18_run : box5188_14_gram17_left.bind (run row5188Orientation.signs 16 0x2130512032616130213060323261613021639063506296326032326172302130) = box5188_14_gram18_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x2130512032616130213060323261613021639063506296326032326172302130 box5188_14_gram18_run0_eq (box5188_14_gram18_run8_eq)

private def box5188_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram18_run8 0 0 2 9 (50403822783731) false).map Grid.toRows)
private def box5188_14_gram18_left : Option (Grid 12) := box5188_14_gram18_leftRows.map Grid.ofRows
private theorem box5188_14_gram18_left_eq : splitChild? row5188Orientation.signs box5188_14_gram18_run8 0 0 2 9 (50403822783731) false = box5188_14_gram18_left := by decide +kernel

private def box5188_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram18_run8 0 0 2 9 (50403822783731) true).map Grid.toRows)
private def box5188_14_gram18_right : Option (Grid 12) := box5188_14_gram18_rightRows.map Grid.ofRows
private theorem box5188_14_gram18_right_eq : splitChild? row5188Orientation.signs box5188_14_gram18_run8 0 0 2 9 (50403822783731) true = box5188_14_gram18_right := by decide +kernel

private def box5188_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram18_left.bind (run row5188Orientation.signs 8 0x51205062652151205062652151205062652151205062652151205062652172955192509291329032))).map Grid.toRows)
private def box5188_14_gram19_run0 : Option (Grid 12) := box5188_14_gram19_run0Rows.map Grid.ofRows
private theorem box5188_14_gram19_run0_eq : (box5188_14_gram18_left.bind (run row5188Orientation.signs 8 0x51205062652151205062652151205062652151205062652151205062652172955192509291329032)) = box5188_14_gram19_run0 := by decide +kernel

private def box5188_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram19_run0.bind (run row5188Orientation.signs 8 0x512050626521512050626521512050626521512050626521))).map Grid.toRows)
private def box5188_14_gram19_run8 : Option (Grid 12) := box5188_14_gram19_run8Rows.map Grid.ofRows
private theorem box5188_14_gram19_run8_eq : (box5188_14_gram19_run0.bind (run row5188Orientation.signs 8 0x512050626521512050626521512050626521512050626521)) = box5188_14_gram19_run8 := by decide +kernel

private def box5188_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram19_run8.bind (run row5188Orientation.signs 4 0x5120506265215120))).map Grid.toRows)
private def box5188_14_gram19_run16 : Option (Grid 12) := box5188_14_gram19_run16Rows.map Grid.ofRows
private theorem box5188_14_gram19_run16_eq : (box5188_14_gram19_run8.bind (run row5188Orientation.signs 4 0x5120506265215120)) = box5188_14_gram19_run16 := by decide +kernel

private theorem box5188_14_gram19_run : box5188_14_gram18_left.bind (run row5188Orientation.signs 20 0x51205062652151205062652151205062652151205062652151205062652172955192509291329032) = box5188_14_gram19_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x51205062652151205062652151205062652151205062652151205062652172955192509291329032 box5188_14_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x512050626521512050626521512050626521512050626521 box5188_14_gram19_run8_eq (box5188_14_gram19_run16_eq))

private def box5188_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram19_run16 0 0 3 9 (-89929748646636) false).map Grid.toRows)
private def box5188_14_gram19_left : Option (Grid 12) := box5188_14_gram19_leftRows.map Grid.ofRows
private theorem box5188_14_gram19_left_eq : splitChild? row5188Orientation.signs box5188_14_gram19_run16 0 0 3 9 (-89929748646636) false = box5188_14_gram19_left := by decide +kernel

private def box5188_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram19_run16 0 0 3 9 (-89929748646636) true).map Grid.toRows)
private def box5188_14_gram19_right : Option (Grid 12) := box5188_14_gram19_rightRows.map Grid.ofRows
private theorem box5188_14_gram19_right_eq : splitChild? row5188Orientation.signs box5188_14_gram19_run16 0 0 3 9 (-89929748646636) true = box5188_14_gram19_right := by decide +kernel

private def box5188_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram19_left.bind (run row5188Orientation.signs 7 0x6152513265305397536275217293))).map Grid.toRows)
private def box5188_14_gram20_run0 : Option (Grid 12) := box5188_14_gram20_run0Rows.map Grid.ofRows
private theorem box5188_14_gram20_run0_eq : (box5188_14_gram19_left.bind (run row5188Orientation.signs 7 0x6152513265305397536275217293)) = box5188_14_gram20_run0 := by decide +kernel

private theorem box5188_14_gram20_run : box5188_14_gram19_left.bind (run row5188Orientation.signs 7 0x6152513265305397536275217293) = box5188_14_gram20_run0 :=
  box5188_14_gram20_run0_eq

def box5188_14_gram20 : Tree 12 := .close 7 0x6152513265305397536275217293
private theorem box5188_14_gram20_checked : box5188_14_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram20_run (by decide +kernel)

private def box5188_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram19_right.bind (run row5188Orientation.signs 7 0x2163615251325397536275217293))).map Grid.toRows)
private def box5188_14_gram21_run0 : Option (Grid 12) := box5188_14_gram21_run0Rows.map Grid.ofRows
private theorem box5188_14_gram21_run0_eq : (box5188_14_gram19_right.bind (run row5188Orientation.signs 7 0x2163615251325397536275217293)) = box5188_14_gram21_run0 := by decide +kernel

private theorem box5188_14_gram21_run : box5188_14_gram19_right.bind (run row5188Orientation.signs 7 0x2163615251325397536275217293) = box5188_14_gram21_run0 :=
  box5188_14_gram21_run0_eq

def box5188_14_gram21 : Tree 12 := .close 7 0x2163615251325397536275217293
private theorem box5188_14_gram21_checked : box5188_14_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram21_run (by decide +kernel)

def box5188_14_gram19 : Tree 12 := .split 20 0x51205062652151205062652151205062652151205062652151205062652172955192509291329032 3 9 (-89929748646636) box5188_14_gram20 box5188_14_gram21
private theorem box5188_14_gram19_checked : box5188_14_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram19_run box5188_14_gram19_left_eq box5188_14_gram19_right_eq box5188_14_gram20_checked box5188_14_gram21_checked

private def box5188_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram18_right.bind (run row5188Orientation.signs 8 0x513251635392536271326521729551929132))).map Grid.toRows)
private def box5188_14_gram22_run0 : Option (Grid 12) := box5188_14_gram22_run0Rows.map Grid.ofRows
private theorem box5188_14_gram22_run0_eq : (box5188_14_gram18_right.bind (run row5188Orientation.signs 8 0x513251635392536271326521729551929132)) = box5188_14_gram22_run0 := by decide +kernel

private def box5188_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram22_run0.bind (run row5188Orientation.signs 1 0x5132))).map Grid.toRows)
private def box5188_14_gram22_run8 : Option (Grid 12) := box5188_14_gram22_run8Rows.map Grid.ofRows
private theorem box5188_14_gram22_run8_eq : (box5188_14_gram22_run0.bind (run row5188Orientation.signs 1 0x5132)) = box5188_14_gram22_run8 := by decide +kernel

private theorem box5188_14_gram22_run : box5188_14_gram18_right.bind (run row5188Orientation.signs 9 0x513251635392536271326521729551929132) = box5188_14_gram22_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x513251635392536271326521729551929132 box5188_14_gram22_run0_eq (box5188_14_gram22_run8_eq)

private def box5188_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram22_run8 0 0 3 9 (-89929748646636) false).map Grid.toRows)
private def box5188_14_gram22_left : Option (Grid 12) := box5188_14_gram22_leftRows.map Grid.ofRows
private theorem box5188_14_gram22_left_eq : splitChild? row5188Orientation.signs box5188_14_gram22_run8 0 0 3 9 (-89929748646636) false = box5188_14_gram22_left := by decide +kernel

private def box5188_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram22_run8 0 0 3 9 (-89929748646636) true).map Grid.toRows)
private def box5188_14_gram22_right : Option (Grid 12) := box5188_14_gram22_rightRows.map Grid.ofRows
private theorem box5188_14_gram22_right_eq : splitChild? row5188Orientation.signs box5188_14_gram22_run8 0 0 3 9 (-89929748646636) true = box5188_14_gram22_right := by decide +kernel

private def box5188_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram22_left.bind (run row5188Orientation.signs 8 0x217575937293927351929372913271327521213032977293))).map Grid.toRows)
private def box5188_14_gram23_run0 : Option (Grid 12) := box5188_14_gram23_run0Rows.map Grid.ofRows
private theorem box5188_14_gram23_run0_eq : (box5188_14_gram22_left.bind (run row5188Orientation.signs 8 0x217575937293927351929372913271327521213032977293)) = box5188_14_gram23_run0 := by decide +kernel

private def box5188_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram23_run0.bind (run row5188Orientation.signs 4 0x2175759372939273))).map Grid.toRows)
private def box5188_14_gram23_run8 : Option (Grid 12) := box5188_14_gram23_run8Rows.map Grid.ofRows
private theorem box5188_14_gram23_run8_eq : (box5188_14_gram23_run0.bind (run row5188Orientation.signs 4 0x2175759372939273)) = box5188_14_gram23_run8 := by decide +kernel

private theorem box5188_14_gram23_run : box5188_14_gram22_left.bind (run row5188Orientation.signs 12 0x217575937293927351929372913271327521213032977293) = box5188_14_gram23_run8 :=
  run_from_eq row5188Orientation.signs 8 4 0x217575937293927351929372913271327521213032977293 box5188_14_gram23_run0_eq (box5188_14_gram23_run8_eq)

def box5188_14_gram23 : Tree 12 := .close 12 0x217575937293927351929372913271327521213032977293
private theorem box5188_14_gram23_checked : box5188_14_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram23_run (by decide +kernel)

private def box5188_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram22_right.bind (run row5188Orientation.signs 8 0x106361525132603221305397329772957293756172616521769351929632))).map Grid.toRows)
private def box5188_14_gram24_run0 : Option (Grid 12) := box5188_14_gram24_run0Rows.map Grid.ofRows
private theorem box5188_14_gram24_run0_eq : (box5188_14_gram22_right.bind (run row5188Orientation.signs 8 0x106361525132603221305397329772957293756172616521769351929632)) = box5188_14_gram24_run0 := by decide +kernel

private def box5188_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram24_run0.bind (run row5188Orientation.signs 7 0x1063615251326032213053973297))).map Grid.toRows)
private def box5188_14_gram24_run8 : Option (Grid 12) := box5188_14_gram24_run8Rows.map Grid.ofRows
private theorem box5188_14_gram24_run8_eq : (box5188_14_gram24_run0.bind (run row5188Orientation.signs 7 0x1063615251326032213053973297)) = box5188_14_gram24_run8 := by decide +kernel

private theorem box5188_14_gram24_run : box5188_14_gram22_right.bind (run row5188Orientation.signs 15 0x106361525132603221305397329772957293756172616521769351929632) = box5188_14_gram24_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x106361525132603221305397329772957293756172616521769351929632 box5188_14_gram24_run0_eq (box5188_14_gram24_run8_eq)

def box5188_14_gram24 : Tree 12 := .close 15 0x106361525132603221305397329772957293756172616521769351929632
private theorem box5188_14_gram24_checked : box5188_14_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram24_run (by decide +kernel)

def box5188_14_gram22 : Tree 12 := .split 9 0x513251635392536271326521729551929132 3 9 (-89929748646636) box5188_14_gram23 box5188_14_gram24
private theorem box5188_14_gram22_checked : box5188_14_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram22_run box5188_14_gram22_left_eq box5188_14_gram22_right_eq box5188_14_gram23_checked box5188_14_gram24_checked

def box5188_14_gram18 : Tree 12 := .split 16 0x2130512032616130213060323261613021639063506296326032326172302130 2 9 (50403822783731) box5188_14_gram19 box5188_14_gram22
private theorem box5188_14_gram18_checked : box5188_14_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram18_run box5188_14_gram18_left_eq box5188_14_gram18_right_eq box5188_14_gram19_checked box5188_14_gram22_checked

private def box5188_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram17_right.bind (run row5188Orientation.signs 8 0x613260324031432142305120321040314321423040314321423021304210321050626032403143212130421032104293519290212130))).map Grid.toRows)
private def box5188_14_gram25_run0 : Option (Grid 12) := box5188_14_gram25_run0Rows.map Grid.ofRows
private theorem box5188_14_gram25_run0_eq : (box5188_14_gram17_right.bind (run row5188Orientation.signs 8 0x613260324031432142305120321040314321423040314321423021304210321050626032403143212130421032104293519290212130)) = box5188_14_gram25_run0 := by decide +kernel

private def box5188_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram25_run0.bind (run row5188Orientation.signs 8 0x6132603240314321423051203210403143214230403143214230213042103210506260324031))).map Grid.toRows)
private def box5188_14_gram25_run8 : Option (Grid 12) := box5188_14_gram25_run8Rows.map Grid.ofRows
private theorem box5188_14_gram25_run8_eq : (box5188_14_gram25_run0.bind (run row5188Orientation.signs 8 0x6132603240314321423051203210403143214230403143214230213042103210506260324031)) = box5188_14_gram25_run8 := by decide +kernel

private def box5188_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram25_run8.bind (run row5188Orientation.signs 8 0x61326032403143214230512032104031432142304031))).map Grid.toRows)
private def box5188_14_gram25_run16 : Option (Grid 12) := box5188_14_gram25_run16Rows.map Grid.ofRows
private theorem box5188_14_gram25_run16_eq : (box5188_14_gram25_run8.bind (run row5188Orientation.signs 8 0x61326032403143214230512032104031432142304031)) = box5188_14_gram25_run16 := by decide +kernel

private def box5188_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram25_run16.bind (run row5188Orientation.signs 3 0x613260324031))).map Grid.toRows)
private def box5188_14_gram25_run24 : Option (Grid 12) := box5188_14_gram25_run24Rows.map Grid.ofRows
private theorem box5188_14_gram25_run24_eq : (box5188_14_gram25_run16.bind (run row5188Orientation.signs 3 0x613260324031)) = box5188_14_gram25_run24 := by decide +kernel

private theorem box5188_14_gram25_run : box5188_14_gram17_right.bind (run row5188Orientation.signs 27 0x613260324031432142305120321040314321423040314321423021304210321050626032403143212130421032104293519290212130) = box5188_14_gram25_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x613260324031432142305120321040314321423040314321423021304210321050626032403143212130421032104293519290212130 box5188_14_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x6132603240314321423051203210403143214230403143214230213042103210506260324031 box5188_14_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x61326032403143214230512032104031432142304031 box5188_14_gram25_run16_eq (box5188_14_gram25_run24_eq)))

private def box5188_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram25_run24 0 0 2 9 (50403822783731) false).map Grid.toRows)
private def box5188_14_gram25_left : Option (Grid 12) := box5188_14_gram25_leftRows.map Grid.ofRows
private theorem box5188_14_gram25_left_eq : splitChild? row5188Orientation.signs box5188_14_gram25_run24 0 0 2 9 (50403822783731) false = box5188_14_gram25_left := by decide +kernel

private def box5188_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram25_run24 0 0 2 9 (50403822783731) true).map Grid.toRows)
private def box5188_14_gram25_right : Option (Grid 12) := box5188_14_gram25_rightRows.map Grid.ofRows
private theorem box5188_14_gram25_right_eq : splitChild? row5188Orientation.signs box5188_14_gram25_run24 0 0 2 9 (50403822783731) true = box5188_14_gram25_right := by decide +kernel

private def box5188_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram25_left.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b265506265217540532054925192509291329032))).map Grid.toRows)
private def box5188_14_gram26_run0 : Option (Grid 12) := box5188_14_gram26_run0Rows.map Grid.ofRows
private theorem box5188_14_gram26_run0_eq : (box5188_14_gram25_left.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b265506265217540532054925192509291329032)) = box5188_14_gram26_run0 := by decide +kernel

private def box5188_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram26_run0.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b2655062))).map Grid.toRows)
private def box5188_14_gram26_run8 : Option (Grid 12) := box5188_14_gram26_run8Rows.map Grid.ofRows
private theorem box5188_14_gram26_run8_eq : (box5188_14_gram26_run0.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b2655062)) = box5188_14_gram26_run8 := by decide +kernel

private def box5188_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram26_run8.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b152))).map Grid.toRows)
private def box5188_14_gram26_run16 : Option (Grid 12) := box5188_14_gram26_run16Rows.map Grid.ofRows
private theorem box5188_14_gram26_run16_eq : (box5188_14_gram26_run8.bind (run row5188Orientation.signs 8 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b152)) = box5188_14_gram26_run16 := by decide +kernel

private def box5188_14_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram26_run16.bind (run row5188Orientation.signs 6 0xb192b291b261b165b194b453))).map Grid.toRows)
private def box5188_14_gram26_run24 : Option (Grid 12) := box5188_14_gram26_run24Rows.map Grid.ofRows
private theorem box5188_14_gram26_run24_eq : (box5188_14_gram26_run16.bind (run row5188Orientation.signs 6 0xb192b291b261b165b194b453)) = box5188_14_gram26_run24 := by decide +kernel

private theorem box5188_14_gram26_run : box5188_14_gram25_left.bind (run row5188Orientation.signs 30 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b265506265217540532054925192509291329032) = box5188_14_gram26_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b265506265217540532054925192509291329032 box5188_14_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 14 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b2655062 box5188_14_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 6 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b152 box5188_14_gram26_run16_eq (box5188_14_gram26_run24_eq)))

def box5188_14_gram26 : Tree 12 := .close 30 0xb192b291b261b165b194b453b132b3215397b365b194b293b453b15265217540532051205397b365b265506265217540532054925192509291329032
private theorem box5188_14_gram26_checked : box5188_14_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram26_run (by decide +kernel)

private def box5188_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram25_right.bind (run row5188Orientation.signs 8 0x41b991b661b5b165b194b4539172b15265327132513253977295b36572937543724354929621652143214293539251925362914291326521))).map Grid.toRows)
private def box5188_14_gram27_run0 : Option (Grid 12) := box5188_14_gram27_run0Rows.map Grid.ofRows
private theorem box5188_14_gram27_run0_eq : (box5188_14_gram25_right.bind (run row5188Orientation.signs 8 0x41b991b661b5b165b194b4539172b15265327132513253977295b36572937543724354929621652143214293539251925362914291326521)) = box5188_14_gram27_run0 := by decide +kernel

private def box5188_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram27_run0.bind (run row5188Orientation.signs 8 0x41b991b661b5b165b194b4539172b15265327132513253977295b365729375437243549296216521))).map Grid.toRows)
private def box5188_14_gram27_run8 : Option (Grid 12) := box5188_14_gram27_run8Rows.map Grid.ofRows
private theorem box5188_14_gram27_run8_eq : (box5188_14_gram27_run0.bind (run row5188Orientation.signs 8 0x41b991b661b5b165b194b4539172b15265327132513253977295b365729375437243549296216521)) = box5188_14_gram27_run8 := by decide +kernel

private def box5188_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram27_run8.bind (run row5188Orientation.signs 8 0x41b991b661b5b165b194b4539172b1526532713251325397))).map Grid.toRows)
private def box5188_14_gram27_run16 : Option (Grid 12) := box5188_14_gram27_run16Rows.map Grid.ofRows
private theorem box5188_14_gram27_run16_eq : (box5188_14_gram27_run8.bind (run row5188Orientation.signs 8 0x41b991b661b5b165b194b4539172b1526532713251325397)) = box5188_14_gram27_run16 := by decide +kernel

private def box5188_14_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram27_run16.bind (run row5188Orientation.signs 4 0x41b991b661b5b165))).map Grid.toRows)
private def box5188_14_gram27_run24 : Option (Grid 12) := box5188_14_gram27_run24Rows.map Grid.ofRows
private theorem box5188_14_gram27_run24_eq : (box5188_14_gram27_run16.bind (run row5188Orientation.signs 4 0x41b991b661b5b165)) = box5188_14_gram27_run24 := by decide +kernel

private theorem box5188_14_gram27_run : box5188_14_gram25_right.bind (run row5188Orientation.signs 28 0x41b991b661b5b165b194b4539172b15265327132513253977295b36572937543724354929621652143214293539251925362914291326521) = box5188_14_gram27_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0x41b991b661b5b165b194b4539172b15265327132513253977295b36572937543724354929621652143214293539251925362914291326521 box5188_14_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 12 0x41b991b661b5b165b194b4539172b15265327132513253977295b365729375437243549296216521 box5188_14_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 4 0x41b991b661b5b165b194b4539172b1526532713251325397 box5188_14_gram27_run16_eq (box5188_14_gram27_run24_eq)))

def box5188_14_gram27 : Tree 12 := .close 28 0x41b991b661b5b165b194b4539172b15265327132513253977295b36572937543724354929621652143214293539251925362914291326521
private theorem box5188_14_gram27_checked : box5188_14_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram27_run (by decide +kernel)

def box5188_14_gram25 : Tree 12 := .split 27 0x613260324031432142305120321040314321423040314321423021304210321050626032403143212130421032104293519290212130 2 9 (50403822783731) box5188_14_gram26 box5188_14_gram27
private theorem box5188_14_gram25_checked : box5188_14_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram25_run box5188_14_gram25_left_eq box5188_14_gram25_right_eq box5188_14_gram26_checked box5188_14_gram27_checked

def box5188_14_gram17 : Tree 12 := .split 1 0x5397 2 3 (87413832829098) box5188_14_gram18 box5188_14_gram25
private theorem box5188_14_gram17_checked : box5188_14_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram17_run box5188_14_gram17_left_eq box5188_14_gram17_right_eq box5188_14_gram18_checked box5188_14_gram25_checked

private theorem box5188_14_gram28_run : box5188_14_gram16_right.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram16_right :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram16_right

private def box5188_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram16_right 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram28_left : Option (Grid 12) := box5188_14_gram28_leftRows.map Grid.ofRows
private theorem box5188_14_gram28_left_eq : splitChild? row5188Orientation.signs box5188_14_gram16_right 0 0 2 3 (87413832829098) false = box5188_14_gram28_left := by decide +kernel

private def box5188_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram16_right 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram28_right : Option (Grid 12) := box5188_14_gram28_rightRows.map Grid.ofRows
private theorem box5188_14_gram28_right_eq : splitChild? row5188Orientation.signs box5188_14_gram16_right 0 0 2 3 (87413832829098) true = box5188_14_gram28_right := by decide +kernel

private def box5188_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram28_left.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b2655362506260323261652161305120216390635192506296329132603232612130))).map Grid.toRows)
private def box5188_14_gram29_run0 : Option (Grid 12) := box5188_14_gram29_run0Rows.map Grid.ofRows
private theorem box5188_14_gram29_run0_eq : (box5188_14_gram28_left.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b2655362506260323261652161305120216390635192506296329132603232612130)) = box5188_14_gram29_run0 := by decide +kernel

private def box5188_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram29_run0.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b26553625062603232616521613051202163))).map Grid.toRows)
private def box5188_14_gram29_run8 : Option (Grid 12) := box5188_14_gram29_run8Rows.map Grid.ofRows
private theorem box5188_14_gram29_run8_eq : (box5188_14_gram29_run0.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b26553625062603232616521613051202163)) = box5188_14_gram29_run8 := by decide +kernel

private def box5188_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram29_run8.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b265))).map Grid.toRows)
private def box5188_14_gram29_run16 : Option (Grid 12) := box5188_14_gram29_run16Rows.map Grid.ofRows
private theorem box5188_14_gram29_run16_eq : (box5188_14_gram29_run8.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b265)) = box5188_14_gram29_run16 := by decide +kernel

private def box5188_14_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram29_run16.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130))).map Grid.toRows)
private def box5188_14_gram29_run24 : Option (Grid 12) := box5188_14_gram29_run24Rows.map Grid.ofRows
private theorem box5188_14_gram29_run24_eq : (box5188_14_gram29_run16.bind (run row5188Orientation.signs 8 0x506260323261652121305120b487326161302130b79350626032326165216130)) = box5188_14_gram29_run24 := by decide +kernel

private def box5188_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram29_run24.bind (run row5188Orientation.signs 8 0x506260323261652121305120b4873261))).map Grid.toRows)
private def box5188_14_gram29_run32 : Option (Grid 12) := box5188_14_gram29_run32Rows.map Grid.ofRows
private theorem box5188_14_gram29_run32_eq : (box5188_14_gram29_run24.bind (run row5188Orientation.signs 8 0x506260323261652121305120b4873261)) = box5188_14_gram29_run32 := by decide +kernel

private theorem box5188_14_gram29_run : box5188_14_gram28_left.bind (run row5188Orientation.signs 40 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b2655362506260323261652161305120216390635192506296329132603232612130) = box5188_14_gram29_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b2655362506260323261652161305120216390635192506296329132603232612130 box5188_14_gram29_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b26553625062603232616521613051202163 box5188_14_gram29_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b265 box5188_14_gram29_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x506260323261652121305120b487326161302130b79350626032326165216130 box5188_14_gram29_run24_eq (box5188_14_gram29_run32_eq))))

private def box5188_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram29_run32 0 0 2 9 (50403822783731) false).map Grid.toRows)
private def box5188_14_gram29_left : Option (Grid 12) := box5188_14_gram29_leftRows.map Grid.ofRows
private theorem box5188_14_gram29_left_eq : splitChild? row5188Orientation.signs box5188_14_gram29_run32 0 0 2 9 (50403822783731) false = box5188_14_gram29_left := by decide +kernel

private def box5188_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram29_run32 0 0 2 9 (50403822783731) true).map Grid.toRows)
private def box5188_14_gram29_right : Option (Grid 12) := box5188_14_gram29_rightRows.map Grid.ofRows
private theorem box5188_14_gram29_right_eq : splitChild? row5188Orientation.signs box5188_14_gram29_run32 0 0 2 9 (50403822783731) true = box5188_14_gram29_right := by decide +kernel

private def box5188_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram29_left.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b1524091652151609620b194539251925092905291329032))).map Grid.toRows)
private def box5188_14_gram30_run0 : Option (Grid 12) := box5188_14_gram30_run0Rows.map Grid.ofRows
private theorem box5188_14_gram30_run0_eq : (box5188_14_gram29_left.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b1524091652151609620b194539251925092905291329032)) = box5188_14_gram30_run0 := by decide +kernel

private def box5188_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run0.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b152409165215160))).map Grid.toRows)
private def box5188_14_gram30_run8 : Option (Grid 12) := box5188_14_gram30_run8Rows.map Grid.ofRows
private theorem box5188_14_gram30_run8_eq : (box5188_14_gram30_run0.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b152409165215160)) = box5188_14_gram30_run8 := by decide +kernel

private def box5188_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run8.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b065))).map Grid.toRows)
private def box5188_14_gram30_run16 : Option (Grid 12) := box5188_14_gram30_run16Rows.map Grid.ofRows
private theorem box5188_14_gram30_run16_eq : (box5188_14_gram30_run8.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b065)) = box5188_14_gram30_run16 := by decide +kernel

private def box5188_14_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run16.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b0625062))).map Grid.toRows)
private def box5188_14_gram30_run24 : Option (Grid 12) := box5188_14_gram30_run24Rows.map Grid.ofRows
private theorem box5188_14_gram30_run24_eq : (box5188_14_gram30_run16.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b0625062)) = box5188_14_gram30_run24 := by decide +kernel

private def box5188_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run24.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396))).map Grid.toRows)
private def box5188_14_gram30_run32 : Option (Grid 12) := box5188_14_gram30_run32Rows.map Grid.ofRows
private theorem box5188_14_gram30_run32_eq : (box5188_14_gram30_run24.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396)) = box5188_14_gram30_run32 := by decide +kernel

private def box5188_14_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run32.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163))).map Grid.toRows)
private def box5188_14_gram30_run40 : Option (Grid 12) := box5188_14_gram30_run40Rows.map Grid.ofRows
private theorem box5188_14_gram30_run40_eq : (box5188_14_gram30_run32.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163)) = box5188_14_gram30_run40 := by decide +kernel

private def box5188_14_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run40.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052))).map Grid.toRows)
private def box5188_14_gram30_run48 : Option (Grid 12) := box5188_14_gram30_run48Rows.map Grid.ofRows
private theorem box5188_14_gram30_run48_eq : (box5188_14_gram30_run40.bind (run row5188Orientation.signs 8 0x904140b991b661b5b165b19491b2b06296529052)) = box5188_14_gram30_run48 := by decide +kernel

private def box5188_14_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram30_run48.bind (run row5188Orientation.signs 2 0x904140b9))).map Grid.toRows)
private def box5188_14_gram30_run56 : Option (Grid 12) := box5188_14_gram30_run56Rows.map Grid.ofRows
private theorem box5188_14_gram30_run56_eq : (box5188_14_gram30_run48.bind (run row5188Orientation.signs 2 0x904140b9)) = box5188_14_gram30_run56 := by decide +kernel

private theorem box5188_14_gram30_run : box5188_14_gram29_left.bind (run row5188Orientation.signs 58 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b1524091652151609620b194539251925092905291329032) = box5188_14_gram30_run56 :=
  run_from_eq row5188Orientation.signs 8 50 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b1524091652151609620b194539251925092905291329032 box5188_14_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 42 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b152409165215160 box5188_14_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 34 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b065 box5188_14_gram30_run16_eq (run_from_eq row5188Orientation.signs 8 26 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b0625062 box5188_14_gram30_run24_eq (run_from_eq row5188Orientation.signs 8 18 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396 box5188_14_gram30_run32_eq (run_from_eq row5188Orientation.signs 8 10 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163 box5188_14_gram30_run40_eq (run_from_eq row5188Orientation.signs 8 2 0x904140b991b661b5b165b19491b2b06296529052 box5188_14_gram30_run48_eq (box5188_14_gram30_run56_eq)))))))

def box5188_14_gram30 : Tree 12 := .close 58 0x904140b991b661b5b165b19491b2b06296529052b261b45165215490b165b194b2935163965353625062905240916521b470b396b365b065b793516396535362b06250629052b251b0516521b396b365b165b0655163965353625062b1524091652151609620b194539251925092905291329032
private theorem box5188_14_gram30_checked : box5188_14_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram30_run (by decide +kernel)

private def box5188_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram29_right.bind (run row5188Orientation.signs 8 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b265429350626521432142904295519291329032))).map Grid.toRows)
private def box5188_14_gram31_run0 : Option (Grid 12) := box5188_14_gram31_run0Rows.map Grid.ofRows
private theorem box5188_14_gram31_run0_eq : (box5188_14_gram29_right.bind (run row5188Orientation.signs 8 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b265429350626521432142904295519291329032)) = box5188_14_gram31_run0 := by decide +kernel

private def box5188_14_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram31_run0.bind (run row5188Orientation.signs 8 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b2654293))).map Grid.toRows)
private def box5188_14_gram31_run8 : Option (Grid 12) := box5188_14_gram31_run8Rows.map Grid.ofRows
private theorem box5188_14_gram31_run8_eq : (box5188_14_gram31_run0.bind (run row5188Orientation.signs 8 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b2654293)) = box5188_14_gram31_run8 := by decide +kernel

private def box5188_14_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram31_run8.bind (run row5188Orientation.signs 8 0x754040314321429343215120429354925362506265214321512042935062965265214321))).map Grid.toRows)
private def box5188_14_gram31_run16 : Option (Grid 12) := box5188_14_gram31_run16Rows.map Grid.ofRows
private theorem box5188_14_gram31_run16_eq : (box5188_14_gram31_run8.bind (run row5188Orientation.signs 8 0x754040314321429343215120429354925362506265214321512042935062965265214321)) = box5188_14_gram31_run16 := by decide +kernel

private def box5188_14_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram31_run16.bind (run row5188Orientation.signs 8 0x7540403143214293432151204293549253625062))).map Grid.toRows)
private def box5188_14_gram31_run24 : Option (Grid 12) := box5188_14_gram31_run24Rows.map Grid.ofRows
private theorem box5188_14_gram31_run24_eq : (box5188_14_gram31_run16.bind (run row5188Orientation.signs 8 0x7540403143214293432151204293549253625062)) = box5188_14_gram31_run24 := by decide +kernel

private def box5188_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram31_run24.bind (run row5188Orientation.signs 2 0x75404031))).map Grid.toRows)
private def box5188_14_gram31_run32 : Option (Grid 12) := box5188_14_gram31_run32Rows.map Grid.ofRows
private theorem box5188_14_gram31_run32_eq : (box5188_14_gram31_run24.bind (run row5188Orientation.signs 2 0x75404031)) = box5188_14_gram31_run32 := by decide +kernel

private theorem box5188_14_gram31_run : box5188_14_gram29_right.bind (run row5188Orientation.signs 34 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b265429350626521432142904295519291329032) = box5188_14_gram31_run32 :=
  run_from_eq row5188Orientation.signs 8 26 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b265429350626521432142904295519291329032 box5188_14_gram31_run0_eq (run_from_eq row5188Orientation.signs 8 18 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b2654293 box5188_14_gram31_run8_eq (run_from_eq row5188Orientation.signs 8 10 0x754040314321429343215120429354925362506265214321512042935062965265214321 box5188_14_gram31_run16_eq (run_from_eq row5188Orientation.signs 8 2 0x7540403143214293432151204293549253625062 box5188_14_gram31_run24_eq (box5188_14_gram31_run32_eq))))

private def box5188_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram31_run32 0 0 3 9 (-49162157721352) false).map Grid.toRows)
private def box5188_14_gram31_left : Option (Grid 12) := box5188_14_gram31_leftRows.map Grid.ofRows
private theorem box5188_14_gram31_left_eq : splitChild? row5188Orientation.signs box5188_14_gram31_run32 0 0 3 9 (-49162157721352) false = box5188_14_gram31_left := by decide +kernel

private def box5188_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram31_run32 0 0 3 9 (-49162157721352) true).map Grid.toRows)
private def box5188_14_gram31_right : Option (Grid 12) := box5188_14_gram31_rightRows.map Grid.ofRows
private theorem box5188_14_gram31_right_eq : splitChild? row5188Orientation.signs box5188_14_gram31_run32 0 0 3 9 (-49162157721352) true = box5188_14_gram31_right := by decide +kernel

private def box5188_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram31_left.bind (run row5188Orientation.signs 8 0xb651652151b6b194b453b132b261b3655493b152513265215397b19451929132))).map Grid.toRows)
private def box5188_14_gram32_run0 : Option (Grid 12) := box5188_14_gram32_run0Rows.map Grid.ofRows
private theorem box5188_14_gram32_run0_eq : (box5188_14_gram31_left.bind (run row5188Orientation.signs 8 0xb651652151b6b194b453b132b261b3655493b152513265215397b19451929132)) = box5188_14_gram32_run0 := by decide +kernel

private def box5188_14_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram32_run0.bind (run row5188Orientation.signs 8 0xb651652151b6b194b453b132b261b365))).map Grid.toRows)
private def box5188_14_gram32_run8 : Option (Grid 12) := box5188_14_gram32_run8Rows.map Grid.ofRows
private theorem box5188_14_gram32_run8_eq : (box5188_14_gram32_run0.bind (run row5188Orientation.signs 8 0xb651652151b6b194b453b132b261b365)) = box5188_14_gram32_run8 := by decide +kernel

private theorem box5188_14_gram32_run : box5188_14_gram31_left.bind (run row5188Orientation.signs 16 0xb651652151b6b194b453b132b261b3655493b152513265215397b19451929132) = box5188_14_gram32_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0xb651652151b6b194b453b132b261b3655493b152513265215397b19451929132 box5188_14_gram32_run0_eq (box5188_14_gram32_run8_eq)

def box5188_14_gram32 : Tree 12 := .close 16 0xb651652151b6b194b453b132b261b3655493b152513265215397b19451929132
private theorem box5188_14_gram32_checked : box5188_14_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram32_run (by decide +kernel)

private def box5188_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram31_right.bind (run row5188Orientation.signs 8 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195b1945194549342935392509291329032))).map Grid.toRows)
private def box5188_14_gram33_run0 : Option (Grid 12) := box5188_14_gram33_run0Rows.map Grid.ofRows
private theorem box5188_14_gram33_run0_eq : (box5188_14_gram31_right.bind (run row5188Orientation.signs 8 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195b1945194549342935392509291329032)) = box5188_14_gram33_run0 := by decide +kernel

private def box5188_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram33_run0.bind (run row5188Orientation.signs 8 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195))).map Grid.toRows)
private def box5188_14_gram33_run8 : Option (Grid 12) := box5188_14_gram33_run8Rows.map Grid.ofRows
private theorem box5188_14_gram33_run8_eq : (box5188_14_gram33_run0.bind (run row5188Orientation.signs 8 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195)) = box5188_14_gram33_run8 := by decide +kernel

private def box5188_14_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram33_run8.bind (run row5188Orientation.signs 8 0x605265b1b561652151b6b165b1545493))).map Grid.toRows)
private def box5188_14_gram33_run16 : Option (Grid 12) := box5188_14_gram33_run16Rows.map Grid.ofRows
private theorem box5188_14_gram33_run16_eq : (box5188_14_gram33_run8.bind (run row5188Orientation.signs 8 0x605265b1b561652151b6b165b1545493)) = box5188_14_gram33_run16 := by decide +kernel

private theorem box5188_14_gram33_run : box5188_14_gram31_right.bind (run row5188Orientation.signs 24 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195b1945194549342935392509291329032) = box5188_14_gram33_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195b1945194549342935392509291329032 box5188_14_gram33_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195 box5188_14_gram33_run8_eq (box5188_14_gram33_run16_eq))

def box5188_14_gram33 : Tree 12 := .close 24 0x605265b1b561652151b6b165b154549351635362b13265214321b396b495b195b1945194549342935392509291329032
private theorem box5188_14_gram33_checked : box5188_14_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram33_run (by decide +kernel)

def box5188_14_gram31 : Tree 12 := .split 34 0x754040314321429343215120429354925362506265214321512042935062965265214321512042935062652143215120b265429350626521432142904295519291329032 3 9 (-49162157721352) box5188_14_gram32 box5188_14_gram33
private theorem box5188_14_gram31_checked : box5188_14_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram31_run box5188_14_gram31_left_eq box5188_14_gram31_right_eq box5188_14_gram32_checked box5188_14_gram33_checked

def box5188_14_gram29 : Tree 12 := .split 40 0x506260323261652121305120b487326161302130b79350626032326165216130213051206032326161302130b365b2655362506260323261652161305120216390635192506296329132603232612130 2 9 (50403822783731) box5188_14_gram30 box5188_14_gram31
private theorem box5188_14_gram29_checked : box5188_14_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram29_run box5188_14_gram29_left_eq box5188_14_gram29_right_eq box5188_14_gram30_checked box5188_14_gram31_checked

private def box5188_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram28_right.bind (run row5188Orientation.signs 8 0x40314321423040316521432142515320512042105192509250629132613290326032403165214321213051204210321021303210213032109063519250629132603296212130321042932130))).map Grid.toRows)
private def box5188_14_gram34_run0 : Option (Grid 12) := box5188_14_gram34_run0Rows.map Grid.ofRows
private theorem box5188_14_gram34_run0_eq : (box5188_14_gram28_right.bind (run row5188Orientation.signs 8 0x40314321423040316521432142515320512042105192509250629132613290326032403165214321213051204210321021303210213032109063519250629132603296212130321042932130)) = box5188_14_gram34_run0 := by decide +kernel

private def box5188_14_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram34_run0.bind (run row5188Orientation.signs 8 0x403143214230403165214321425153205120421051925092506291326132903260324031652143212130512042103210213032102130321090635192))).map Grid.toRows)
private def box5188_14_gram34_run8 : Option (Grid 12) := box5188_14_gram34_run8Rows.map Grid.ofRows
private theorem box5188_14_gram34_run8_eq : (box5188_14_gram34_run0.bind (run row5188Orientation.signs 8 0x403143214230403165214321425153205120421051925092506291326132903260324031652143212130512042103210213032102130321090635192)) = box5188_14_gram34_run8 := by decide +kernel

private def box5188_14_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram34_run8.bind (run row5188Orientation.signs 8 0x4031432142304031652143214251532051204210519250925062913261329032603240316521432121305120))).map Grid.toRows)
private def box5188_14_gram34_run16 : Option (Grid 12) := box5188_14_gram34_run16Rows.map Grid.ofRows
private theorem box5188_14_gram34_run16_eq : (box5188_14_gram34_run8.bind (run row5188Orientation.signs 8 0x4031432142304031652143214251532051204210519250925062913261329032603240316521432121305120)) = box5188_14_gram34_run16 := by decide +kernel

private def box5188_14_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram34_run16.bind (run row5188Orientation.signs 8 0x40314321423040316521432142515320512042105192509250629132))).map Grid.toRows)
private def box5188_14_gram34_run24 : Option (Grid 12) := box5188_14_gram34_run24Rows.map Grid.ofRows
private theorem box5188_14_gram34_run24_eq : (box5188_14_gram34_run16.bind (run row5188Orientation.signs 8 0x40314321423040316521432142515320512042105192509250629132)) = box5188_14_gram34_run24 := by decide +kernel

private def box5188_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram34_run24.bind (run row5188Orientation.signs 6 0x403143214230403165214321))).map Grid.toRows)
private def box5188_14_gram34_run32 : Option (Grid 12) := box5188_14_gram34_run32Rows.map Grid.ofRows
private theorem box5188_14_gram34_run32_eq : (box5188_14_gram34_run24.bind (run row5188Orientation.signs 6 0x403143214230403165214321)) = box5188_14_gram34_run32 := by decide +kernel

private theorem box5188_14_gram34_run : box5188_14_gram28_right.bind (run row5188Orientation.signs 38 0x40314321423040316521432142515320512042105192509250629132613290326032403165214321213051204210321021303210213032109063519250629132603296212130321042932130) = box5188_14_gram34_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0x40314321423040316521432142515320512042105192509250629132613290326032403165214321213051204210321021303210213032109063519250629132603296212130321042932130 box5188_14_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 22 0x403143214230403165214321425153205120421051925092506291326132903260324031652143212130512042103210213032102130321090635192 box5188_14_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 14 0x4031432142304031652143214251532051204210519250925062913261329032603240316521432121305120 box5188_14_gram34_run16_eq (run_from_eq row5188Orientation.signs 8 6 0x40314321423040316521432142515320512042105192509250629132 box5188_14_gram34_run24_eq (box5188_14_gram34_run32_eq))))

private def box5188_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram34_run32 0 0 2 9 (50403822783731) false).map Grid.toRows)
private def box5188_14_gram34_left : Option (Grid 12) := box5188_14_gram34_leftRows.map Grid.ofRows
private theorem box5188_14_gram34_left_eq : splitChild? row5188Orientation.signs box5188_14_gram34_run32 0 0 2 9 (50403822783731) false = box5188_14_gram34_left := by decide +kernel

private def box5188_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram34_run32 0 0 2 9 (50403822783731) true).map Grid.toRows)
private def box5188_14_gram34_right : Option (Grid 12) := box5188_14_gram34_rightRows.map Grid.ofRows
private theorem box5188_14_gram34_right_eq : splitChild? row5188Orientation.signs box5188_14_gram34_run32 0 0 2 9 (50403822783731) true = box5188_14_gram34_right := by decide +kernel

private def box5188_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram34_left.bind (run row5188Orientation.signs 8 0x51b6b165b194b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230))).map Grid.toRows)
private def box5188_14_gram35_run0 : Option (Grid 12) := box5188_14_gram35_run0Rows.map Grid.ofRows
private theorem box5188_14_gram35_run0_eq : (box5188_14_gram34_left.bind (run row5188Orientation.signs 8 0x51b6b165b194b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230)) = box5188_14_gram35_run0 := by decide +kernel

private def box5188_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram35_run0.bind (run row5188Orientation.signs 8 0x51b6b165b194b453539261529132652143215490429093205320b195b36542535392))).map Grid.toRows)
private def box5188_14_gram35_run8 : Option (Grid 12) := box5188_14_gram35_run8Rows.map Grid.ofRows
private theorem box5188_14_gram35_run8_eq : (box5188_14_gram35_run0.bind (run row5188Orientation.signs 8 0x51b6b165b194b453539261529132652143215490429093205320b195b36542535392)) = box5188_14_gram35_run8 := by decide +kernel

private def box5188_14_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram35_run8.bind (run row5188Orientation.signs 8 0x51b6b165b194b45353926152913265214321))).map Grid.toRows)
private def box5188_14_gram35_run16 : Option (Grid 12) := box5188_14_gram35_run16Rows.map Grid.ofRows
private theorem box5188_14_gram35_run16_eq : (box5188_14_gram35_run8.bind (run row5188Orientation.signs 8 0x51b6b165b194b45353926152913265214321)) = box5188_14_gram35_run16 := by decide +kernel

private def box5188_14_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram35_run16.bind (run row5188Orientation.signs 1 0x51b6))).map Grid.toRows)
private def box5188_14_gram35_run24 : Option (Grid 12) := box5188_14_gram35_run24Rows.map Grid.ofRows
private theorem box5188_14_gram35_run24_eq : (box5188_14_gram35_run16.bind (run row5188Orientation.signs 1 0x51b6)) = box5188_14_gram35_run24 := by decide +kernel

private theorem box5188_14_gram35_run : box5188_14_gram34_left.bind (run row5188Orientation.signs 25 0x51b6b165b194b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230) = box5188_14_gram35_run24 :=
  run_from_eq row5188Orientation.signs 8 17 0x51b6b165b194b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230 box5188_14_gram35_run0_eq (run_from_eq row5188Orientation.signs 8 9 0x51b6b165b194b453539261529132652143215490429093205320b195b36542535392 box5188_14_gram35_run8_eq (run_from_eq row5188Orientation.signs 8 1 0x51b6b165b194b45353926152913265214321 box5188_14_gram35_run16_eq (box5188_14_gram35_run24_eq)))

def box5188_14_gram35 : Tree 12 := .close 25 0x51b6b165b194b453539261529132652143215490429093205320b195b3654253539251925092905291329032403143214230
private theorem box5188_14_gram35_checked : box5188_14_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram35_run (by decide +kernel)

private def box5188_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram34_right.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b2655493549240319621432142304295539251925092963291329032))).map Grid.toRows)
private def box5188_14_gram36_run0 : Option (Grid 12) := box5188_14_gram36_run0Rows.map Grid.ofRows
private theorem box5188_14_gram36_run0_eq : (box5188_14_gram34_right.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b2655493549240319621432142304295539251925092963291329032)) = box5188_14_gram36_run0 := by decide +kernel

private def box5188_14_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram36_run0.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b26554935492403196214321))).map Grid.toRows)
private def box5188_14_gram36_run8 : Option (Grid 12) := box5188_14_gram36_run8Rows.map Grid.ofRows
private theorem box5188_14_gram36_run8_eq : (box5188_14_gram36_run0.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b26554935492403196214321)) = box5188_14_gram36_run8 := by decide +kernel

private def box5188_14_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram36_run8.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9))).map Grid.toRows)
private def box5188_14_gram36_run16 : Option (Grid 12) := box5188_14_gram36_run16Rows.map Grid.ofRows
private theorem box5188_14_gram36_run16_eq : (box5188_14_gram36_run8.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9)) = box5188_14_gram36_run16 := by decide +kernel

private def box5188_14_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram36_run16.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b4535062))).map Grid.toRows)
private def box5188_14_gram36_run24 : Option (Grid 12) := box5188_14_gram36_run24Rows.map Grid.ofRows
private theorem box5188_14_gram36_run24_eq : (box5188_14_gram36_run16.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b4535062)) = box5188_14_gram36_run24 := by decide +kernel

private def box5188_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram36_run24.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b261652164214321))).map Grid.toRows)
private def box5188_14_gram36_run32 : Option (Grid 12) := box5188_14_gram36_run32Rows.map Grid.ofRows
private theorem box5188_14_gram36_run32_eq : (box5188_14_gram36_run24.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b261652164214321)) = box5188_14_gram36_run32 := by decide +kernel

private def box5188_14_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram36_run32.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465))).map Grid.toRows)
private def box5188_14_gram36_run40 : Option (Grid 12) := box5188_14_gram36_run40Rows.map Grid.ofRows
private theorem box5188_14_gram36_run40_eq : (box5188_14_gram36_run32.bind (run row5188Orientation.signs 8 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465)) = box5188_14_gram36_run40 := by decide +kernel

private def box5188_14_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram36_run40.bind (run row5188Orientation.signs 7 0x6152513265b1539793b661b5b165))).map Grid.toRows)
private def box5188_14_gram36_run48 : Option (Grid 12) := box5188_14_gram36_run48Rows.map Grid.ofRows
private theorem box5188_14_gram36_run48_eq : (box5188_14_gram36_run40.bind (run row5188Orientation.signs 7 0x6152513265b1539793b661b5b165)) = box5188_14_gram36_run48 := by decide +kernel

private theorem box5188_14_gram36_run : box5188_14_gram34_right.bind (run row5188Orientation.signs 55 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b2655493549240319621432142304295539251925092963291329032) = box5188_14_gram36_run48 :=
  run_from_eq row5188Orientation.signs 8 47 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b2655493549240319621432142304295539251925092963291329032 box5188_14_gram36_run0_eq (run_from_eq row5188Orientation.signs 8 39 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b26554935492403196214321 box5188_14_gram36_run8_eq (run_from_eq row5188Orientation.signs 8 31 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9 box5188_14_gram36_run16_eq (run_from_eq row5188Orientation.signs 8 23 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b4535062 box5188_14_gram36_run24_eq (run_from_eq row5188Orientation.signs 8 15 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b261652164214321 box5188_14_gram36_run32_eq (run_from_eq row5188Orientation.signs 8 7 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465 box5188_14_gram36_run40_eq (box5188_14_gram36_run48_eq))))))

def box5188_14_gram36 : Tree 12 := .close 55 0x6152513265b1539793b661b5b165b19451647543b392b261b25164b5b465b394b1945493b152b2616521642143214230512064b9b465b1945493b45350626452b1524031652143214230532064b9b396b495b2655493549240319621432142304295539251925092963291329032
private theorem box5188_14_gram36_checked : box5188_14_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram36_run (by decide +kernel)

def box5188_14_gram34 : Tree 12 := .split 38 0x40314321423040316521432142515320512042105192509250629132613290326032403165214321213051204210321021303210213032109063519250629132603296212130321042932130 2 9 (50403822783731) box5188_14_gram35 box5188_14_gram36
private theorem box5188_14_gram34_checked : box5188_14_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram34_run box5188_14_gram34_left_eq box5188_14_gram34_right_eq box5188_14_gram35_checked box5188_14_gram36_checked

def box5188_14_gram28 : Tree 12 := .split 0 0x0 2 3 (87413832829098) box5188_14_gram29 box5188_14_gram34
private theorem box5188_14_gram28_checked : box5188_14_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram28_run box5188_14_gram28_left_eq box5188_14_gram28_right_eq box5188_14_gram29_checked box5188_14_gram34_checked

def box5188_14_gram16 : Tree 12 := .split 0 0x0 3 9 (-69545953183994) box5188_14_gram17 box5188_14_gram28
private theorem box5188_14_gram16_checked : box5188_14_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram16_run box5188_14_gram16_left_eq box5188_14_gram16_right_eq box5188_14_gram17_checked box5188_14_gram28_checked

private def box5188_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram15_right.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_14_gram37_run0 : Option (Grid 12) := box5188_14_gram37_run0Rows.map Grid.ofRows
private theorem box5188_14_gram37_run0_eq : (box5188_14_gram15_right.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_14_gram37_run0 := by decide +kernel

private theorem box5188_14_gram37_run : box5188_14_gram15_right.bind (run row5188Orientation.signs 2 0x72954295) = box5188_14_gram37_run0 :=
  box5188_14_gram37_run0_eq

private def box5188_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram37_run0 0 0 3 9 (-69545953183994) false).map Grid.toRows)
private def box5188_14_gram37_left : Option (Grid 12) := box5188_14_gram37_leftRows.map Grid.ofRows
private theorem box5188_14_gram37_left_eq : splitChild? row5188Orientation.signs box5188_14_gram37_run0 0 0 3 9 (-69545953183994) false = box5188_14_gram37_left := by decide +kernel

private def box5188_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram37_run0 0 0 3 9 (-69545953183994) true).map Grid.toRows)
private def box5188_14_gram37_right : Option (Grid 12) := box5188_14_gram37_rightRows.map Grid.ofRows
private theorem box5188_14_gram37_right_eq : splitChild? row5188Orientation.signs box5188_14_gram37_run0 0 0 3 9 (-69545953183994) true = box5188_14_gram37_right := by decide +kernel

private def box5188_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram37_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_14_gram38_run0 : Option (Grid 12) := box5188_14_gram38_run0Rows.map Grid.ofRows
private theorem box5188_14_gram38_run0_eq : (box5188_14_gram37_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_14_gram38_run0 := by decide +kernel

private theorem box5188_14_gram38_run : box5188_14_gram37_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_14_gram38_run0 :=
  box5188_14_gram38_run0_eq

private def box5188_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram38_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram38_left : Option (Grid 12) := box5188_14_gram38_leftRows.map Grid.ofRows
private theorem box5188_14_gram38_left_eq : splitChild? row5188Orientation.signs box5188_14_gram38_run0 0 0 2 3 (87413832829098) false = box5188_14_gram38_left := by decide +kernel

private def box5188_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram38_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram38_right : Option (Grid 12) := box5188_14_gram38_rightRows.map Grid.ofRows
private theorem box5188_14_gram38_right_eq : splitChild? row5188Orientation.signs box5188_14_gram38_run0 0 0 2 3 (87413832829098) true = box5188_14_gram38_right := by decide +kernel

private def box5188_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram38_left.bind (run row5188Orientation.signs 8 0x724340314321423032614031432142706130906372436032326140319621432142102163913261324031432172302130))).map Grid.toRows)
private def box5188_14_gram39_run0 : Option (Grid 12) := box5188_14_gram39_run0Rows.map Grid.ofRows
private theorem box5188_14_gram39_run0_eq : (box5188_14_gram38_left.bind (run row5188Orientation.signs 8 0x724340314321423032614031432142706130906372436032326140319621432142102163913261324031432172302130)) = box5188_14_gram39_run0 := by decide +kernel

private def box5188_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram39_run0.bind (run row5188Orientation.signs 8 0x7243403143214230326140314321427061309063724360323261403196214321))).map Grid.toRows)
private def box5188_14_gram39_run8 : Option (Grid 12) := box5188_14_gram39_run8Rows.map Grid.ofRows
private theorem box5188_14_gram39_run8_eq : (box5188_14_gram39_run0.bind (run row5188Orientation.signs 8 0x7243403143214230326140314321427061309063724360323261403196214321)) = box5188_14_gram39_run8 := by decide +kernel

private def box5188_14_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram39_run8.bind (run row5188Orientation.signs 8 0x72434031432142303261403143214270))).map Grid.toRows)
private def box5188_14_gram39_run16 : Option (Grid 12) := box5188_14_gram39_run16Rows.map Grid.ofRows
private theorem box5188_14_gram39_run16_eq : (box5188_14_gram39_run8.bind (run row5188Orientation.signs 8 0x72434031432142303261403143214270)) = box5188_14_gram39_run16 := by decide +kernel

private theorem box5188_14_gram39_run : box5188_14_gram38_left.bind (run row5188Orientation.signs 24 0x724340314321423032614031432142706130906372436032326140319621432142102163913261324031432172302130) = box5188_14_gram39_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x724340314321423032614031432142706130906372436032326140319621432142102163913261324031432172302130 box5188_14_gram39_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x7243403143214230326140314321427061309063724360323261403196214321 box5188_14_gram39_run8_eq (box5188_14_gram39_run16_eq))

private def box5188_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram39_run16 0 0 2 9 (93654743833775) false).map Grid.toRows)
private def box5188_14_gram39_left : Option (Grid 12) := box5188_14_gram39_leftRows.map Grid.ofRows
private theorem box5188_14_gram39_left_eq : splitChild? row5188Orientation.signs box5188_14_gram39_run16 0 0 2 9 (93654743833775) false = box5188_14_gram39_left := by decide +kernel

private def box5188_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram39_run16 0 0 2 9 (93654743833775) true).map Grid.toRows)
private def box5188_14_gram39_right : Option (Grid 12) := box5188_14_gram39_rightRows.map Grid.ofRows
private theorem box5188_14_gram39_right_eq : splitChild? row5188Orientation.signs box5188_14_gram39_run16 0 0 2 9 (93654743833775) true = box5188_14_gram39_right := by decide +kernel

private def box5188_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram39_left.bind (run row5188Orientation.signs 8 0x7295729375435492539293724230532032977295729350929032))).map Grid.toRows)
private def box5188_14_gram40_run0 : Option (Grid 12) := box5188_14_gram40_run0Rows.map Grid.ofRows
private theorem box5188_14_gram40_run0_eq : (box5188_14_gram39_left.bind (run row5188Orientation.signs 8 0x7295729375435492539293724230532032977295729350929032)) = box5188_14_gram40_run0 := by decide +kernel

private def box5188_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram40_run0.bind (run row5188Orientation.signs 5 0x72957293754354925392))).map Grid.toRows)
private def box5188_14_gram40_run8 : Option (Grid 12) := box5188_14_gram40_run8Rows.map Grid.ofRows
private theorem box5188_14_gram40_run8_eq : (box5188_14_gram40_run0.bind (run row5188Orientation.signs 5 0x72957293754354925392)) = box5188_14_gram40_run8 := by decide +kernel

private theorem box5188_14_gram40_run : box5188_14_gram39_left.bind (run row5188Orientation.signs 13 0x7295729375435492539293724230532032977295729350929032) = box5188_14_gram40_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x7295729375435492539293724230532032977295729350929032 box5188_14_gram40_run0_eq (box5188_14_gram40_run8_eq)

def box5188_14_gram40 : Tree 12 := .close 13 0x7295729375435492539293724230532032977295729350929032
private theorem box5188_14_gram40_checked : box5188_14_gram40.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram40_run (by decide +kernel)

private def box5188_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram39_right.bind (run row5188Orientation.signs 8 0x72957293927375437243549243215340532072954295549250929032))).map Grid.toRows)
private def box5188_14_gram41_run0 : Option (Grid 12) := box5188_14_gram41_run0Rows.map Grid.ofRows
private theorem box5188_14_gram41_run0_eq : (box5188_14_gram39_right.bind (run row5188Orientation.signs 8 0x72957293927375437243549243215340532072954295549250929032)) = box5188_14_gram41_run0 := by decide +kernel

private def box5188_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram41_run0.bind (run row5188Orientation.signs 6 0x729572939273754372435492))).map Grid.toRows)
private def box5188_14_gram41_run8 : Option (Grid 12) := box5188_14_gram41_run8Rows.map Grid.ofRows
private theorem box5188_14_gram41_run8_eq : (box5188_14_gram41_run0.bind (run row5188Orientation.signs 6 0x729572939273754372435492)) = box5188_14_gram41_run8 := by decide +kernel

private theorem box5188_14_gram41_run : box5188_14_gram39_right.bind (run row5188Orientation.signs 14 0x72957293927375437243549243215340532072954295549250929032) = box5188_14_gram41_run8 :=
  run_from_eq row5188Orientation.signs 8 6 0x72957293927375437243549243215340532072954295549250929032 box5188_14_gram41_run0_eq (box5188_14_gram41_run8_eq)

def box5188_14_gram41 : Tree 12 := .close 14 0x72957293927375437243549243215340532072954295549250929032
private theorem box5188_14_gram41_checked : box5188_14_gram41.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram41_run (by decide +kernel)

def box5188_14_gram39 : Tree 12 := .split 24 0x724340314321423032614031432142706130906372436032326140319621432142102163913261324031432172302130 2 9 (93654743833775) box5188_14_gram40 box5188_14_gram41
private theorem box5188_14_gram39_checked : box5188_14_gram39.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram39_run box5188_14_gram39_left_eq box5188_14_gram39_right_eq box5188_14_gram40_checked box5188_14_gram41_checked

private def box5188_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram38_right.bind (run row5188Orientation.signs 8 0x9352539775435392536265215421519251429132432142305120321050626032403143212130421032102130))).map Grid.toRows)
private def box5188_14_gram42_run0 : Option (Grid 12) := box5188_14_gram42_run0Rows.map Grid.ofRows
private theorem box5188_14_gram42_run0_eq : (box5188_14_gram38_right.bind (run row5188Orientation.signs 8 0x9352539775435392536265215421519251429132432142305120321050626032403143212130421032102130)) = box5188_14_gram42_run0 := by decide +kernel

private def box5188_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram42_run0.bind (run row5188Orientation.signs 8 0x93525397754353925362652154215192514291324321423051203210))).map Grid.toRows)
private def box5188_14_gram42_run8 : Option (Grid 12) := box5188_14_gram42_run8Rows.map Grid.ofRows
private theorem box5188_14_gram42_run8_eq : (box5188_14_gram42_run0.bind (run row5188Orientation.signs 8 0x93525397754353925362652154215192514291324321423051203210)) = box5188_14_gram42_run8 := by decide +kernel

private def box5188_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram42_run8.bind (run row5188Orientation.signs 6 0x935253977543539253626521))).map Grid.toRows)
private def box5188_14_gram42_run16 : Option (Grid 12) := box5188_14_gram42_run16Rows.map Grid.ofRows
private theorem box5188_14_gram42_run16_eq : (box5188_14_gram42_run8.bind (run row5188Orientation.signs 6 0x935253977543539253626521)) = box5188_14_gram42_run16 := by decide +kernel

private theorem box5188_14_gram42_run : box5188_14_gram38_right.bind (run row5188Orientation.signs 22 0x9352539775435392536265215421519251429132432142305120321050626032403143212130421032102130) = box5188_14_gram42_run16 :=
  run_from_eq row5188Orientation.signs 8 14 0x9352539775435392536265215421519251429132432142305120321050626032403143212130421032102130 box5188_14_gram42_run0_eq (run_from_eq row5188Orientation.signs 8 6 0x93525397754353925362652154215192514291324321423051203210 box5188_14_gram42_run8_eq (box5188_14_gram42_run16_eq))

def box5188_14_gram42 : Tree 12 := .close 22 0x9352539775435392536265215421519251429132432142305120321050626032403143212130421032102130
private theorem box5188_14_gram42_checked : box5188_14_gram42.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram42_run (by decide +kernel)

def box5188_14_gram38 : Tree 12 := .split 1 0x5397 2 3 (87413832829098) box5188_14_gram39 box5188_14_gram42
private theorem box5188_14_gram38_checked : box5188_14_gram38.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram38_run box5188_14_gram38_left_eq box5188_14_gram38_right_eq box5188_14_gram39_checked box5188_14_gram42_checked

private def box5188_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram37_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_14_gram43_run0 : Option (Grid 12) := box5188_14_gram43_run0Rows.map Grid.ofRows
private theorem box5188_14_gram43_run0_eq : (box5188_14_gram37_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_14_gram43_run0 := by decide +kernel

private theorem box5188_14_gram43_run : box5188_14_gram37_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_14_gram43_run0 :=
  box5188_14_gram43_run0_eq

private def box5188_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram43_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram43_left : Option (Grid 12) := box5188_14_gram43_leftRows.map Grid.ofRows
private theorem box5188_14_gram43_left_eq : splitChild? row5188Orientation.signs box5188_14_gram43_run0 0 0 2 3 (87413832829098) false = box5188_14_gram43_left := by decide +kernel

private def box5188_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram43_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram43_right : Option (Grid 12) := box5188_14_gram43_rightRows.map Grid.ofRows
private theorem box5188_14_gram43_right_eq : splitChild? row5188Orientation.signs box5188_14_gram43_run0 0 0 2 3 (87413832829098) true = box5188_14_gram43_right := by decide +kernel

private def box5188_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram43_left.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521432161305194429340314321429351635392536291326032326165214321613051204210519421635062913260323261))).map Grid.toRows)
private def box5188_14_gram44_run0 : Option (Grid 12) := box5188_14_gram44_run0Rows.map Grid.ofRows
private theorem box5188_14_gram44_run0_eq : (box5188_14_gram43_left.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521432161305194429340314321429351635392536291326032326165214321613051204210519421635062913260323261)) = box5188_14_gram44_run0 := by decide +kernel

private def box5188_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_run0.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b495729554937132326143217540729575945493429372435492506265214321613051944293403143214293516353925362913260323261652143216130))).map Grid.toRows)
private def box5188_14_gram44_run8 : Option (Grid 12) := box5188_14_gram44_run8Rows.map Grid.ofRows
private theorem box5188_14_gram44_run8_eq : (box5188_14_gram44_run0.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b495729554937132326143217540729575945493429372435492506265214321613051944293403143214293516353925362913260323261652143216130)) = box5188_14_gram44_run8 := by decide +kernel

private def box5188_14_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_run8.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b4957295549371323261432175407295759454934293724354925062652143216130519442934031432142935163))).map Grid.toRows)
private def box5188_14_gram44_run16 : Option (Grid 12) := box5188_14_gram44_run16Rows.map Grid.ofRows
private theorem box5188_14_gram44_run16_eq : (box5188_14_gram44_run8.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b4957295549371323261432175407295759454934293724354925062652143216130519442934031432142935163)) = box5188_14_gram44_run16 := by decide +kernel

private def box5188_14_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_run16.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521))).map Grid.toRows)
private def box5188_14_gram44_run24 : Option (Grid 12) := box5188_14_gram44_run24Rows.map Grid.ofRows
private theorem box5188_14_gram44_run24_eq : (box5188_14_gram44_run16.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521)) = box5188_14_gram44_run24 := by decide +kernel

private def box5188_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_run24.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b495729554937132326143217540))).map Grid.toRows)
private def box5188_14_gram44_run32 : Option (Grid 12) := box5188_14_gram44_run32Rows.map Grid.ofRows
private theorem box5188_14_gram44_run32_eq : (box5188_14_gram44_run24.bind (run row5188Orientation.signs 8 0x53745493754342714321713242712130b495729554937132326143217540)) = box5188_14_gram44_run32 := by decide +kernel

private def box5188_14_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_run32.bind (run row5188Orientation.signs 7 0x5374549375434271432171324271))).map Grid.toRows)
private def box5188_14_gram44_run40 : Option (Grid 12) := box5188_14_gram44_run40Rows.map Grid.ofRows
private theorem box5188_14_gram44_run40_eq : (box5188_14_gram44_run32.bind (run row5188Orientation.signs 7 0x5374549375434271432171324271)) = box5188_14_gram44_run40 := by decide +kernel

private theorem box5188_14_gram44_run : box5188_14_gram43_left.bind (run row5188Orientation.signs 47 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521432161305194429340314321429351635392536291326032326165214321613051204210519421635062913260323261) = box5188_14_gram44_run40 :=
  run_from_eq row5188Orientation.signs 8 39 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521432161305194429340314321429351635392536291326032326165214321613051204210519421635062913260323261 box5188_14_gram44_run0_eq (run_from_eq row5188Orientation.signs 8 31 0x53745493754342714321713242712130b495729554937132326143217540729575945493429372435492506265214321613051944293403143214293516353925362913260323261652143216130 box5188_14_gram44_run8_eq (run_from_eq row5188Orientation.signs 8 23 0x53745493754342714321713242712130b4957295549371323261432175407295759454934293724354925062652143216130519442934031432142935163 box5188_14_gram44_run16_eq (run_from_eq row5188Orientation.signs 8 15 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521 box5188_14_gram44_run24_eq (run_from_eq row5188Orientation.signs 8 7 0x53745493754342714321713242712130b495729554937132326143217540 box5188_14_gram44_run32_eq (box5188_14_gram44_run40_eq)))))

private def box5188_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram44_run40 0 0 2 9 (93654743833775) false).map Grid.toRows)
private def box5188_14_gram44_left : Option (Grid 12) := box5188_14_gram44_leftRows.map Grid.ofRows
private theorem box5188_14_gram44_left_eq : splitChild? row5188Orientation.signs box5188_14_gram44_run40 0 0 2 9 (93654743833775) false = box5188_14_gram44_left := by decide +kernel

private def box5188_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram44_run40 0 0 2 9 (93654743833775) true).map Grid.toRows)
private def box5188_14_gram44_right : Option (Grid 12) := box5188_14_gram44_rightRows.map Grid.ofRows
private theorem box5188_14_gram44_right_eq : splitChild? row5188Orientation.signs box5188_14_gram44_run40 0 0 2 9 (93654743833775) true = box5188_14_gram44_right := by decide +kernel

private def box5188_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_left.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b194519454937243539251929142963291324321))).map Grid.toRows)
private def box5188_14_gram45_run0 : Option (Grid 12) := box5188_14_gram45_run0Rows.map Grid.ofRows
private theorem box5188_14_gram45_run0_eq : (box5188_14_gram44_left.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b194519454937243539251929142963291324321)) = box5188_14_gram45_run0 := by decide +kernel

private def box5188_14_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram45_run0.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b1945194))).map Grid.toRows)
private def box5188_14_gram45_run8 : Option (Grid 12) := box5188_14_gram45_run8Rows.map Grid.ofRows
private theorem box5188_14_gram45_run8_eq : (box5188_14_gram45_run0.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b1945194)) = box5188_14_gram45_run8 := by decide +kernel

private def box5188_14_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram45_run8.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521))).map Grid.toRows)
private def box5188_14_gram45_run16 : Option (Grid 12) := box5188_14_gram45_run16Rows.map Grid.ofRows
private theorem box5188_14_gram45_run16_eq : (box5188_14_gram45_run8.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521)) = box5188_14_gram45_run16 := by decide +kernel

private def box5188_14_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram45_run16.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b19453749172))).map Grid.toRows)
private def box5188_14_gram45_run24 : Option (Grid 12) := box5188_14_gram45_run24Rows.map Grid.ofRows
private theorem box5188_14_gram45_run24_eq : (box5188_14_gram45_run16.bind (run row5188Orientation.signs 8 0x321021b5b1945174915451b275925132b261b4217421b165b19453749172)) = box5188_14_gram45_run24 := by decide +kernel

private def box5188_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram45_run24.bind (run row5188Orientation.signs 7 0x321021b5b1945174915451b27592))).map Grid.toRows)
private def box5188_14_gram45_run32 : Option (Grid 12) := box5188_14_gram45_run32Rows.map Grid.ofRows
private theorem box5188_14_gram45_run32_eq : (box5188_14_gram45_run24.bind (run row5188Orientation.signs 7 0x321021b5b1945174915451b27592)) = box5188_14_gram45_run32 := by decide +kernel

private theorem box5188_14_gram45_run : box5188_14_gram44_left.bind (run row5188Orientation.signs 39 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b194519454937243539251929142963291324321) = box5188_14_gram45_run32 :=
  run_from_eq row5188Orientation.signs 8 31 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b194519454937243539251929142963291324321 box5188_14_gram45_run0_eq (run_from_eq row5188Orientation.signs 8 23 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b1945194 box5188_14_gram45_run8_eq (run_from_eq row5188Orientation.signs 8 15 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521 box5188_14_gram45_run16_eq (run_from_eq row5188Orientation.signs 8 7 0x321021b5b1945174915451b275925132b261b4217421b165b19453749172 box5188_14_gram45_run24_eq (box5188_14_gram45_run32_eq))))

def box5188_14_gram45 : Tree 12 := .close 39 0x321021b5b1945174915451b275925132b261b4217421b165b1945374917271427432b132713251324271b2616521b396b4957295b195b265b394b194519454937243539251929142963291324321
private theorem box5188_14_gram45_checked : box5188_14_gram45.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram45_run (by decide +kernel)

private def box5188_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram44_right.bind (run row5188Orientation.signs 8 0x74324321729542953295537454935392))).map Grid.toRows)
private def box5188_14_gram46_run0 : Option (Grid 12) := box5188_14_gram46_run0Rows.map Grid.ofRows
private theorem box5188_14_gram46_run0_eq : (box5188_14_gram44_right.bind (run row5188Orientation.signs 8 0x74324321729542953295537454935392)) = box5188_14_gram46_run0 := by decide +kernel

private theorem box5188_14_gram46_run : box5188_14_gram44_right.bind (run row5188Orientation.signs 8 0x74324321729542953295537454935392) = box5188_14_gram46_run0 :=
  box5188_14_gram46_run0_eq

def box5188_14_gram46 : Tree 12 := .close 8 0x74324321729542953295537454935392
private theorem box5188_14_gram46_checked : box5188_14_gram46.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram46_run (by decide +kernel)

def box5188_14_gram44 : Tree 12 := .split 47 0x53745493754342714321713242712130b49572955493713232614321754072957594549342937243549250626521432161305194429340314321429351635392536291326032326165214321613051204210519421635062913260323261 2 9 (93654743833775) box5188_14_gram45 box5188_14_gram46
private theorem box5188_14_gram44_checked : box5188_14_gram44.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram44_run box5188_14_gram44_left_eq box5188_14_gram44_right_eq box5188_14_gram45_checked box5188_14_gram46_checked

private def box5188_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram43_right.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495549353925192536240316521542143214230213051203210519250629132603264314031432140212130421032102130))).map Grid.toRows)
private def box5188_14_gram47_run0 : Option (Grid 12) := box5188_14_gram47_run0Rows.map Grid.ofRows
private theorem box5188_14_gram47_run0_eq : (box5188_14_gram43_right.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495549353925192536240316521542143214230213051203210519250629132603264314031432140212130421032102130)) = box5188_14_gram47_run0 := by decide +kernel

private def box5188_14_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run0.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b4955493539251925362403165215421432142302130512032105192506291326032))).map Grid.toRows)
private def box5188_14_gram47_run8 : Option (Grid 12) := box5188_14_gram47_run8Rows.map Grid.ofRows
private theorem box5188_14_gram47_run8_eq : (box5188_14_gram47_run0.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b4955493539251925362403165215421432142302130512032105192506291326032)) = box5188_14_gram47_run8 := by decide +kernel

private def box5188_14_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run8.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b49554935392519253624031652154214321))).map Grid.toRows)
private def box5188_14_gram47_run16 : Option (Grid 12) := box5188_14_gram47_run16Rows.map Grid.ofRows
private theorem box5188_14_gram47_run16_eq : (box5188_14_gram47_run8.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b49554935392519253624031652154214321)) = box5188_14_gram47_run16 := by decide +kernel

private def box5188_14_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run16.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495))).map Grid.toRows)
private def box5188_14_gram47_run24 : Option (Grid 12) := box5188_14_gram47_run24Rows.map Grid.ofRows
private theorem box5188_14_gram47_run24_eq : (box5188_14_gram47_run16.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495)) = box5188_14_gram47_run24 := by decide +kernel

private def box5188_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run24.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b1945374549375437243))).map Grid.toRows)
private def box5188_14_gram47_run32 : Option (Grid 12) := box5188_14_gram47_run32Rows.map Grid.ofRows
private theorem box5188_14_gram47_run32_eq : (box5188_14_gram47_run24.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b1945374549375437243)) = box5188_14_gram47_run32 := by decide +kernel

private def box5188_14_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run32.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210))).map Grid.toRows)
private def box5188_14_gram47_run40 : Option (Grid 12) := box5188_14_gram47_run40Rows.map Grid.ofRows
private theorem box5188_14_gram47_run40_eq : (box5188_14_gram47_run32.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210)) = box5188_14_gram47_run40 := by decide +kernel

private def box5188_14_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run40.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b45371425142))).map Grid.toRows)
private def box5188_14_gram47_run48 : Option (Grid 12) := box5188_14_gram47_run48Rows.map Grid.ofRows
private theorem box5188_14_gram47_run48_eq : (box5188_14_gram47_run40.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b45371425142)) = box5188_14_gram47_run48 := by decide +kernel

private def box5188_14_gram47_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run48.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394))).map Grid.toRows)
private def box5188_14_gram47_run56 : Option (Grid 12) := box5188_14_gram47_run56Rows.map Grid.ofRows
private theorem box5188_14_gram47_run56_eq : (box5188_14_gram47_run48.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394)) = box5188_14_gram47_run56 := by decide +kernel

private def box5188_14_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run56.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b132))).map Grid.toRows)
private def box5188_14_gram47_run64 : Option (Grid 12) := box5188_14_gram47_run64Rows.map Grid.ofRows
private theorem box5188_14_gram47_run64_eq : (box5188_14_gram47_run56.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b132)) = box5188_14_gram47_run64 := by decide +kernel

private def box5188_14_gram47_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run64.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b421))).map Grid.toRows)
private def box5188_14_gram47_run72 : Option (Grid 12) := box5188_14_gram47_run72Rows.map Grid.ofRows
private theorem box5188_14_gram47_run72_eq : (box5188_14_gram47_run64.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b421)) = box5188_14_gram47_run72 := by decide +kernel

private def box5188_14_gram47_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run72.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261))).map Grid.toRows)
private def box5188_14_gram47_run80 : Option (Grid 12) := box5188_14_gram47_run80Rows.map Grid.ofRows
private theorem box5188_14_gram47_run80_eq : (box5188_14_gram47_run72.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261)) = box5188_14_gram47_run80 := by decide +kernel

private def box5188_14_gram47_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run80.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365))).map Grid.toRows)
private def box5188_14_gram47_run88 : Option (Grid 12) := box5188_14_gram47_run88Rows.map Grid.ofRows
private theorem box5188_14_gram47_run88_eq : (box5188_14_gram47_run80.bind (run row5188Orientation.signs 8 0x4261642164b5b49354936453652153b6b365)) = box5188_14_gram47_run88 := by decide +kernel

private def box5188_14_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram47_run88.bind (run row5188Orientation.signs 1 0x4261))).map Grid.toRows)
private def box5188_14_gram47_run96 : Option (Grid 12) := box5188_14_gram47_run96Rows.map Grid.ofRows
private theorem box5188_14_gram47_run96_eq : (box5188_14_gram47_run88.bind (run row5188Orientation.signs 1 0x4261)) = box5188_14_gram47_run96 := by decide +kernel

private theorem box5188_14_gram47_run : box5188_14_gram43_right.bind (run row5188Orientation.signs 97 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495549353925192536240316521542143214230213051203210519250629132603264314031432140212130421032102130) = box5188_14_gram47_run96 :=
  run_from_eq row5188Orientation.signs 8 89 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495549353925192536240316521542143214230213051203210519250629132603264314031432140212130421032102130 box5188_14_gram47_run0_eq (run_from_eq row5188Orientation.signs 8 81 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b4955493539251925362403165215421432142302130512032105192506291326032 box5188_14_gram47_run8_eq (run_from_eq row5188Orientation.signs 8 73 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b49554935392519253624031652154214321 box5188_14_gram47_run16_eq (run_from_eq row5188Orientation.signs 8 65 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495 box5188_14_gram47_run24_eq (run_from_eq row5188Orientation.signs 8 57 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b1945374549375437243 box5188_14_gram47_run32_eq (run_from_eq row5188Orientation.signs 8 49 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210 box5188_14_gram47_run40_eq (run_from_eq row5188Orientation.signs 8 41 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b45371425142 box5188_14_gram47_run48_eq (run_from_eq row5188Orientation.signs 8 33 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394 box5188_14_gram47_run56_eq (run_from_eq row5188Orientation.signs 8 25 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b132 box5188_14_gram47_run64_eq (run_from_eq row5188Orientation.signs 8 17 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b421 box5188_14_gram47_run72_eq (run_from_eq row5188Orientation.signs 8 9 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261 box5188_14_gram47_run80_eq (run_from_eq row5188Orientation.signs 8 1 0x4261642164b5b49354936453652153b6b365 box5188_14_gram47_run88_eq (box5188_14_gram47_run96_eq))))))))))))

def box5188_14_gram47 : Tree 12 := .close 97 0x4261642164b5b49354936453652153b6b365b39453745493754351b25362b142b261b2516521b42151b2b142b261b251b4214321b165b1945374b26391425142b1329132b2616521423021303210b495b394b1545493b173b763b263b4537142514276326132403176214321423021303210b3967295b394b19453745493754372437143403196214321423021303210b495549353925192536240316521542143214230213051203210519250629132603264314031432140212130421032102130
private theorem box5188_14_gram47_checked : box5188_14_gram47.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram47_run (by decide +kernel)

def box5188_14_gram43 : Tree 12 := .split 1 0x5397 2 3 (87413832829098) box5188_14_gram44 box5188_14_gram47
private theorem box5188_14_gram43_checked : box5188_14_gram43.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram43_run box5188_14_gram43_left_eq box5188_14_gram43_right_eq box5188_14_gram44_checked box5188_14_gram47_checked

def box5188_14_gram37 : Tree 12 := .split 2 0x72954295 3 9 (-69545953183994) box5188_14_gram38 box5188_14_gram43
private theorem box5188_14_gram37_checked : box5188_14_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram37_run box5188_14_gram37_left_eq box5188_14_gram37_right_eq box5188_14_gram38_checked box5188_14_gram43_checked

def box5188_14_gram15 : Tree 12 := .split 0 0x0 2 9 (72029283308753) box5188_14_gram16 box5188_14_gram37
theorem box5188_14_gram15_checked : box5188_14_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram15_run box5188_14_gram15_left_eq box5188_14_gram15_right_eq box5188_14_gram16_checked box5188_14_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
