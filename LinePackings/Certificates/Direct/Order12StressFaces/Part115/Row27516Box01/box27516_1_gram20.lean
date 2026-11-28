module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.Bounds

/-! # Gram checks for row 27516 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_1_gram20_run : box27516_1_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_1_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_1_gram0_right

private def box27516_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram0_right 0 0 1 9 (124929373640300) false).map Grid.toRows)
private def box27516_1_gram20_left : Option (Grid 12) := box27516_1_gram20_leftRows.map Grid.ofRows
private theorem box27516_1_gram20_left_eq : splitChild? row27516Orientation.signs box27516_1_gram0_right 0 0 1 9 (124929373640300) false = box27516_1_gram20_left := by decide +kernel

private def box27516_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram0_right 0 0 1 9 (124929373640300) true).map Grid.toRows)
private def box27516_1_gram20_right : Option (Grid 12) := box27516_1_gram20_rightRows.map Grid.ofRows
private theorem box27516_1_gram20_right_eq : splitChild? row27516Orientation.signs box27516_1_gram0_right 0 0 1 9 (124929373640300) true = box27516_1_gram20_right := by decide +kernel

private def box27516_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_1_gram21_run0 : Option (Grid 12) := box27516_1_gram21_run0Rows.map Grid.ofRows
private theorem box27516_1_gram21_run0_eq : (box27516_1_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_1_gram21_run0 := by decide +kernel

private theorem box27516_1_gram21_run : box27516_1_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_1_gram21_run0 :=
  box27516_1_gram21_run0_eq

private def box27516_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram21_run0 0 0 5 9 (-58871386234200) false).map Grid.toRows)
private def box27516_1_gram21_left : Option (Grid 12) := box27516_1_gram21_leftRows.map Grid.ofRows
private theorem box27516_1_gram21_left_eq : splitChild? row27516Orientation.signs box27516_1_gram21_run0 0 0 5 9 (-58871386234200) false = box27516_1_gram21_left := by decide +kernel

private def box27516_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram21_run0 0 0 5 9 (-58871386234200) true).map Grid.toRows)
private def box27516_1_gram21_right : Option (Grid 12) := box27516_1_gram21_rightRows.map Grid.ofRows
private theorem box27516_1_gram21_right_eq : splitChild? row27516Orientation.signs box27516_1_gram21_run0 0 0 5 9 (-58871386234200) true = box27516_1_gram21_right := by decide +kernel

private def box27516_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram21_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_1_gram22_run0 : Option (Grid 12) := box27516_1_gram22_run0Rows.map Grid.ofRows
private theorem box27516_1_gram22_run0_eq : (box27516_1_gram21_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_1_gram22_run0 := by decide +kernel

private theorem box27516_1_gram22_run : box27516_1_gram21_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_1_gram22_run0 :=
  box27516_1_gram22_run0_eq

private def box27516_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram22_run0 0 0 1 9 (85130682984261) false).map Grid.toRows)
private def box27516_1_gram22_left : Option (Grid 12) := box27516_1_gram22_leftRows.map Grid.ofRows
private theorem box27516_1_gram22_left_eq : splitChild? row27516Orientation.signs box27516_1_gram22_run0 0 0 1 9 (85130682984261) false = box27516_1_gram22_left := by decide +kernel

private def box27516_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram22_run0 0 0 1 9 (85130682984261) true).map Grid.toRows)
private def box27516_1_gram22_right : Option (Grid 12) := box27516_1_gram22_rightRows.map Grid.ofRows
private theorem box27516_1_gram22_right_eq : splitChild? row27516Orientation.signs box27516_1_gram22_run0 0 0 1 9 (85130682984261) true = box27516_1_gram22_right := by decide +kernel

private def box27516_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram22_left.bind (run row27516Orientation.signs 32 0x75a8974081937062769187417341903171909740609491848193706276918491439190317190609491848193706276918491964190314031609491848193849143919641))).map Grid.toRows)
private def box27516_1_gram23_run0 : Option (Grid 12) := box27516_1_gram23_run0Rows.map Grid.ofRows
private theorem box27516_1_gram23_run0_eq : (box27516_1_gram22_left.bind (run row27516Orientation.signs 32 0x75a8974081937062769187417341903171909740609491848193706276918491439190317190609491848193706276918491964190314031609491848193849143919641)) = box27516_1_gram23_run0 := by decide +kernel

private def box27516_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram23_run0.bind (run row27516Orientation.signs 2 0x75a89740))).map Grid.toRows)
private def box27516_1_gram23_run32 : Option (Grid 12) := box27516_1_gram23_run32Rows.map Grid.ofRows
private theorem box27516_1_gram23_run32_eq : (box27516_1_gram23_run0.bind (run row27516Orientation.signs 2 0x75a89740)) = box27516_1_gram23_run32 := by decide +kernel

private theorem box27516_1_gram23_run : box27516_1_gram22_left.bind (run row27516Orientation.signs 34 0x75a8974081937062769187417341903171909740609491848193706276918491439190317190609491848193706276918491964190314031609491848193849143919641) = box27516_1_gram23_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x75a8974081937062769187417341903171909740609491848193706276918491439190317190609491848193706276918491964190314031609491848193849143919641 box27516_1_gram23_run0_eq (box27516_1_gram23_run32_eq)

private def box27516_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram23_run32 0 0 5 9 (-80966712236480) false).map Grid.toRows)
private def box27516_1_gram23_left : Option (Grid 12) := box27516_1_gram23_leftRows.map Grid.ofRows
private theorem box27516_1_gram23_left_eq : splitChild? row27516Orientation.signs box27516_1_gram23_run32 0 0 5 9 (-80966712236480) false = box27516_1_gram23_left := by decide +kernel

private def box27516_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram23_run32 0 0 5 9 (-80966712236480) true).map Grid.toRows)
private def box27516_1_gram23_right : Option (Grid 12) := box27516_1_gram23_rightRows.map Grid.ofRows
private theorem box27516_1_gram23_right_eq : splitChild? row27516Orientation.signs box27516_1_gram23_run32 0 0 5 9 (-80966712236480) true = box27516_1_gram23_right := by decide +kernel

private def box27516_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram23_left.bind (run row27516Orientation.signs 2 0x75a88591))).map Grid.toRows)
private def box27516_1_gram24_run0 : Option (Grid 12) := box27516_1_gram24_run0Rows.map Grid.ofRows
private theorem box27516_1_gram24_run0_eq : (box27516_1_gram23_left.bind (run row27516Orientation.signs 2 0x75a88591)) = box27516_1_gram24_run0 := by decide +kernel

private theorem box27516_1_gram24_run : box27516_1_gram23_left.bind (run row27516Orientation.signs 2 0x75a88591) = box27516_1_gram24_run0 :=
  box27516_1_gram24_run0_eq

private def box27516_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram24_run0 0 0 1 9 (65679057093575) false).map Grid.toRows)
private def box27516_1_gram24_left : Option (Grid 12) := box27516_1_gram24_leftRows.map Grid.ofRows
private theorem box27516_1_gram24_left_eq : splitChild? row27516Orientation.signs box27516_1_gram24_run0 0 0 1 9 (65679057093575) false = box27516_1_gram24_left := by decide +kernel

private def box27516_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram24_run0 0 0 1 9 (65679057093575) true).map Grid.toRows)
private def box27516_1_gram24_right : Option (Grid 12) := box27516_1_gram24_rightRows.map Grid.ofRows
private theorem box27516_1_gram24_right_eq : splitChild? row27516Orientation.signs box27516_1_gram24_run0 0 0 1 9 (65679057093575) true = box27516_1_gram24_right := by decide +kernel

private def box27516_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram24_left.bind (run row27516Orientation.signs 5 0x70957062769150919041))).map Grid.toRows)
private def box27516_1_gram25_run0 : Option (Grid 12) := box27516_1_gram25_run0Rows.map Grid.ofRows
private theorem box27516_1_gram25_run0_eq : (box27516_1_gram24_left.bind (run row27516Orientation.signs 5 0x70957062769150919041)) = box27516_1_gram25_run0 := by decide +kernel

private theorem box27516_1_gram25_run : box27516_1_gram24_left.bind (run row27516Orientation.signs 5 0x70957062769150919041) = box27516_1_gram25_run0 :=
  box27516_1_gram25_run0_eq

def box27516_1_gram25 : Tree 12 := .close 5 0x70957062769150919041
private theorem box27516_1_gram25_checked : box27516_1_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram25_run (by decide +kernel)

private def box27516_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram24_right.bind (run row27516Orientation.signs 17 0x9750974075a885a7509787a570958593759370627691539150918741734190317190))).map Grid.toRows)
private def box27516_1_gram26_run0 : Option (Grid 12) := box27516_1_gram26_run0Rows.map Grid.ofRows
private theorem box27516_1_gram26_run0_eq : (box27516_1_gram24_right.bind (run row27516Orientation.signs 17 0x9750974075a885a7509787a570958593759370627691539150918741734190317190)) = box27516_1_gram26_run0 := by decide +kernel

private theorem box27516_1_gram26_run : box27516_1_gram24_right.bind (run row27516Orientation.signs 17 0x9750974075a885a7509787a570958593759370627691539150918741734190317190) = box27516_1_gram26_run0 :=
  box27516_1_gram26_run0_eq

def box27516_1_gram26 : Tree 12 := .close 17 0x9750974075a885a7509787a570958593759370627691539150918741734190317190
private theorem box27516_1_gram26_checked : box27516_1_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram26_run (by decide +kernel)

def box27516_1_gram24 : Tree 12 := .split 2 0x75a88591 1 9 (65679057093575) box27516_1_gram25 box27516_1_gram26
private theorem box27516_1_gram24_checked : box27516_1_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram24_run box27516_1_gram24_left_eq box27516_1_gram24_right_eq box27516_1_gram25_checked box27516_1_gram26_checked

private def box27516_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram23_right.bind (run row27516Orientation.signs 8 0x753075a885a787a57395859375935091))).map Grid.toRows)
private def box27516_1_gram27_run0 : Option (Grid 12) := box27516_1_gram27_run0Rows.map Grid.ofRows
private theorem box27516_1_gram27_run0_eq : (box27516_1_gram23_right.bind (run row27516Orientation.signs 8 0x753075a885a787a57395859375935091)) = box27516_1_gram27_run0 := by decide +kernel

private theorem box27516_1_gram27_run : box27516_1_gram23_right.bind (run row27516Orientation.signs 8 0x753075a885a787a57395859375935091) = box27516_1_gram27_run0 :=
  box27516_1_gram27_run0_eq

def box27516_1_gram27 : Tree 12 := .close 8 0x753075a885a787a57395859375935091
private theorem box27516_1_gram27_checked : box27516_1_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram27_run (by decide +kernel)

def box27516_1_gram23 : Tree 12 := .split 34 0x75a8974081937062769187417341903171909740609491848193706276918491439190317190609491848193706276918491964190314031609491848193849143919641 5 9 (-80966712236480) box27516_1_gram24 box27516_1_gram27
private theorem box27516_1_gram23_checked : box27516_1_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram23_run box27516_1_gram23_left_eq box27516_1_gram23_right_eq box27516_1_gram24_checked box27516_1_gram27_checked

private def box27516_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram22_right.bind (run row27516Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box27516_1_gram28_run0 : Option (Grid 12) := box27516_1_gram28_run0Rows.map Grid.ofRows
private theorem box27516_1_gram28_run0_eq : (box27516_1_gram22_right.bind (run row27516Orientation.signs 2 0x40314391)) = box27516_1_gram28_run0 := by decide +kernel

private theorem box27516_1_gram28_run : box27516_1_gram22_right.bind (run row27516Orientation.signs 2 0x40314391) = box27516_1_gram28_run0 :=
  box27516_1_gram28_run0_eq

private def box27516_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram28_run0 0 0 5 9 (-80966712236480) false).map Grid.toRows)
private def box27516_1_gram28_left : Option (Grid 12) := box27516_1_gram28_leftRows.map Grid.ofRows
private theorem box27516_1_gram28_left_eq : splitChild? row27516Orientation.signs box27516_1_gram28_run0 0 0 5 9 (-80966712236480) false = box27516_1_gram28_left := by decide +kernel

private def box27516_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram28_run0 0 0 5 9 (-80966712236480) true).map Grid.toRows)
private def box27516_1_gram28_right : Option (Grid 12) := box27516_1_gram28_rightRows.map Grid.ofRows
private theorem box27516_1_gram28_right_eq : splitChild? row27516Orientation.signs box27516_1_gram28_run0 0 0 5 9 (-80966712236480) true = box27516_1_gram28_right := by decide +kernel

private def box27516_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram28_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_1_gram29_run0 : Option (Grid 12) := box27516_1_gram29_run0Rows.map Grid.ofRows
private theorem box27516_1_gram29_run0_eq : (box27516_1_gram28_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_1_gram29_run0 := by decide +kernel

private theorem box27516_1_gram29_run : box27516_1_gram28_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_1_gram29_run0 :=
  box27516_1_gram29_run0_eq

private def box27516_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram29_run0 0 0 1 9 (105030028312280) false).map Grid.toRows)
private def box27516_1_gram29_left : Option (Grid 12) := box27516_1_gram29_leftRows.map Grid.ofRows
private theorem box27516_1_gram29_left_eq : splitChild? row27516Orientation.signs box27516_1_gram29_run0 0 0 1 9 (105030028312280) false = box27516_1_gram29_left := by decide +kernel

private def box27516_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram29_run0 0 0 1 9 (105030028312280) true).map Grid.toRows)
private def box27516_1_gram29_right : Option (Grid 12) := box27516_1_gram29_rightRows.map Grid.ofRows
private theorem box27516_1_gram29_right_eq : splitChild? row27516Orientation.signs box27516_1_gram29_run0 0 0 1 9 (105030028312280) true = box27516_1_gram29_right := by decide +kernel

private def box27516_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram29_left.bind (run row27516Orientation.signs 32 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a770627691874175907190974075a8706276918741719097403210706276917190216060947062769184914031719065b96394719460948193a0837062769143918091609196419031))).map Grid.toRows)
private def box27516_1_gram30_run0 : Option (Grid 12) := box27516_1_gram30_run0Rows.map Grid.ofRows
private theorem box27516_1_gram30_run0_eq : (box27516_1_gram29_left.bind (run row27516Orientation.signs 32 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a770627691874175907190974075a8706276918741719097403210706276917190216060947062769184914031719065b96394719460948193a0837062769143918091609196419031)) = box27516_1_gram30_run0 := by decide +kernel

private def box27516_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram30_run0.bind (run row27516Orientation.signs 32 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a77062769187417590))).map Grid.toRows)
private def box27516_1_gram30_run32 : Option (Grid 12) := box27516_1_gram30_run32Rows.map Grid.ofRows
private theorem box27516_1_gram30_run32_eq : (box27516_1_gram30_run0.bind (run row27516Orientation.signs 32 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a77062769187417590)) = box27516_1_gram30_run32 := by decide +kernel

private def box27516_1_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram30_run32.bind (run row27516Orientation.signs 32 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a9857062769187417341))).map Grid.toRows)
private def box27516_1_gram30_run64 : Option (Grid 12) := box27516_1_gram30_run64Rows.map Grid.ofRows
private theorem box27516_1_gram30_run64_eq : (box27516_1_gram30_run32.bind (run row27516Orientation.signs 32 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a9857062769187417341)) = box27516_1_gram30_run64 := by decide +kernel

private def box27516_1_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram30_run64.bind (run row27516Orientation.signs 6 0x763276916391713076206097))).map Grid.toRows)
private def box27516_1_gram30_run96 : Option (Grid 12) := box27516_1_gram30_run96Rows.map Grid.ofRows
private theorem box27516_1_gram30_run96_eq : (box27516_1_gram30_run64.bind (run row27516Orientation.signs 6 0x763276916391713076206097)) = box27516_1_gram30_run96 := by decide +kernel

private theorem box27516_1_gram30_run : box27516_1_gram29_left.bind (run row27516Orientation.signs 102 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a770627691874175907190974075a8706276918741719097403210706276917190216060947062769184914031719065b96394719460948193a0837062769143918091609196419031) = box27516_1_gram30_run96 :=
  run_from_eq row27516Orientation.signs 32 70 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a770627691874175907190974075a8706276918741719097403210706276917190216060947062769184914031719065b96394719460948193a0837062769143918091609196419031 box27516_1_gram30_run0_eq (run_from_eq row27516Orientation.signs 32 38 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a77062769187417590 box27516_1_gram30_run32_eq (run_from_eq row27516Orientation.signs 32 6 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a9857062769187417341 box27516_1_gram30_run64_eq (box27516_1_gram30_run96_eq)))

def box27516_1_gram30 : Tree 12 := .close 102 0x76327691639171307620609796b573a5739570956574617476b365b3b7a375a363725481a39885a787a5ba95b7957395a98575905490a970974075a885a787a5a095a985706276918741734175907190a970974075a885a7b7a587a5ba95a095a98570627691874175907190974075a885a7509770627691874175907190974075a885a770627691874175907190974075a8706276918741719097403210706276917190216060947062769184914031719065b96394719460948193a0837062769143918091609196419031
private theorem box27516_1_gram30_checked : box27516_1_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram30_run (by decide +kernel)

private def box27516_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram29_right.bind (run row27516Orientation.signs 30 0x70627691602187907190216082a7706276916021879071907062769171902160609470627691809140317190709460948193b09396b1439140919031))).map Grid.toRows)
private def box27516_1_gram31_run0 : Option (Grid 12) := box27516_1_gram31_run0Rows.map Grid.ofRows
private theorem box27516_1_gram31_run0_eq : (box27516_1_gram29_right.bind (run row27516Orientation.signs 30 0x70627691602187907190216082a7706276916021879071907062769171902160609470627691809140317190709460948193b09396b1439140919031)) = box27516_1_gram31_run0 := by decide +kernel

private theorem box27516_1_gram31_run : box27516_1_gram29_right.bind (run row27516Orientation.signs 30 0x70627691602187907190216082a7706276916021879071907062769171902160609470627691809140317190709460948193b09396b1439140919031) = box27516_1_gram31_run0 :=
  box27516_1_gram31_run0_eq

private def box27516_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram31_run0 0 0 5 9 (-92014375237620) false).map Grid.toRows)
private def box27516_1_gram31_left : Option (Grid 12) := box27516_1_gram31_leftRows.map Grid.ofRows
private theorem box27516_1_gram31_left_eq : splitChild? row27516Orientation.signs box27516_1_gram31_run0 0 0 5 9 (-92014375237620) false = box27516_1_gram31_left := by decide +kernel

private def box27516_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram31_run0 0 0 5 9 (-92014375237620) true).map Grid.toRows)
private def box27516_1_gram31_right : Option (Grid 12) := box27516_1_gram31_rightRows.map Grid.ofRows
private theorem box27516_1_gram31_right_eq : splitChild? row27516Orientation.signs box27516_1_gram31_run0 0 0 5 9 (-92014375237620) true = box27516_1_gram31_right := by decide +kernel

private def box27516_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram31_left.bind (run row27516Orientation.signs 13 0x92b682b1b210b095b094b481b261b895b1955091216092303210))).map Grid.toRows)
private def box27516_1_gram32_run0 : Option (Grid 12) := box27516_1_gram32_run0Rows.map Grid.ofRows
private theorem box27516_1_gram32_run0_eq : (box27516_1_gram31_left.bind (run row27516Orientation.signs 13 0x92b682b1b210b095b094b481b261b895b1955091216092303210)) = box27516_1_gram32_run0 := by decide +kernel

private theorem box27516_1_gram32_run : box27516_1_gram31_left.bind (run row27516Orientation.signs 13 0x92b682b1b210b095b094b481b261b895b1955091216092303210) = box27516_1_gram32_run0 :=
  box27516_1_gram32_run0_eq

private def box27516_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram32_run0 0 0 1 9 (114979700976290) false).map Grid.toRows)
private def box27516_1_gram32_left : Option (Grid 12) := box27516_1_gram32_leftRows.map Grid.ofRows
private theorem box27516_1_gram32_left_eq : splitChild? row27516Orientation.signs box27516_1_gram32_run0 0 0 1 9 (114979700976290) false = box27516_1_gram32_left := by decide +kernel

private def box27516_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram32_run0 0 0 1 9 (114979700976290) true).map Grid.toRows)
private def box27516_1_gram32_right : Option (Grid 12) := box27516_1_gram32_rightRows.map Grid.ofRows
private theorem box27516_1_gram32_right_eq : splitChild? row27516Orientation.signs box27516_1_gram32_run0 0 0 1 9 (114979700976290) true = box27516_1_gram32_right := by decide +kernel

private def box27516_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram32_left.bind (run row27516Orientation.signs 32 0x32404230321042b632b6b3956394965463727691b481b26173415341543140317190219097409230b210321092b6b895b09584938193706276918591549143915091b261903171902190))).map Grid.toRows)
private def box27516_1_gram33_run0 : Option (Grid 12) := box27516_1_gram33_run0Rows.map Grid.ofRows
private theorem box27516_1_gram33_run0_eq : (box27516_1_gram32_left.bind (run row27516Orientation.signs 32 0x32404230321042b632b6b3956394965463727691b481b26173415341543140317190219097409230b210321092b6b895b09584938193706276918591549143915091b261903171902190)) = box27516_1_gram33_run0 := by decide +kernel

private def box27516_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram33_run0.bind (run row27516Orientation.signs 5 0x32404230321042b632b6))).map Grid.toRows)
private def box27516_1_gram33_run32 : Option (Grid 12) := box27516_1_gram33_run32Rows.map Grid.ofRows
private theorem box27516_1_gram33_run32_eq : (box27516_1_gram33_run0.bind (run row27516Orientation.signs 5 0x32404230321042b632b6)) = box27516_1_gram33_run32 := by decide +kernel

private theorem box27516_1_gram33_run : box27516_1_gram32_left.bind (run row27516Orientation.signs 37 0x32404230321042b632b6b3956394965463727691b481b26173415341543140317190219097409230b210321092b6b895b09584938193706276918591549143915091b261903171902190) = box27516_1_gram33_run32 :=
  run_from_eq row27516Orientation.signs 32 5 0x32404230321042b632b6b3956394965463727691b481b26173415341543140317190219097409230b210321092b6b895b09584938193706276918591549143915091b261903171902190 box27516_1_gram33_run0_eq (box27516_1_gram33_run32_eq)

def box27516_1_gram33 : Tree 12 := .close 37 0x32404230321042b632b6b3956394965463727691b481b26173415341543140317190219097409230b210321092b6b895b09584938193706276918591549143915091b261903171902190
private theorem box27516_1_gram33_checked : box27516_1_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram33_run (by decide +kernel)

private def box27516_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram32_right.bind (run row27516Orientation.signs 9 0x32808240324042b6b495b453849154918091))).map Grid.toRows)
private def box27516_1_gram34_run0 : Option (Grid 12) := box27516_1_gram34_run0Rows.map Grid.ofRows
private theorem box27516_1_gram34_run0_eq : (box27516_1_gram32_right.bind (run row27516Orientation.signs 9 0x32808240324042b6b495b453849154918091)) = box27516_1_gram34_run0 := by decide +kernel

private theorem box27516_1_gram34_run : box27516_1_gram32_right.bind (run row27516Orientation.signs 9 0x32808240324042b6b495b453849154918091) = box27516_1_gram34_run0 :=
  box27516_1_gram34_run0_eq

def box27516_1_gram34 : Tree 12 := .close 9 0x32808240324042b6b495b453849154918091
private theorem box27516_1_gram34_checked : box27516_1_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram34_run (by decide +kernel)

def box27516_1_gram32 : Tree 12 := .split 13 0x92b682b1b210b095b094b481b261b895b1955091216092303210 1 9 (114979700976290) box27516_1_gram33 box27516_1_gram34
private theorem box27516_1_gram32_checked : box27516_1_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram32_run box27516_1_gram32_left_eq box27516_1_gram32_right_eq box27516_1_gram33_checked box27516_1_gram34_checked

private def box27516_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram31_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_1_gram35_run0 : Option (Grid 12) := box27516_1_gram35_run0Rows.map Grid.ofRows
private theorem box27516_1_gram35_run0_eq : (box27516_1_gram31_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_1_gram35_run0 := by decide +kernel

private theorem box27516_1_gram35_run : box27516_1_gram31_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_1_gram35_run0 :=
  box27516_1_gram35_run0_eq

private def box27516_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram35_run0 0 0 1 9 (114979700976290) false).map Grid.toRows)
private def box27516_1_gram35_left : Option (Grid 12) := box27516_1_gram35_leftRows.map Grid.ofRows
private theorem box27516_1_gram35_left_eq : splitChild? row27516Orientation.signs box27516_1_gram35_run0 0 0 1 9 (114979700976290) false = box27516_1_gram35_left := by decide +kernel

private def box27516_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram35_run0 0 0 1 9 (114979700976290) true).map Grid.toRows)
private def box27516_1_gram35_right : Option (Grid 12) := box27516_1_gram35_rightRows.map Grid.ofRows
private theorem box27516_1_gram35_right_eq : splitChild? row27516Orientation.signs box27516_1_gram35_run0 0 0 1 9 (114979700976290) true = box27516_1_gram35_right := by decide +kernel

private def box27516_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram35_left.bind (run row27516Orientation.signs 24 0x9570974075a885a787a57062769185918741403175907190974075a86094849381937062769185914391874190317190))).map Grid.toRows)
private def box27516_1_gram36_run0 : Option (Grid 12) := box27516_1_gram36_run0Rows.map Grid.ofRows
private theorem box27516_1_gram36_run0_eq : (box27516_1_gram35_left.bind (run row27516Orientation.signs 24 0x9570974075a885a787a57062769185918741403175907190974075a86094849381937062769185914391874190317190)) = box27516_1_gram36_run0 := by decide +kernel

private theorem box27516_1_gram36_run : box27516_1_gram35_left.bind (run row27516Orientation.signs 24 0x9570974075a885a787a57062769185918741403175907190974075a86094849381937062769185914391874190317190) = box27516_1_gram36_run0 :=
  box27516_1_gram36_run0_eq

def box27516_1_gram36 : Tree 12 := .close 24 0x9570974075a885a787a57062769185918741403175907190974075a86094849381937062769185914391874190317190
private theorem box27516_1_gram36_checked : box27516_1_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram36_run (by decide +kernel)

private def box27516_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram35_right.bind (run row27516Orientation.signs 14 0x612021b6609440316120b210b195b0956094b09396b1439150919031))).map Grid.toRows)
private def box27516_1_gram37_run0 : Option (Grid 12) := box27516_1_gram37_run0Rows.map Grid.ofRows
private theorem box27516_1_gram37_run0_eq : (box27516_1_gram35_right.bind (run row27516Orientation.signs 14 0x612021b6609440316120b210b195b0956094b09396b1439150919031)) = box27516_1_gram37_run0 := by decide +kernel

private theorem box27516_1_gram37_run : box27516_1_gram35_right.bind (run row27516Orientation.signs 14 0x612021b6609440316120b210b195b0956094b09396b1439150919031) = box27516_1_gram37_run0 :=
  box27516_1_gram37_run0_eq

def box27516_1_gram37 : Tree 12 := .close 14 0x612021b6609440316120b210b195b0956094b09396b1439150919031
private theorem box27516_1_gram37_checked : box27516_1_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram37_run (by decide +kernel)

def box27516_1_gram35 : Tree 12 := .split 1 0x8593 1 9 (114979700976290) box27516_1_gram36 box27516_1_gram37
private theorem box27516_1_gram35_checked : box27516_1_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram35_run box27516_1_gram35_left_eq box27516_1_gram35_right_eq box27516_1_gram36_checked box27516_1_gram37_checked

def box27516_1_gram31 : Tree 12 := .split 30 0x70627691602187907190216082a7706276916021879071907062769171902160609470627691809140317190709460948193b09396b1439140919031 5 9 (-92014375237620) box27516_1_gram32 box27516_1_gram35
private theorem box27516_1_gram31_checked : box27516_1_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram31_run box27516_1_gram31_left_eq box27516_1_gram31_right_eq box27516_1_gram32_checked box27516_1_gram35_checked

def box27516_1_gram29 : Tree 12 := .split 1 0x8593 1 9 (105030028312280) box27516_1_gram30 box27516_1_gram31
private theorem box27516_1_gram29_checked : box27516_1_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram29_run box27516_1_gram29_left_eq box27516_1_gram29_right_eq box27516_1_gram30_checked box27516_1_gram31_checked

private theorem box27516_1_gram38_run : box27516_1_gram28_right.bind (run row27516Orientation.signs 0 0x0) = box27516_1_gram28_right :=
  run_from_zero row27516Orientation.signs 0 box27516_1_gram28_right

private def box27516_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram28_right 0 0 1 9 (105030028312280) false).map Grid.toRows)
private def box27516_1_gram38_left : Option (Grid 12) := box27516_1_gram38_leftRows.map Grid.ofRows
private theorem box27516_1_gram38_left_eq : splitChild? row27516Orientation.signs box27516_1_gram28_right 0 0 1 9 (105030028312280) false = box27516_1_gram38_left := by decide +kernel

private def box27516_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram28_right 0 0 1 9 (105030028312280) true).map Grid.toRows)
private def box27516_1_gram38_right : Option (Grid 12) := box27516_1_gram38_rightRows.map Grid.ofRows
private theorem box27516_1_gram38_right_eq : splitChild? row27516Orientation.signs box27516_1_gram28_right 0 0 1 9 (105030028312280) true = box27516_1_gram38_right := by decide +kernel

private def box27516_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram38_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054907194819370627691609150919031))).map Grid.toRows)
private def box27516_1_gram39_run0 : Option (Grid 12) := box27516_1_gram39_run0Rows.map Grid.ofRows
private theorem box27516_1_gram39_run0_eq : (box27516_1_gram38_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054907194819370627691609150919031)) = box27516_1_gram39_run0 := by decide +kernel

private theorem box27516_1_gram39_run : box27516_1_gram38_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054907194819370627691609150919031) = box27516_1_gram39_run0 :=
  box27516_1_gram39_run0_eq

def box27516_1_gram39 : Tree 12 := .close 13 0x85a787a587418541759054907194819370627691609150919031
private theorem box27516_1_gram39_checked : box27516_1_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram39_run (by decide +kernel)

private def box27516_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram38_right.bind (run row27516Orientation.signs 12 0x8790706276916094809140318193a08396b1439180919031))).map Grid.toRows)
private def box27516_1_gram40_run0 : Option (Grid 12) := box27516_1_gram40_run0Rows.map Grid.ofRows
private theorem box27516_1_gram40_run0_eq : (box27516_1_gram38_right.bind (run row27516Orientation.signs 12 0x8790706276916094809140318193a08396b1439180919031)) = box27516_1_gram40_run0 := by decide +kernel

private theorem box27516_1_gram40_run : box27516_1_gram38_right.bind (run row27516Orientation.signs 12 0x8790706276916094809140318193a08396b1439180919031) = box27516_1_gram40_run0 :=
  box27516_1_gram40_run0_eq

private def box27516_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram40_run0 0 0 5 9 (-69919049235340) false).map Grid.toRows)
private def box27516_1_gram40_left : Option (Grid 12) := box27516_1_gram40_leftRows.map Grid.ofRows
private theorem box27516_1_gram40_left_eq : splitChild? row27516Orientation.signs box27516_1_gram40_run0 0 0 5 9 (-69919049235340) false = box27516_1_gram40_left := by decide +kernel

private def box27516_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram40_run0 0 0 5 9 (-69919049235340) true).map Grid.toRows)
private def box27516_1_gram40_right : Option (Grid 12) := box27516_1_gram40_rightRows.map Grid.ofRows
private theorem box27516_1_gram40_right_eq : splitChild? row27516Orientation.signs box27516_1_gram40_run0 0 0 5 9 (-69919049235340) true = box27516_1_gram40_right := by decide +kernel

private def box27516_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram40_left.bind (run row27516Orientation.signs 2 0x75a88593))).map Grid.toRows)
private def box27516_1_gram41_run0 : Option (Grid 12) := box27516_1_gram41_run0Rows.map Grid.ofRows
private theorem box27516_1_gram41_run0_eq : (box27516_1_gram40_left.bind (run row27516Orientation.signs 2 0x75a88593)) = box27516_1_gram41_run0 := by decide +kernel

private theorem box27516_1_gram41_run : box27516_1_gram40_left.bind (run row27516Orientation.signs 2 0x75a88593) = box27516_1_gram41_run0 :=
  box27516_1_gram41_run0_eq

private def box27516_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram41_run0 0 0 1 9 (114979700976290) false).map Grid.toRows)
private def box27516_1_gram41_left : Option (Grid 12) := box27516_1_gram41_leftRows.map Grid.ofRows
private theorem box27516_1_gram41_left_eq : splitChild? row27516Orientation.signs box27516_1_gram41_run0 0 0 1 9 (114979700976290) false = box27516_1_gram41_left := by decide +kernel

private def box27516_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram41_run0 0 0 1 9 (114979700976290) true).map Grid.toRows)
private def box27516_1_gram41_right : Option (Grid 12) := box27516_1_gram41_rightRows.map Grid.ofRows
private theorem box27516_1_gram41_right_eq : splitChild? row27516Orientation.signs box27516_1_gram41_run0 0 0 1 9 (114979700976290) true = box27516_1_gram41_right := by decide +kernel

private def box27516_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram41_left.bind (run row27516Orientation.signs 11 0xa097a0957095a9858593706276915391509190317190))).map Grid.toRows)
private def box27516_1_gram42_run0 : Option (Grid 12) := box27516_1_gram42_run0Rows.map Grid.ofRows
private theorem box27516_1_gram42_run0_eq : (box27516_1_gram41_left.bind (run row27516Orientation.signs 11 0xa097a0957095a9858593706276915391509190317190)) = box27516_1_gram42_run0 := by decide +kernel

private theorem box27516_1_gram42_run : box27516_1_gram41_left.bind (run row27516Orientation.signs 11 0xa097a0957095a9858593706276915391509190317190) = box27516_1_gram42_run0 :=
  box27516_1_gram42_run0_eq

def box27516_1_gram42 : Tree 12 := .close 11 0xa097a0957095a9858593706276915391509190317190
private theorem box27516_1_gram42_checked : box27516_1_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram42_run (by decide +kernel)

private def box27516_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram41_right.bind (run row27516Orientation.signs 27 0xa480a470a098a0957062769180917190a980a9709740a095a9856094859384938193a083706296b17691539143918091509190317190))).map Grid.toRows)
private def box27516_1_gram43_run0 : Option (Grid 12) := box27516_1_gram43_run0Rows.map Grid.ofRows
private theorem box27516_1_gram43_run0_eq : (box27516_1_gram41_right.bind (run row27516Orientation.signs 27 0xa480a470a098a0957062769180917190a980a9709740a095a9856094859384938193a083706296b17691539143918091509190317190)) = box27516_1_gram43_run0 := by decide +kernel

private theorem box27516_1_gram43_run : box27516_1_gram41_right.bind (run row27516Orientation.signs 27 0xa480a470a098a0957062769180917190a980a9709740a095a9856094859384938193a083706296b17691539143918091509190317190) = box27516_1_gram43_run0 :=
  box27516_1_gram43_run0_eq

def box27516_1_gram43 : Tree 12 := .close 27 0xa480a470a098a0957062769180917190a980a9709740a095a9856094859384938193a083706296b17691539143918091509190317190
private theorem box27516_1_gram43_checked : box27516_1_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram43_run (by decide +kernel)

def box27516_1_gram41 : Tree 12 := .split 2 0x75a88593 1 9 (114979700976290) box27516_1_gram42 box27516_1_gram43
private theorem box27516_1_gram41_checked : box27516_1_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram41_run box27516_1_gram41_left_eq box27516_1_gram41_right_eq box27516_1_gram42_checked box27516_1_gram43_checked

private def box27516_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram40_right.bind (run row27516Orientation.signs 15 0x90646072769196717190762070a8a095a985859385915391509160212160))).map Grid.toRows)
private def box27516_1_gram44_run0 : Option (Grid 12) := box27516_1_gram44_run0Rows.map Grid.ofRows
private theorem box27516_1_gram44_run0_eq : (box27516_1_gram40_right.bind (run row27516Orientation.signs 15 0x90646072769196717190762070a8a095a985859385915391509160212160)) = box27516_1_gram44_run0 := by decide +kernel

private theorem box27516_1_gram44_run : box27516_1_gram40_right.bind (run row27516Orientation.signs 15 0x90646072769196717190762070a8a095a985859385915391509160212160) = box27516_1_gram44_run0 :=
  box27516_1_gram44_run0_eq

def box27516_1_gram44 : Tree 12 := .close 15 0x90646072769196717190762070a8a095a985859385915391509160212160
private theorem box27516_1_gram44_checked : box27516_1_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram44_run (by decide +kernel)

def box27516_1_gram40 : Tree 12 := .split 12 0x8790706276916094809140318193a08396b1439180919031 5 9 (-69919049235340) box27516_1_gram41 box27516_1_gram44
private theorem box27516_1_gram40_checked : box27516_1_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram40_run box27516_1_gram40_left_eq box27516_1_gram40_right_eq box27516_1_gram41_checked box27516_1_gram44_checked

def box27516_1_gram38 : Tree 12 := .split 0 0x0 1 9 (105030028312280) box27516_1_gram39 box27516_1_gram40
private theorem box27516_1_gram38_checked : box27516_1_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram38_run box27516_1_gram38_left_eq box27516_1_gram38_right_eq box27516_1_gram39_checked box27516_1_gram40_checked

def box27516_1_gram28 : Tree 12 := .split 2 0x40314391 5 9 (-80966712236480) box27516_1_gram29 box27516_1_gram38
private theorem box27516_1_gram28_checked : box27516_1_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram28_run box27516_1_gram28_left_eq box27516_1_gram28_right_eq box27516_1_gram29_checked box27516_1_gram38_checked

def box27516_1_gram22 : Tree 12 := .split 1 0x8593 1 9 (85130682984261) box27516_1_gram23 box27516_1_gram28
private theorem box27516_1_gram22_checked : box27516_1_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram22_run box27516_1_gram22_left_eq box27516_1_gram22_right_eq box27516_1_gram23_checked box27516_1_gram28_checked

private theorem box27516_1_gram45_run : box27516_1_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_1_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_1_gram21_right

private def box27516_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram21_right 0 0 1 9 (85130682984261) false).map Grid.toRows)
private def box27516_1_gram45_left : Option (Grid 12) := box27516_1_gram45_leftRows.map Grid.ofRows
private theorem box27516_1_gram45_left_eq : splitChild? row27516Orientation.signs box27516_1_gram21_right 0 0 1 9 (85130682984261) false = box27516_1_gram45_left := by decide +kernel

private def box27516_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram21_right 0 0 1 9 (85130682984261) true).map Grid.toRows)
private def box27516_1_gram45_right : Option (Grid 12) := box27516_1_gram45_rightRows.map Grid.ofRows
private theorem box27516_1_gram45_right_eq : splitChild? row27516Orientation.signs box27516_1_gram21_right 0 0 1 9 (85130682984261) true = box27516_1_gram45_right := by decide +kernel

private def box27516_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram45_left.bind (run row27516Orientation.signs 15 0x706276919651719076206510709571946094706276916091509196419031))).map Grid.toRows)
private def box27516_1_gram46_run0 : Option (Grid 12) := box27516_1_gram46_run0Rows.map Grid.ofRows
private theorem box27516_1_gram46_run0_eq : (box27516_1_gram45_left.bind (run row27516Orientation.signs 15 0x706276919651719076206510709571946094706276916091509196419031)) = box27516_1_gram46_run0 := by decide +kernel

private theorem box27516_1_gram46_run : box27516_1_gram45_left.bind (run row27516Orientation.signs 15 0x706276919651719076206510709571946094706276916091509196419031) = box27516_1_gram46_run0 :=
  box27516_1_gram46_run0_eq

def box27516_1_gram46 : Tree 12 := .close 15 0x706276919651719076206510709571946094706276916091509196419031
private theorem box27516_1_gram46_checked : box27516_1_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram46_run (by decide +kernel)

private def box27516_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram45_right.bind (run row27516Orientation.signs 27 0x75a887a575a887a575a887a575a887a575a887a575a887a5506185417541549160518741734140315490819343916091509196419031))).map Grid.toRows)
private def box27516_1_gram47_run0 : Option (Grid 12) := box27516_1_gram47_run0Rows.map Grid.ofRows
private theorem box27516_1_gram47_run0_eq : (box27516_1_gram45_right.bind (run row27516Orientation.signs 27 0x75a887a575a887a575a887a575a887a575a887a575a887a5506185417541549160518741734140315490819343916091509196419031)) = box27516_1_gram47_run0 := by decide +kernel

private theorem box27516_1_gram47_run : box27516_1_gram45_right.bind (run row27516Orientation.signs 27 0x75a887a575a887a575a887a575a887a575a887a575a887a5506185417541549160518741734140315490819343916091509196419031) = box27516_1_gram47_run0 :=
  box27516_1_gram47_run0_eq

private def box27516_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram47_run0 0 0 5 9 (-36776060231920) false).map Grid.toRows)
private def box27516_1_gram47_left : Option (Grid 12) := box27516_1_gram47_leftRows.map Grid.ofRows
private theorem box27516_1_gram47_left_eq : splitChild? row27516Orientation.signs box27516_1_gram47_run0 0 0 5 9 (-36776060231920) false = box27516_1_gram47_left := by decide +kernel

private def box27516_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram47_run0 0 0 5 9 (-36776060231920) true).map Grid.toRows)
private def box27516_1_gram47_right : Option (Grid 12) := box27516_1_gram47_rightRows.map Grid.ofRows
private theorem box27516_1_gram47_right_eq : splitChild? row27516Orientation.signs box27516_1_gram47_run0 0 0 5 9 (-36776060231920) true = box27516_1_gram47_right := by decide +kernel

private def box27516_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram47_left.bind (run row27516Orientation.signs 32 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681874186b975a887a57395719386b1968186b975a8b19887a5b8957395b16596b46594859386b15341549075a8b19887a5b895b495b16565948593509153415490))).map Grid.toRows)
private def box27516_1_gram48_run0 : Option (Grid 12) := box27516_1_gram48_run0Rows.map Grid.ofRows
private theorem box27516_1_gram48_run0_eq : (box27516_1_gram47_left.bind (run row27516Orientation.signs 32 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681874186b975a887a57395719386b1968186b975a8b19887a5b8957395b16596b46594859386b15341549075a8b19887a5b895b495b16565948593509153415490)) = box27516_1_gram48_run0 := by decide +kernel

private def box27516_1_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram48_run0.bind (run row27516Orientation.signs 32 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681))).map Grid.toRows)
private def box27516_1_gram48_run32 : Option (Grid 12) := box27516_1_gram48_run32Rows.map Grid.ofRows
private theorem box27516_1_gram48_run32_eq : (box27516_1_gram48_run0.bind (run row27516Orientation.signs 32 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681)) = box27516_1_gram48_run32 := by decide +kernel

private def box27516_1_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram48_run32.bind (run row27516Orientation.signs 31 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b363726072706276918741))).map Grid.toRows)
private def box27516_1_gram48_run64 : Option (Grid 12) := box27516_1_gram48_run64Rows.map Grid.ofRows
private theorem box27516_1_gram48_run64_eq : (box27516_1_gram48_run32.bind (run row27516Orientation.signs 31 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b363726072706276918741)) = box27516_1_gram48_run64 := by decide +kernel

private theorem box27516_1_gram48_run : box27516_1_gram47_left.bind (run row27516Orientation.signs 95 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681874186b975a887a57395719386b1968186b975a8b19887a5b8957395b16596b46594859386b15341549075a8b19887a5b895b495b16565948593509153415490) = box27516_1_gram48_run64 :=
  run_from_eq row27516Orientation.signs 32 63 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681874186b975a887a57395719386b1968186b975a8b19887a5b8957395b16596b46594859386b15341549075a8b19887a5b895b495b16565948593509153415490 box27516_1_gram48_run0_eq (run_from_eq row27516Orientation.signs 32 31 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681 box27516_1_gram48_run32_eq (box27516_1_gram48_run64_eq))

def box27516_1_gram48 : Tree 12 := .close 95 0x709570627691713075a885a787a573957095609485937062769187415341759054909650713075a8509787a573957095609565b3637260727062769187417590321075a887a57395709563946094719370627691968187417590216086b975a887a5739560947193706276919681874186b975a887a57395609471939681874186b975a887a57395719386b1968186b975a8b19887a5b8957395b16596b46594859386b15341549075a8b19887a5b895b495b16565948593509153415490
private theorem box27516_1_gram48_checked : box27516_1_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram48_run (by decide +kernel)

private def box27516_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram47_right.bind (run row27516Orientation.signs 3 0x953153b95341))).map Grid.toRows)
private def box27516_1_gram49_run0 : Option (Grid 12) := box27516_1_gram49_run0Rows.map Grid.ofRows
private theorem box27516_1_gram49_run0_eq : (box27516_1_gram47_right.bind (run row27516Orientation.signs 3 0x953153b95341)) = box27516_1_gram49_run0 := by decide +kernel

private theorem box27516_1_gram49_run : box27516_1_gram47_right.bind (run row27516Orientation.signs 3 0x953153b95341) = box27516_1_gram49_run0 :=
  box27516_1_gram49_run0_eq

def box27516_1_gram49 : Tree 12 := .close 3 0x953153b95341
private theorem box27516_1_gram49_checked : box27516_1_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram49_run (by decide +kernel)

def box27516_1_gram47 : Tree 12 := .split 27 0x75a887a575a887a575a887a575a887a575a887a575a887a5506185417541549160518741734140315490819343916091509196419031 5 9 (-36776060231920) box27516_1_gram48 box27516_1_gram49
private theorem box27516_1_gram47_checked : box27516_1_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram47_run box27516_1_gram47_left_eq box27516_1_gram47_right_eq box27516_1_gram48_checked box27516_1_gram49_checked

def box27516_1_gram45 : Tree 12 := .split 0 0x0 1 9 (85130682984261) box27516_1_gram46 box27516_1_gram47
private theorem box27516_1_gram45_checked : box27516_1_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram45_run box27516_1_gram45_left_eq box27516_1_gram45_right_eq box27516_1_gram46_checked box27516_1_gram47_checked

def box27516_1_gram21 : Tree 12 := .split 1 0x7194 5 9 (-58871386234200) box27516_1_gram22 box27516_1_gram45
private theorem box27516_1_gram21_checked : box27516_1_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram21_run box27516_1_gram21_left_eq box27516_1_gram21_right_eq box27516_1_gram22_checked box27516_1_gram45_checked

private def box27516_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_1_gram50_run0 : Option (Grid 12) := box27516_1_gram50_run0Rows.map Grid.ofRows
private theorem box27516_1_gram50_run0_eq : (box27516_1_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_1_gram50_run0 := by decide +kernel

private theorem box27516_1_gram50_run : box27516_1_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_1_gram50_run0 :=
  box27516_1_gram50_run0_eq

private def box27516_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram50_run0 0 0 5 9 (-58871386234200) false).map Grid.toRows)
private def box27516_1_gram50_left : Option (Grid 12) := box27516_1_gram50_leftRows.map Grid.ofRows
private theorem box27516_1_gram50_left_eq : splitChild? row27516Orientation.signs box27516_1_gram50_run0 0 0 5 9 (-58871386234200) false = box27516_1_gram50_left := by decide +kernel

private def box27516_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram50_run0 0 0 5 9 (-58871386234200) true).map Grid.toRows)
private def box27516_1_gram50_right : Option (Grid 12) := box27516_1_gram50_rightRows.map Grid.ofRows
private theorem box27516_1_gram50_right_eq : splitChild? row27516Orientation.signs box27516_1_gram50_run0 0 0 5 9 (-58871386234200) true = box27516_1_gram50_right := by decide +kernel

private def box27516_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram50_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_1_gram51_run0 : Option (Grid 12) := box27516_1_gram51_run0Rows.map Grid.ofRows
private theorem box27516_1_gram51_run0_eq : (box27516_1_gram50_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_1_gram51_run0 := by decide +kernel

private theorem box27516_1_gram51_run : box27516_1_gram50_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_1_gram51_run0 :=
  box27516_1_gram51_run0_eq

private def box27516_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram51_run0 0 0 1 9 (153641193941182) false).map Grid.toRows)
private def box27516_1_gram51_left : Option (Grid 12) := box27516_1_gram51_leftRows.map Grid.ofRows
private theorem box27516_1_gram51_left_eq : splitChild? row27516Orientation.signs box27516_1_gram51_run0 0 0 1 9 (153641193941182) false = box27516_1_gram51_left := by decide +kernel

private def box27516_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram51_run0 0 0 1 9 (153641193941182) true).map Grid.toRows)
private def box27516_1_gram51_right : Option (Grid 12) := box27516_1_gram51_rightRows.map Grid.ofRows
private theorem box27516_1_gram51_right_eq : splitChild? row27516Orientation.signs box27516_1_gram51_run0 0 0 1 9 (153641193941182) true = box27516_1_gram51_right := by decide +kernel

private def box27516_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram51_left.bind (run row27516Orientation.signs 19 0x82a7602187902160974070626021216076406120609440316394804343818193b09343919031))).map Grid.toRows)
private def box27516_1_gram52_run0 : Option (Grid 12) := box27516_1_gram52_run0Rows.map Grid.ofRows
private theorem box27516_1_gram52_run0_eq : (box27516_1_gram51_left.bind (run row27516Orientation.signs 19 0x82a7602187902160974070626021216076406120609440316394804343818193b09343919031)) = box27516_1_gram52_run0 := by decide +kernel

private theorem box27516_1_gram52_run : box27516_1_gram51_left.bind (run row27516Orientation.signs 19 0x82a7602187902160974070626021216076406120609440316394804343818193b09343919031) = box27516_1_gram52_run0 :=
  box27516_1_gram52_run0_eq

private def box27516_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram52_run0 0 0 5 9 (-80966712236480) false).map Grid.toRows)
private def box27516_1_gram52_left : Option (Grid 12) := box27516_1_gram52_leftRows.map Grid.ofRows
private theorem box27516_1_gram52_left_eq : splitChild? row27516Orientation.signs box27516_1_gram52_run0 0 0 5 9 (-80966712236480) false = box27516_1_gram52_left := by decide +kernel

private def box27516_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram52_run0 0 0 5 9 (-80966712236480) true).map Grid.toRows)
private def box27516_1_gram52_right : Option (Grid 12) := box27516_1_gram52_rightRows.map Grid.ofRows
private theorem box27516_1_gram52_right_eq : splitChild? row27516Orientation.signs box27516_1_gram52_run0 0 0 5 9 (-80966712236480) true = box27516_1_gram52_right := by decide +kernel

private def box27516_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram52_left.bind (run row27516Orientation.signs 17 0x321032b621b621b363b132b1b26121606310b2103210b195b095b094b45354915091))).map Grid.toRows)
private def box27516_1_gram53_run0 : Option (Grid 12) := box27516_1_gram53_run0Rows.map Grid.ofRows
private theorem box27516_1_gram53_run0_eq : (box27516_1_gram52_left.bind (run row27516Orientation.signs 17 0x321032b621b621b363b132b1b26121606310b2103210b195b095b094b45354915091)) = box27516_1_gram53_run0 := by decide +kernel

private theorem box27516_1_gram53_run : box27516_1_gram52_left.bind (run row27516Orientation.signs 17 0x321032b621b621b363b132b1b26121606310b2103210b195b095b094b45354915091) = box27516_1_gram53_run0 :=
  box27516_1_gram53_run0_eq

def box27516_1_gram53 : Tree 12 := .close 17 0x321032b621b621b363b132b1b26121606310b2103210b195b095b094b45354915091
private theorem box27516_1_gram53_checked : box27516_1_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram53_run (by decide +kernel)

private def box27516_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram52_right.bind (run row27516Orientation.signs 9 0x65b36310602121603210b195859360212160))).map Grid.toRows)
private def box27516_1_gram54_run0 : Option (Grid 12) := box27516_1_gram54_run0Rows.map Grid.ofRows
private theorem box27516_1_gram54_run0_eq : (box27516_1_gram52_right.bind (run row27516Orientation.signs 9 0x65b36310602121603210b195859360212160)) = box27516_1_gram54_run0 := by decide +kernel

private theorem box27516_1_gram54_run : box27516_1_gram52_right.bind (run row27516Orientation.signs 9 0x65b36310602121603210b195859360212160) = box27516_1_gram54_run0 :=
  box27516_1_gram54_run0_eq

private def box27516_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram54_run0 0 0 1 9 (139285283790741) false).map Grid.toRows)
private def box27516_1_gram54_left : Option (Grid 12) := box27516_1_gram54_leftRows.map Grid.ofRows
private theorem box27516_1_gram54_left_eq : splitChild? row27516Orientation.signs box27516_1_gram54_run0 0 0 1 9 (139285283790741) false = box27516_1_gram54_left := by decide +kernel

private def box27516_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram54_run0 0 0 1 9 (139285283790741) true).map Grid.toRows)
private def box27516_1_gram54_right : Option (Grid 12) := box27516_1_gram54_rightRows.map Grid.ofRows
private theorem box27516_1_gram54_right_eq : splitChild? row27516Orientation.signs box27516_1_gram54_run0 0 0 1 9 (139285283790741) true = box27516_1_gram54_right := by decide +kernel

private def box27516_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram54_left.bind (run row27516Orientation.signs 32 0x9275926452b3b2534281b261526196419231759042802180974082306120321075a885a787a56094706282b1b261803140318790759021809740923082306120521075a86094849381938093804343915091874190317190))).map Grid.toRows)
private def box27516_1_gram55_run0 : Option (Grid 12) := box27516_1_gram55_run0Rows.map Grid.ofRows
private theorem box27516_1_gram55_run0_eq : (box27516_1_gram54_left.bind (run row27516Orientation.signs 32 0x9275926452b3b2534281b261526196419231759042802180974082306120321075a885a787a56094706282b1b261803140318790759021809740923082306120521075a86094849381938093804343915091874190317190)) = box27516_1_gram55_run0 := by decide +kernel

private def box27516_1_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram55_run0.bind (run row27516Orientation.signs 12 0x9275926452b3b2534281b261526196419231759042802180))).map Grid.toRows)
private def box27516_1_gram55_run32 : Option (Grid 12) := box27516_1_gram55_run32Rows.map Grid.ofRows
private theorem box27516_1_gram55_run32_eq : (box27516_1_gram55_run0.bind (run row27516Orientation.signs 12 0x9275926452b3b2534281b261526196419231759042802180)) = box27516_1_gram55_run32 := by decide +kernel

private theorem box27516_1_gram55_run : box27516_1_gram54_left.bind (run row27516Orientation.signs 44 0x9275926452b3b2534281b261526196419231759042802180974082306120321075a885a787a56094706282b1b261803140318790759021809740923082306120521075a86094849381938093804343915091874190317190) = box27516_1_gram55_run32 :=
  run_from_eq row27516Orientation.signs 32 12 0x9275926452b3b2534281b261526196419231759042802180974082306120321075a885a787a56094706282b1b261803140318790759021809740923082306120521075a86094849381938093804343915091874190317190 box27516_1_gram55_run0_eq (box27516_1_gram55_run32_eq)

def box27516_1_gram55 : Tree 12 := .close 44 0x9275926452b3b2534281b261526196419231759042802180974082306120321075a885a787a56094706282b1b261803140318790759021809740923082306120521075a86094849381938093804343915091874190317190
private theorem box27516_1_gram55_checked : box27516_1_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram55_run (by decide +kernel)

private def box27516_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram54_right.bind (run row27516Orientation.signs 26 0xb15353b2b362b3526352b13263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031))).map Grid.toRows)
private def box27516_1_gram56_run0 : Option (Grid 12) := box27516_1_gram56_run0Rows.map Grid.ofRows
private theorem box27516_1_gram56_run0_eq : (box27516_1_gram54_right.bind (run row27516Orientation.signs 26 0xb15353b2b362b3526352b13263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031)) = box27516_1_gram56_run0 := by decide +kernel

private theorem box27516_1_gram56_run : box27516_1_gram54_right.bind (run row27516Orientation.signs 26 0xb15353b2b362b3526352b13263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031) = box27516_1_gram56_run0 :=
  box27516_1_gram56_run0_eq

def box27516_1_gram56 : Tree 12 := .close 26 0xb15353b2b362b3526352b13263b132b1b2615261218082306120b2105210b098b195609481938093804396b1b891439150919031
private theorem box27516_1_gram56_checked : box27516_1_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram56_run (by decide +kernel)

def box27516_1_gram54 : Tree 12 := .split 9 0x65b36310602121603210b195859360212160 1 9 (139285283790741) box27516_1_gram55 box27516_1_gram56
private theorem box27516_1_gram54_checked : box27516_1_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram54_run box27516_1_gram54_left_eq box27516_1_gram54_right_eq box27516_1_gram55_checked box27516_1_gram56_checked

def box27516_1_gram52 : Tree 12 := .split 19 0x82a7602187902160974070626021216076406120609440316394804343818193b09343919031 5 9 (-80966712236480) box27516_1_gram53 box27516_1_gram54
private theorem box27516_1_gram52_checked : box27516_1_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram51_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram52_run box27516_1_gram52_left_eq box27516_1_gram52_right_eq box27516_1_gram53_checked box27516_1_gram54_checked

private def box27516_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram51_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_1_gram57_run0 : Option (Grid 12) := box27516_1_gram57_run0Rows.map Grid.ofRows
private theorem box27516_1_gram57_run0_eq : (box27516_1_gram51_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_1_gram57_run0 := by decide +kernel

private theorem box27516_1_gram57_run : box27516_1_gram51_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_1_gram57_run0 :=
  box27516_1_gram57_run0_eq

def box27516_1_gram57 : Tree 12 := .close 1 0x9051
private theorem box27516_1_gram57_checked : box27516_1_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram51_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram57_run (by decide +kernel)

def box27516_1_gram51 : Tree 12 := .split 1 0x65b9 1 9 (153641193941182) box27516_1_gram52 box27516_1_gram57
private theorem box27516_1_gram51_checked : box27516_1_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram50_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram51_run box27516_1_gram51_left_eq box27516_1_gram51_right_eq box27516_1_gram52_checked box27516_1_gram57_checked

private theorem box27516_1_gram58_run : box27516_1_gram50_right.bind (run row27516Orientation.signs 0 0x0) = box27516_1_gram50_right :=
  run_from_zero row27516Orientation.signs 0 box27516_1_gram50_right

private def box27516_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram50_right 0 0 1 9 (164728064296339) false).map Grid.toRows)
private def box27516_1_gram58_left : Option (Grid 12) := box27516_1_gram58_leftRows.map Grid.ofRows
private theorem box27516_1_gram58_left_eq : splitChild? row27516Orientation.signs box27516_1_gram50_right 0 0 1 9 (164728064296339) false = box27516_1_gram58_left := by decide +kernel

private def box27516_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram50_right 0 0 1 9 (164728064296339) true).map Grid.toRows)
private def box27516_1_gram58_right : Option (Grid 12) := box27516_1_gram58_rightRows.map Grid.ofRows
private theorem box27516_1_gram58_right_eq : splitChild? row27516Orientation.signs box27516_1_gram50_right 0 0 1 9 (164728064296339) true = box27516_1_gram58_right := by decide +kernel

private def box27516_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram58_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031))).map Grid.toRows)
private def box27516_1_gram59_run0 : Option (Grid 12) := box27516_1_gram59_run0Rows.map Grid.ofRows
private theorem box27516_1_gram59_run0_eq : (box27516_1_gram58_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031)) = box27516_1_gram59_run0 := by decide +kernel

private theorem box27516_1_gram59_run : box27516_1_gram58_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031) = box27516_1_gram59_run0 :=
  box27516_1_gram59_run0_eq

private def box27516_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram59_run0 0 0 5 9 (-36776060231920) false).map Grid.toRows)
private def box27516_1_gram59_left : Option (Grid 12) := box27516_1_gram59_leftRows.map Grid.ofRows
private theorem box27516_1_gram59_left_eq : splitChild? row27516Orientation.signs box27516_1_gram59_run0 0 0 5 9 (-36776060231920) false = box27516_1_gram59_left := by decide +kernel

private def box27516_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram59_run0 0 0 5 9 (-36776060231920) true).map Grid.toRows)
private def box27516_1_gram59_right : Option (Grid 12) := box27516_1_gram59_rightRows.map Grid.ofRows
private theorem box27516_1_gram59_right_eq : splitChild? row27516Orientation.signs box27516_1_gram59_run0 0 0 5 9 (-36776060231920) true = box27516_1_gram59_right := by decide +kernel

private def box27516_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram59_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_1_gram60_run0 : Option (Grid 12) := box27516_1_gram60_run0Rows.map Grid.ofRows
private theorem box27516_1_gram60_run0_eq : (box27516_1_gram59_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_1_gram60_run0 := by decide +kernel

private theorem box27516_1_gram60_run : box27516_1_gram59_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_1_gram60_run0 :=
  box27516_1_gram60_run0_eq

private def box27516_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram60_run0 0 0 1 9 (144828718968319) false).map Grid.toRows)
private def box27516_1_gram60_left : Option (Grid 12) := box27516_1_gram60_leftRows.map Grid.ofRows
private theorem box27516_1_gram60_left_eq : splitChild? row27516Orientation.signs box27516_1_gram60_run0 0 0 1 9 (144828718968319) false = box27516_1_gram60_left := by decide +kernel

private def box27516_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram60_run0 0 0 1 9 (144828718968319) true).map Grid.toRows)
private def box27516_1_gram60_right : Option (Grid 12) := box27516_1_gram60_rightRows.map Grid.ofRows
private theorem box27516_1_gram60_right_eq : splitChild? row27516Orientation.signs box27516_1_gram60_run0 0 0 1 9 (144828718968319) true = box27516_1_gram60_right := by decide +kernel

private def box27516_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram60_left.bind (run row27516Orientation.signs 24 0x87a587907590974075a885a787a570626021879075902160764075a86094804370624031879076406094439180919031))).map Grid.toRows)
private def box27516_1_gram61_run0 : Option (Grid 12) := box27516_1_gram61_run0Rows.map Grid.ofRows
private theorem box27516_1_gram61_run0_eq : (box27516_1_gram60_left.bind (run row27516Orientation.signs 24 0x87a587907590974075a885a787a570626021879075902160764075a86094804370624031879076406094439180919031)) = box27516_1_gram61_run0 := by decide +kernel

private theorem box27516_1_gram61_run : box27516_1_gram60_left.bind (run row27516Orientation.signs 24 0x87a587907590974075a885a787a570626021879075902160764075a86094804370624031879076406094439180919031) = box27516_1_gram61_run0 :=
  box27516_1_gram61_run0_eq

def box27516_1_gram61 : Tree 12 := .close 24 0x87a587907590974075a885a787a570626021879075902160764075a86094804370624031879076406094439180919031
private theorem box27516_1_gram61_checked : box27516_1_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram61_run (by decide +kernel)

private def box27516_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram60_right.bind (run row27516Orientation.signs 9 0x61206094408180318493819396b143919031))).map Grid.toRows)
private def box27516_1_gram62_run0 : Option (Grid 12) := box27516_1_gram62_run0Rows.map Grid.ofRows
private theorem box27516_1_gram62_run0_eq : (box27516_1_gram60_right.bind (run row27516Orientation.signs 9 0x61206094408180318493819396b143919031)) = box27516_1_gram62_run0 := by decide +kernel

private theorem box27516_1_gram62_run : box27516_1_gram60_right.bind (run row27516Orientation.signs 9 0x61206094408180318493819396b143919031) = box27516_1_gram62_run0 :=
  box27516_1_gram62_run0_eq

def box27516_1_gram62 : Tree 12 := .close 9 0x61206094408180318493819396b143919031
private theorem box27516_1_gram62_checked : box27516_1_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram60_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram62_run (by decide +kernel)

def box27516_1_gram60 : Tree 12 := .split 1 0x8593 1 9 (144828718968319) box27516_1_gram61 box27516_1_gram62
private theorem box27516_1_gram60_checked : box27516_1_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram60_run box27516_1_gram60_left_eq box27516_1_gram60_right_eq box27516_1_gram61_checked box27516_1_gram62_checked

private def box27516_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram59_right.bind (run row27516Orientation.signs 15 0x93a8a395a970a095a983a0835031a3985097a395a985859353b975a88593))).map Grid.toRows)
private def box27516_1_gram63_run0 : Option (Grid 12) := box27516_1_gram63_run0Rows.map Grid.ofRows
private theorem box27516_1_gram63_run0_eq : (box27516_1_gram59_right.bind (run row27516Orientation.signs 15 0x93a8a395a970a095a983a0835031a3985097a395a985859353b975a88593)) = box27516_1_gram63_run0 := by decide +kernel

private theorem box27516_1_gram63_run : box27516_1_gram59_right.bind (run row27516Orientation.signs 15 0x93a8a395a970a095a983a0835031a3985097a395a985859353b975a88593) = box27516_1_gram63_run0 :=
  box27516_1_gram63_run0_eq

def box27516_1_gram63 : Tree 12 := .close 15 0x93a8a395a970a095a983a0835031a3985097a395a985859353b975a88593
private theorem box27516_1_gram63_checked : box27516_1_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram63_run (by decide +kernel)

def box27516_1_gram59 : Tree 12 := .split 11 0x87907062764060944031438181938043439180919031 5 9 (-36776060231920) box27516_1_gram60 box27516_1_gram63
private theorem box27516_1_gram59_checked : box27516_1_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram59_run box27516_1_gram59_left_eq box27516_1_gram59_right_eq box27516_1_gram60_checked box27516_1_gram63_checked

private def box27516_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram58_right.bind (run row27516Orientation.signs 30 0xb0626081b06186416021849021808270874082306120b2103210609470624081b03180318490216076406094b19381938093804396b14391b0919031))).map Grid.toRows)
private def box27516_1_gram64_run0 : Option (Grid 12) := box27516_1_gram64_run0Rows.map Grid.ofRows
private theorem box27516_1_gram64_run0_eq : (box27516_1_gram58_right.bind (run row27516Orientation.signs 30 0xb0626081b06186416021849021808270874082306120b2103210609470624081b03180318490216076406094b19381938093804396b14391b0919031)) = box27516_1_gram64_run0 := by decide +kernel

private theorem box27516_1_gram64_run : box27516_1_gram58_right.bind (run row27516Orientation.signs 30 0xb0626081b06186416021849021808270874082306120b2103210609470624081b03180318490216076406094b19381938093804396b14391b0919031) = box27516_1_gram64_run0 :=
  box27516_1_gram64_run0_eq

def box27516_1_gram64 : Tree 12 := .close 30 0xb0626081b06186416021849021808270874082306120b2103210609470624081b03180318490216076406094b19381938093804396b14391b0919031
private theorem box27516_1_gram64_checked : box27516_1_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram64_run (by decide +kernel)

def box27516_1_gram58 : Tree 12 := .split 0 0x0 1 9 (164728064296339) box27516_1_gram59 box27516_1_gram64
private theorem box27516_1_gram58_checked : box27516_1_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram50_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram58_run box27516_1_gram58_left_eq box27516_1_gram58_right_eq box27516_1_gram59_checked box27516_1_gram64_checked

def box27516_1_gram50 : Tree 12 := .split 1 0x96b1 5 9 (-58871386234200) box27516_1_gram51 box27516_1_gram58
private theorem box27516_1_gram50_checked : box27516_1_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram50_run box27516_1_gram50_left_eq box27516_1_gram50_right_eq box27516_1_gram51_checked box27516_1_gram58_checked

def box27516_1_gram20 : Tree 12 := .split 0 0x0 1 9 (124929373640300) box27516_1_gram21 box27516_1_gram50
theorem box27516_1_gram20_checked : box27516_1_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram20_run box27516_1_gram20_left_eq box27516_1_gram20_right_eq box27516_1_gram21_checked box27516_1_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
