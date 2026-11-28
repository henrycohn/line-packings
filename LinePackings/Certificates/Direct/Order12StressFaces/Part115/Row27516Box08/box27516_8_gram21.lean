module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box08.Bounds

/-! # Gram checks for row 27516 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_8_gram21_run0 : Option (Grid 12) := box27516_8_gram21_run0Rows.map Grid.ofRows
private theorem box27516_8_gram21_run0_eq : (box27516_8_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_8_gram21_run0 := by decide +kernel

private theorem box27516_8_gram21_run : box27516_8_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_8_gram21_run0 :=
  box27516_8_gram21_run0_eq

private def box27516_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram21_run0 0 0 5 9 (-63254904137166) false).map Grid.toRows)
private def box27516_8_gram21_left : Option (Grid 12) := box27516_8_gram21_leftRows.map Grid.ofRows
private theorem box27516_8_gram21_left_eq : splitChild? row27516Orientation.signs box27516_8_gram21_run0 0 0 5 9 (-63254904137166) false = box27516_8_gram21_left := by decide +kernel

private def box27516_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram21_run0 0 0 5 9 (-63254904137166) true).map Grid.toRows)
private def box27516_8_gram21_right : Option (Grid 12) := box27516_8_gram21_rightRows.map Grid.ofRows
private theorem box27516_8_gram21_right_eq : splitChild? row27516Orientation.signs box27516_8_gram21_run0 0 0 5 9 (-63254904137166) true = box27516_8_gram21_right := by decide +kernel

private theorem box27516_8_gram22_run : box27516_8_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram21_left

private def box27516_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram21_left 0 0 1 9 (90492627072818) false).map Grid.toRows)
private def box27516_8_gram22_left : Option (Grid 12) := box27516_8_gram22_leftRows.map Grid.ofRows
private theorem box27516_8_gram22_left_eq : splitChild? row27516Orientation.signs box27516_8_gram21_left 0 0 1 9 (90492627072818) false = box27516_8_gram22_left := by decide +kernel

private def box27516_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram21_left 0 0 1 9 (90492627072818) true).map Grid.toRows)
private def box27516_8_gram22_right : Option (Grid 12) := box27516_8_gram22_rightRows.map Grid.ofRows
private theorem box27516_8_gram22_right_eq : splitChild? row27516Orientation.signs box27516_8_gram21_left 0 0 1 9 (90492627072818) true = box27516_8_gram22_right := by decide +kernel

private def box27516_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram22_left.bind (run row27516Orientation.signs 12 0x8193709165b9639471946094918484934391409196419041))).map Grid.toRows)
private def box27516_8_gram23_run0 : Option (Grid 12) := box27516_8_gram23_run0Rows.map Grid.ofRows
private theorem box27516_8_gram23_run0_eq : (box27516_8_gram22_left.bind (run row27516Orientation.signs 12 0x8193709165b9639471946094918484934391409196419041)) = box27516_8_gram23_run0 := by decide +kernel

private theorem box27516_8_gram23_run : box27516_8_gram22_left.bind (run row27516Orientation.signs 12 0x8193709165b9639471946094918484934391409196419041) = box27516_8_gram23_run0 :=
  box27516_8_gram23_run0_eq

private def box27516_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram23_run0 0 0 5 9 (-83766839006703) false).map Grid.toRows)
private def box27516_8_gram23_left : Option (Grid 12) := box27516_8_gram23_leftRows.map Grid.ofRows
private theorem box27516_8_gram23_left_eq : splitChild? row27516Orientation.signs box27516_8_gram23_run0 0 0 5 9 (-83766839006703) false = box27516_8_gram23_left := by decide +kernel

private def box27516_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram23_run0 0 0 5 9 (-83766839006703) true).map Grid.toRows)
private def box27516_8_gram23_right : Option (Grid 12) := box27516_8_gram23_rightRows.map Grid.ofRows
private theorem box27516_8_gram23_right_eq : splitChild? row27516Orientation.signs box27516_8_gram23_run0 0 0 5 9 (-83766839006703) true = box27516_8_gram23_right := by decide +kernel

private def box27516_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_8_gram24_run0 : Option (Grid 12) := box27516_8_gram24_run0Rows.map Grid.ofRows
private theorem box27516_8_gram24_run0_eq : (box27516_8_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_8_gram24_run0 := by decide +kernel

private theorem box27516_8_gram24_run : box27516_8_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_8_gram24_run0 :=
  box27516_8_gram24_run0_eq

private def box27516_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram24_run0 0 0 1 9 (71585947119180) false).map Grid.toRows)
private def box27516_8_gram24_left : Option (Grid 12) := box27516_8_gram24_leftRows.map Grid.ofRows
private theorem box27516_8_gram24_left_eq : splitChild? row27516Orientation.signs box27516_8_gram24_run0 0 0 1 9 (71585947119180) false = box27516_8_gram24_left := by decide +kernel

private def box27516_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram24_run0 0 0 1 9 (71585947119180) true).map Grid.toRows)
private def box27516_8_gram24_right : Option (Grid 12) := box27516_8_gram24_rightRows.map Grid.ofRows
private theorem box27516_8_gram24_right_eq : splitChild? row27516Orientation.signs box27516_8_gram24_run0 0 0 1 9 (71585947119180) true = box27516_8_gram24_right := by decide +kernel

private def box27516_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram24_left.bind (run row27516Orientation.signs 29 0x70627691719097407620612070a8a095a985719460949184859384938093a08370627691859153914391a0918091509140918741964190417190))).map Grid.toRows)
private def box27516_8_gram25_run0 : Option (Grid 12) := box27516_8_gram25_run0Rows.map Grid.ofRows
private theorem box27516_8_gram25_run0_eq : (box27516_8_gram24_left.bind (run row27516Orientation.signs 29 0x70627691719097407620612070a8a095a985719460949184859384938093a08370627691859153914391a0918091509140918741964190417190)) = box27516_8_gram25_run0 := by decide +kernel

private theorem box27516_8_gram25_run : box27516_8_gram24_left.bind (run row27516Orientation.signs 29 0x70627691719097407620612070a8a095a985719460949184859384938093a08370627691859153914391a0918091509140918741964190417190) = box27516_8_gram25_run0 :=
  box27516_8_gram25_run0_eq

def box27516_8_gram25 : Tree 12 := .close 29 0x70627691719097407620612070a8a095a985719460949184859384938093a08370627691859153914391a0918091509140918741964190417190
private theorem box27516_8_gram25_checked : box27516_8_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram25_run (by decide +kernel)

private def box27516_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram24_right.bind (run row27516Orientation.signs 32 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190612075a8609470627691874196417190612060947062964160946174769196417190a98561747062769185918491719060948193a08370627691809196419031))).map Grid.toRows)
private def box27516_8_gram26_run0 : Option (Grid 12) := box27516_8_gram26_run0Rows.map Grid.ofRows
private theorem box27516_8_gram26_run0_eq : (box27516_8_gram24_right.bind (run row27516Orientation.signs 32 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190612075a8609470627691874196417190612060947062964160946174769196417190a98561747062769185918491719060948193a08370627691809196419031)) = box27516_8_gram26_run0 := by decide +kernel

private def box27516_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram26_run0.bind (run row27516Orientation.signs 32 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190))).map Grid.toRows)
private def box27516_8_gram26_run32 : Option (Grid 12) := box27516_8_gram26_run32Rows.map Grid.ofRows
private theorem box27516_8_gram26_run32_eq : (box27516_8_gram26_run0.bind (run row27516Orientation.signs 32 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190)) = box27516_8_gram26_run32 := by decide +kernel

private def box27516_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram26_run32.bind (run row27516Orientation.signs 23 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a983706276919641))).map Grid.toRows)
private def box27516_8_gram26_run64 : Option (Grid 12) := box27516_8_gram26_run64Rows.map Grid.ofRows
private theorem box27516_8_gram26_run64_eq : (box27516_8_gram26_run32.bind (run row27516Orientation.signs 23 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a983706276919641)) = box27516_8_gram26_run64 := by decide +kernel

private theorem box27516_8_gram26_run : box27516_8_gram24_right.bind (run row27516Orientation.signs 87 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190612075a8609470627691874196417190612060947062964160946174769196417190a98561747062769185918491719060948193a08370627691809196419031) = box27516_8_gram26_run64 :=
  run_from_eq row27516Orientation.signs 32 55 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190612075a8609470627691874196417190612060947062964160946174769196417190a98561747062769185918491719060948193a08370627691809196419031 box27516_8_gram26_run0_eq (run_from_eq row27516Orientation.signs 32 23 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190 box27516_8_gram26_run32_eq (box27516_8_gram26_run64_eq))

private def box27516_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram26_run64 0 0 1 9 (81039287095999) false).map Grid.toRows)
private def box27516_8_gram26_left : Option (Grid 12) := box27516_8_gram26_leftRows.map Grid.ofRows
private theorem box27516_8_gram26_left_eq : splitChild? row27516Orientation.signs box27516_8_gram26_run64 0 0 1 9 (81039287095999) false = box27516_8_gram26_left := by decide +kernel

private def box27516_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram26_run64 0 0 1 9 (81039287095999) true).map Grid.toRows)
private def box27516_8_gram26_right : Option (Grid 12) := box27516_8_gram26_rightRows.map Grid.ofRows
private theorem box27516_8_gram26_right_eq : splitChild? row27516Orientation.signs box27516_8_gram26_run64 0 0 1 9 (81039287095999) true = box27516_8_gram26_right := by decide +kernel

private def box27516_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram26_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_8_gram27_run0 : Option (Grid 12) := box27516_8_gram27_run0Rows.map Grid.ofRows
private theorem box27516_8_gram27_run0_eq : (box27516_8_gram26_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_8_gram27_run0 := by decide +kernel

private theorem box27516_8_gram27_run : box27516_8_gram26_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_8_gram27_run0 :=
  box27516_8_gram27_run0_eq

def box27516_8_gram27 : Tree 12 := .close 1 0x9051
private theorem box27516_8_gram27_checked : box27516_8_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram27_run (by decide +kernel)

private def box27516_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram26_right.bind (run row27516Orientation.signs 3 0xa9535391a970))).map Grid.toRows)
private def box27516_8_gram28_run0 : Option (Grid 12) := box27516_8_gram28_run0Rows.map Grid.ofRows
private theorem box27516_8_gram28_run0_eq : (box27516_8_gram26_right.bind (run row27516Orientation.signs 3 0xa9535391a970)) = box27516_8_gram28_run0 := by decide +kernel

private theorem box27516_8_gram28_run : box27516_8_gram26_right.bind (run row27516Orientation.signs 3 0xa9535391a970) = box27516_8_gram28_run0 :=
  box27516_8_gram28_run0_eq

def box27516_8_gram28 : Tree 12 := .close 3 0xa9535391a970
private theorem box27516_8_gram28_checked : box27516_8_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram28_run (by decide +kernel)

def box27516_8_gram26 : Tree 12 := .split 87 0x95a8a398509775a3a9537062769185917190a97085a995a8a398a9837062a970a398a0986094a9837062769196417190a9706120a3986094a983a0737062769196417341a970612073a8a398a0956094874196417190a97061205097a09575a85097609470627691874196417190612075a8609470627691874196417190612060947062964160946174769196417190a98561747062769185918491719060948193a08370627691809196419031 1 9 (81039287095999) box27516_8_gram27 box27516_8_gram28
private theorem box27516_8_gram26_checked : box27516_8_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram26_run box27516_8_gram26_left_eq box27516_8_gram26_right_eq box27516_8_gram27_checked box27516_8_gram28_checked

def box27516_8_gram24 : Tree 12 := .split 1 0x8593 1 9 (71585947119180) box27516_8_gram25 box27516_8_gram26
private theorem box27516_8_gram24_checked : box27516_8_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram24_run box27516_8_gram24_left_eq box27516_8_gram24_right_eq box27516_8_gram25_checked box27516_8_gram26_checked

private theorem box27516_8_gram29_run : box27516_8_gram23_right.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram23_right :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram23_right

private def box27516_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram23_right 0 0 1 9 (71585947119180) false).map Grid.toRows)
private def box27516_8_gram29_left : Option (Grid 12) := box27516_8_gram29_leftRows.map Grid.ofRows
private theorem box27516_8_gram29_left_eq : splitChild? row27516Orientation.signs box27516_8_gram23_right 0 0 1 9 (71585947119180) false = box27516_8_gram29_left := by decide +kernel

private def box27516_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram23_right 0 0 1 9 (71585947119180) true).map Grid.toRows)
private def box27516_8_gram29_right : Option (Grid 12) := box27516_8_gram29_rightRows.map Grid.ofRows
private theorem box27516_8_gram29_right_eq : splitChild? row27516Orientation.signs box27516_8_gram23_right 0 0 1 9 (71585947119180) true = box27516_8_gram29_right := by decide +kernel

private def box27516_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram29_left.bind (run row27516Orientation.signs 10 0x10b5b195b095b16565b3b0936591509196419041))).map Grid.toRows)
private def box27516_8_gram30_run0 : Option (Grid 12) := box27516_8_gram30_run0Rows.map Grid.ofRows
private theorem box27516_8_gram30_run0_eq : (box27516_8_gram29_left.bind (run row27516Orientation.signs 10 0x10b5b195b095b16565b3b0936591509196419041)) = box27516_8_gram30_run0 := by decide +kernel

private theorem box27516_8_gram30_run : box27516_8_gram29_left.bind (run row27516Orientation.signs 10 0x10b5b195b095b16565b3b0936591509196419041) = box27516_8_gram30_run0 :=
  box27516_8_gram30_run0_eq

def box27516_8_gram30 : Tree 12 := .close 10 0x10b5b195b095b16565b3b0936591509196419041
private theorem box27516_8_gram30_checked : box27516_8_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram30_run (by decide +kernel)

private def box27516_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram29_right.bind (run row27516Orientation.signs 15 0x918787a57195715454917590549075a88593706276915391509187419031))).map Grid.toRows)
private def box27516_8_gram31_run0 : Option (Grid 12) := box27516_8_gram31_run0Rows.map Grid.ofRows
private theorem box27516_8_gram31_run0_eq : (box27516_8_gram29_right.bind (run row27516Orientation.signs 15 0x918787a57195715454917590549075a88593706276915391509187419031)) = box27516_8_gram31_run0 := by decide +kernel

private theorem box27516_8_gram31_run : box27516_8_gram29_right.bind (run row27516Orientation.signs 15 0x918787a57195715454917590549075a88593706276915391509187419031) = box27516_8_gram31_run0 :=
  box27516_8_gram31_run0_eq

def box27516_8_gram31 : Tree 12 := .close 15 0x918787a57195715454917590549075a88593706276915391509187419031
private theorem box27516_8_gram31_checked : box27516_8_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram31_run (by decide +kernel)

def box27516_8_gram29 : Tree 12 := .split 0 0x0 1 9 (71585947119180) box27516_8_gram30 box27516_8_gram31
private theorem box27516_8_gram29_checked : box27516_8_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram29_run box27516_8_gram29_left_eq box27516_8_gram29_right_eq box27516_8_gram30_checked box27516_8_gram31_checked

def box27516_8_gram23 : Tree 12 := .split 12 0x8193709165b9639471946094918484934391409196419041 5 9 (-83766839006703) box27516_8_gram24 box27516_8_gram29
private theorem box27516_8_gram23_checked : box27516_8_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram23_run box27516_8_gram23_left_eq box27516_8_gram23_right_eq box27516_8_gram24_checked box27516_8_gram29_checked

private theorem box27516_8_gram32_run : box27516_8_gram22_right.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram22_right :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram22_right

private def box27516_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram22_right 0 0 5 9 (-83766839006703) false).map Grid.toRows)
private def box27516_8_gram32_left : Option (Grid 12) := box27516_8_gram32_leftRows.map Grid.ofRows
private theorem box27516_8_gram32_left_eq : splitChild? row27516Orientation.signs box27516_8_gram22_right 0 0 5 9 (-83766839006703) false = box27516_8_gram32_left := by decide +kernel

private def box27516_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram22_right 0 0 5 9 (-83766839006703) true).map Grid.toRows)
private def box27516_8_gram32_right : Option (Grid 12) := box27516_8_gram32_rightRows.map Grid.ofRows
private theorem box27516_8_gram32_right_eq : splitChild? row27516Orientation.signs box27516_8_gram22_right 0 0 5 9 (-83766839006703) true = box27516_8_gram32_right := by decide +kernel

private theorem box27516_8_gram33_run : box27516_8_gram32_left.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram32_left :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram32_left

private def box27516_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram32_left 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27516_8_gram33_left : Option (Grid 12) := box27516_8_gram33_leftRows.map Grid.ofRows
private theorem box27516_8_gram33_left_eq : splitChild? row27516Orientation.signs box27516_8_gram32_left 0 0 1 9 (109929323610833) false = box27516_8_gram33_left := by decide +kernel

private def box27516_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram32_left 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27516_8_gram33_right : Option (Grid 12) := box27516_8_gram33_rightRows.map Grid.ofRows
private theorem box27516_8_gram33_right_eq : splitChild? row27516Orientation.signs box27516_8_gram32_left 0 0 1 9 (109929323610833) true = box27516_8_gram33_right := by decide +kernel

private def box27516_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram33_left.bind (run row27516Orientation.signs 11 0x60947062769187414031719460948193439196419031))).map Grid.toRows)
private def box27516_8_gram34_run0 : Option (Grid 12) := box27516_8_gram34_run0Rows.map Grid.ofRows
private theorem box27516_8_gram34_run0_eq : (box27516_8_gram33_left.bind (run row27516Orientation.signs 11 0x60947062769187414031719460948193439196419031)) = box27516_8_gram34_run0 := by decide +kernel

private theorem box27516_8_gram34_run : box27516_8_gram33_left.bind (run row27516Orientation.signs 11 0x60947062769187414031719460948193439196419031) = box27516_8_gram34_run0 :=
  box27516_8_gram34_run0_eq

private def box27516_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram34_run0 0 0 5 9 (-94022806441472) false).map Grid.toRows)
private def box27516_8_gram34_left : Option (Grid 12) := box27516_8_gram34_leftRows.map Grid.ofRows
private theorem box27516_8_gram34_left_eq : splitChild? row27516Orientation.signs box27516_8_gram34_run0 0 0 5 9 (-94022806441472) false = box27516_8_gram34_left := by decide +kernel

private def box27516_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram34_run0 0 0 5 9 (-94022806441472) true).map Grid.toRows)
private def box27516_8_gram34_right : Option (Grid 12) := box27516_8_gram34_rightRows.map Grid.ofRows
private theorem box27516_8_gram34_right_eq : splitChild? row27516Orientation.signs box27516_8_gram34_run0 0 0 5 9 (-94022806441472) true = box27516_8_gram34_right := by decide +kernel

private def box27516_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram34_left.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_8_gram35_run0 : Option (Grid 12) := box27516_8_gram35_run0Rows.map Grid.ofRows
private theorem box27516_8_gram35_run0_eq : (box27516_8_gram34_left.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_8_gram35_run0 := by decide +kernel

private theorem box27516_8_gram35_run : box27516_8_gram34_left.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_8_gram35_run0 :=
  box27516_8_gram35_run0_eq

private def box27516_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram35_run0 0 0 1 9 (100210975341825) false).map Grid.toRows)
private def box27516_8_gram35_left : Option (Grid 12) := box27516_8_gram35_leftRows.map Grid.ofRows
private theorem box27516_8_gram35_left_eq : splitChild? row27516Orientation.signs box27516_8_gram35_run0 0 0 1 9 (100210975341825) false = box27516_8_gram35_left := by decide +kernel

private def box27516_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram35_run0 0 0 1 9 (100210975341825) true).map Grid.toRows)
private def box27516_8_gram35_right : Option (Grid 12) := box27516_8_gram35_rightRows.map Grid.ofRows
private theorem box27516_8_gram35_right_eq : splitChild? row27516Orientation.signs box27516_8_gram35_run0 0 0 1 9 (100210975341825) true = box27516_8_gram35_right := by decide +kernel

private def box27516_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram35_left.bind (run row27516Orientation.signs 32 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a9837062869176918741964171902180a97082702160974087406120a3986094706276918491809140317190a9706094a0548193a083706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_8_gram36_run0 : Option (Grid 12) := box27516_8_gram36_run0Rows.map Grid.ofRows
private theorem box27516_8_gram36_run0_eq : (box27516_8_gram35_left.bind (run row27516Orientation.signs 32 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a9837062869176918741964171902180a97082702160974087406120a3986094706276918491809140317190a9706094a0548193a083706276915491439180915091964190317190)) = box27516_8_gram36_run0 := by decide +kernel

private def box27516_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram36_run0.bind (run row27516Orientation.signs 32 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a983706286917691))).map Grid.toRows)
private def box27516_8_gram36_run32 : Option (Grid 12) := box27516_8_gram36_run32Rows.map Grid.ofRows
private theorem box27516_8_gram36_run32_eq : (box27516_8_gram36_run0.bind (run row27516Orientation.signs 32 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a983706286917691)) = box27516_8_gram36_run32 := by decide +kernel

private def box27516_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram36_run32.bind (run row27516Orientation.signs 19 0x5074756465b375a354a37062546153615061734160316321602132802180a470826082307620))).map Grid.toRows)
private def box27516_8_gram36_run64 : Option (Grid 12) := box27516_8_gram36_run64Rows.map Grid.ofRows
private theorem box27516_8_gram36_run64_eq : (box27516_8_gram36_run32.bind (run row27516Orientation.signs 19 0x5074756465b375a354a37062546153615061734160316321602132802180a470826082307620)) = box27516_8_gram36_run64 := by decide +kernel

private theorem box27516_8_gram36_run : box27516_8_gram35_left.bind (run row27516Orientation.signs 83 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a9837062869176918741964171902180a97082702160974087406120a3986094706276918491809140317190a9706094a0548193a083706276915491439180915091964190317190) = box27516_8_gram36_run64 :=
  run_from_eq row27516Orientation.signs 32 51 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a9837062869176918741964171902180a97082702160974087406120a3986094706276918491809140317190a9706094a0548193a083706276915491439180915091964190317190 box27516_8_gram36_run0_eq (run_from_eq row27516Orientation.signs 32 19 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a983706286917691 box27516_8_gram36_run32_eq (box27516_8_gram36_run64_eq))

def box27516_8_gram36 : Tree 12 := .close 83 0x5074756465b375a354a37062546153615061734160316321602132802180a4708260823076206120321065b973a8a398a09563946094a983706286917691826187419641602171902180a97082709740823061203210a398a098a0956094a9837062869176918741964171902180a97082702160974087406120a3986094706276918491809140317190a9706094a0548193a083706276915491439180915091964190317190
private theorem box27516_8_gram36_checked : box27516_8_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram36_run (by decide +kernel)

private def box27516_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram35_right.bind (run row27516Orientation.signs 32 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769196416021719021808270974087408230612032106094706276918491809140317190216060948193706296b176914391409190317190))).map Grid.toRows)
private def box27516_8_gram37_run0 : Option (Grid 12) := box27516_8_gram37_run0Rows.map Grid.ofRows
private theorem box27516_8_gram37_run0_eq : (box27516_8_gram35_right.bind (run row27516Orientation.signs 32 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769196416021719021808270974087408230612032106094706276918491809140317190216060948193706296b176914391409190317190)) = box27516_8_gram37_run0 := by decide +kernel

private def box27516_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram37_run0.bind (run row27516Orientation.signs 16 0x6120609496727691928182619231719021808270974087409230823086206120))).map Grid.toRows)
private def box27516_8_gram37_run32 : Option (Grid 12) := box27516_8_gram37_run32Rows.map Grid.ofRows
private theorem box27516_8_gram37_run32_eq : (box27516_8_gram37_run0.bind (run row27516Orientation.signs 16 0x6120609496727691928182619231719021808270974087409230823086206120)) = box27516_8_gram37_run32 := by decide +kernel

private theorem box27516_8_gram37_run : box27516_8_gram35_right.bind (run row27516Orientation.signs 48 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769196416021719021808270974087408230612032106094706276918491809140317190216060948193706296b176914391409190317190) = box27516_8_gram37_run32 :=
  run_from_eq row27516Orientation.signs 32 16 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769196416021719021808270974087408230612032106094706276918491809140317190216060948193706296b176914391409190317190 box27516_8_gram37_run0_eq (box27516_8_gram37_run32_eq)

def box27516_8_gram37 : Tree 12 := .close 48 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769196416021719021808270974087408230612032106094706276918491809140317190216060948193706296b176914391409190317190
private theorem box27516_8_gram37_checked : box27516_8_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram37_run (by decide +kernel)

def box27516_8_gram35 : Tree 12 := .split 3 0x86b9b8958593 1 9 (100210975341825) box27516_8_gram36 box27516_8_gram37
private theorem box27516_8_gram35_checked : box27516_8_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram35_run box27516_8_gram35_left_eq box27516_8_gram35_right_eq box27516_8_gram36_checked box27516_8_gram37_checked

private def box27516_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram34_right.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_8_gram38_run0 : Option (Grid 12) := box27516_8_gram38_run0Rows.map Grid.ofRows
private theorem box27516_8_gram38_run0_eq : (box27516_8_gram34_right.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_8_gram38_run0 := by decide +kernel

private theorem box27516_8_gram38_run : box27516_8_gram34_right.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_8_gram38_run0 :=
  box27516_8_gram38_run0_eq

private def box27516_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram38_run0 0 0 1 9 (100210975341825) false).map Grid.toRows)
private def box27516_8_gram38_left : Option (Grid 12) := box27516_8_gram38_leftRows.map Grid.ofRows
private theorem box27516_8_gram38_left_eq : splitChild? row27516Orientation.signs box27516_8_gram38_run0 0 0 1 9 (100210975341825) false = box27516_8_gram38_left := by decide +kernel

private def box27516_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram38_run0 0 0 1 9 (100210975341825) true).map Grid.toRows)
private def box27516_8_gram38_right : Option (Grid 12) := box27516_8_gram38_rightRows.map Grid.ofRows
private theorem box27516_8_gram38_right_eq : splitChild? row27516Orientation.signs box27516_8_gram38_run0 0 0 1 9 (100210975341825) true = box27516_8_gram38_right := by decide +kernel

private def box27516_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram38_left.bind (run row27516Orientation.signs 14 0x80a7a097a095a9858593a08370627691859153918091509190317190))).map Grid.toRows)
private def box27516_8_gram39_run0 : Option (Grid 12) := box27516_8_gram39_run0Rows.map Grid.ofRows
private theorem box27516_8_gram39_run0_eq : (box27516_8_gram38_left.bind (run row27516Orientation.signs 14 0x80a7a097a095a9858593a08370627691859153918091509190317190)) = box27516_8_gram39_run0 := by decide +kernel

private theorem box27516_8_gram39_run : box27516_8_gram38_left.bind (run row27516Orientation.signs 14 0x80a7a097a095a9858593a08370627691859153918091509190317190) = box27516_8_gram39_run0 :=
  box27516_8_gram39_run0_eq

def box27516_8_gram39 : Tree 12 := .close 14 0x80a7a097a095a9858593a08370627691859153918091509190317190
private theorem box27516_8_gram39_checked : box27516_8_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram39_run (by decide +kernel)

private def box27516_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram38_right.bind (run row27516Orientation.signs 32 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769187419641719021808270974087408230612032106094706276918091403171902160609484938193706296b176914391409190317190))).map Grid.toRows)
private def box27516_8_gram40_run0 : Option (Grid 12) := box27516_8_gram40_run0Rows.map Grid.ofRows
private theorem box27516_8_gram40_run0_eq : (box27516_8_gram38_right.bind (run row27516Orientation.signs 32 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769187419641719021808270974087408230612032106094706276918091403171902160609484938193706296b176914391409190317190)) = box27516_8_gram40_run0 := by decide +kernel

private def box27516_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram40_run0.bind (run row27516Orientation.signs 16 0x6120609496727691928182619231719021808270974087409230823086206120))).map Grid.toRows)
private def box27516_8_gram40_run32 : Option (Grid 12) := box27516_8_gram40_run32Rows.map Grid.ofRows
private theorem box27516_8_gram40_run32_eq : (box27516_8_gram40_run0.bind (run row27516Orientation.signs 16 0x6120609496727691928182619231719021808270974087409230823086206120)) = box27516_8_gram40_run32 := by decide +kernel

private theorem box27516_8_gram40_run : box27516_8_gram38_right.bind (run row27516Orientation.signs 48 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769187419641719021808270974087408230612032106094706276918091403171902160609484938193706296b176914391409190317190) = box27516_8_gram40_run32 :=
  run_from_eq row27516Orientation.signs 32 16 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769187419641719021808270974087408230612032106094706276918091403171902160609484938193706296b176914391409190317190 box27516_8_gram40_run0_eq (box27516_8_gram40_run32_eq)

def box27516_8_gram40 : Tree 12 := .close 48 0x61206094967276919281826192317190218082709740874092308230862061203210609470628691769187419641719021808270974087408230612032106094706276918091403171902160609484938193706296b176914391409190317190
private theorem box27516_8_gram40_checked : box27516_8_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram40_run (by decide +kernel)

def box27516_8_gram38 : Tree 12 := .split 3 0x86b9b8958593 1 9 (100210975341825) box27516_8_gram39 box27516_8_gram40
private theorem box27516_8_gram38_checked : box27516_8_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram38_run box27516_8_gram38_left_eq box27516_8_gram38_right_eq box27516_8_gram39_checked box27516_8_gram40_checked

def box27516_8_gram34 : Tree 12 := .split 11 0x60947062769187414031719460948193439196419031 5 9 (-94022806441472) box27516_8_gram35 box27516_8_gram38
private theorem box27516_8_gram34_checked : box27516_8_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram34_run box27516_8_gram34_left_eq box27516_8_gram34_right_eq box27516_8_gram35_checked box27516_8_gram38_checked

private def box27516_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram33_right.bind (run row27516Orientation.signs 13 0x60212160602121606120609440315210b09396b1439150919031))).map Grid.toRows)
private def box27516_8_gram41_run0 : Option (Grid 12) := box27516_8_gram41_run0Rows.map Grid.ofRows
private theorem box27516_8_gram41_run0_eq : (box27516_8_gram33_right.bind (run row27516Orientation.signs 13 0x60212160602121606120609440315210b09396b1439150919031)) = box27516_8_gram41_run0 := by decide +kernel

private theorem box27516_8_gram41_run : box27516_8_gram33_right.bind (run row27516Orientation.signs 13 0x60212160602121606120609440315210b09396b1439150919031) = box27516_8_gram41_run0 :=
  box27516_8_gram41_run0_eq

private def box27516_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram41_run0 0 0 5 9 (-94022806441472) false).map Grid.toRows)
private def box27516_8_gram41_left : Option (Grid 12) := box27516_8_gram41_leftRows.map Grid.ofRows
private theorem box27516_8_gram41_left_eq : splitChild? row27516Orientation.signs box27516_8_gram41_run0 0 0 5 9 (-94022806441472) false = box27516_8_gram41_left := by decide +kernel

private def box27516_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram41_run0 0 0 5 9 (-94022806441472) true).map Grid.toRows)
private def box27516_8_gram41_right : Option (Grid 12) := box27516_8_gram41_rightRows.map Grid.ofRows
private theorem box27516_8_gram41_right_eq : splitChild? row27516Orientation.signs box27516_8_gram41_run0 0 0 5 9 (-94022806441472) true = box27516_8_gram41_right := by decide +kernel

private def box27516_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram41_left.bind (run row27516Orientation.signs 16 0x312021b632b1b2612160b210b395b195b095b094b45354915391509160212160))).map Grid.toRows)
private def box27516_8_gram42_run0 : Option (Grid 12) := box27516_8_gram42_run0Rows.map Grid.ofRows
private theorem box27516_8_gram42_run0_eq : (box27516_8_gram41_left.bind (run row27516Orientation.signs 16 0x312021b632b1b2612160b210b395b195b095b094b45354915391509160212160)) = box27516_8_gram42_run0 := by decide +kernel

private theorem box27516_8_gram42_run : box27516_8_gram41_left.bind (run row27516Orientation.signs 16 0x312021b632b1b2612160b210b395b195b095b094b45354915391509160212160) = box27516_8_gram42_run0 :=
  box27516_8_gram42_run0_eq

def box27516_8_gram42 : Tree 12 := .close 16 0x312021b632b1b2612160b210b395b195b095b094b45354915391509160212160
private theorem box27516_8_gram42_checked : box27516_8_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram42_run (by decide +kernel)

private def box27516_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram41_right.bind (run row27516Orientation.signs 32 0xb952b26192615261923121606120321065b9609460212190962092b6b261923160212190321092b6b261923121909230321092b6b261219092b69230b2103210b095b261b0312160b19560212160))).map Grid.toRows)
private def box27516_8_gram43_run0 : Option (Grid 12) := box27516_8_gram43_run0Rows.map Grid.ofRows
private theorem box27516_8_gram43_run0_eq : (box27516_8_gram41_right.bind (run row27516Orientation.signs 32 0xb952b26192615261923121606120321065b9609460212190962092b6b261923160212190321092b6b261923121909230321092b6b261219092b69230b2103210b095b261b0312160b19560212160)) = box27516_8_gram43_run0 := by decide +kernel

private def box27516_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram43_run0.bind (run row27516Orientation.signs 7 0xb952b26192615261923121606120))).map Grid.toRows)
private def box27516_8_gram43_run32 : Option (Grid 12) := box27516_8_gram43_run32Rows.map Grid.ofRows
private theorem box27516_8_gram43_run32_eq : (box27516_8_gram43_run0.bind (run row27516Orientation.signs 7 0xb952b26192615261923121606120)) = box27516_8_gram43_run32 := by decide +kernel

private theorem box27516_8_gram43_run : box27516_8_gram41_right.bind (run row27516Orientation.signs 39 0xb952b26192615261923121606120321065b9609460212190962092b6b261923160212190321092b6b261923121909230321092b6b261219092b69230b2103210b095b261b0312160b19560212160) = box27516_8_gram43_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0xb952b26192615261923121606120321065b9609460212190962092b6b261923160212190321092b6b261923121909230321092b6b261219092b69230b2103210b095b261b0312160b19560212160 box27516_8_gram43_run0_eq (box27516_8_gram43_run32_eq)

def box27516_8_gram43 : Tree 12 := .close 39 0xb952b26192615261923121606120321065b9609460212190962092b6b261923160212190321092b6b261923121909230321092b6b261219092b69230b2103210b095b261b0312160b19560212160
private theorem box27516_8_gram43_checked : box27516_8_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram43_run (by decide +kernel)

def box27516_8_gram41 : Tree 12 := .split 13 0x60212160602121606120609440315210b09396b1439150919031 5 9 (-94022806441472) box27516_8_gram42 box27516_8_gram43
private theorem box27516_8_gram41_checked : box27516_8_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram41_run box27516_8_gram41_left_eq box27516_8_gram41_right_eq box27516_8_gram42_checked box27516_8_gram43_checked

def box27516_8_gram33 : Tree 12 := .split 0 0x0 1 9 (109929323610833) box27516_8_gram34 box27516_8_gram41
private theorem box27516_8_gram33_checked : box27516_8_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram33_run box27516_8_gram33_left_eq box27516_8_gram33_right_eq box27516_8_gram34_checked box27516_8_gram41_checked

private theorem box27516_8_gram44_run : box27516_8_gram32_right.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram32_right :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram32_right

private def box27516_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram32_right 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27516_8_gram44_left : Option (Grid 12) := box27516_8_gram44_leftRows.map Grid.ofRows
private theorem box27516_8_gram44_left_eq : splitChild? row27516Orientation.signs box27516_8_gram32_right 0 0 1 9 (109929323610833) false = box27516_8_gram44_left := by decide +kernel

private def box27516_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram32_right 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27516_8_gram44_right : Option (Grid 12) := box27516_8_gram44_rightRows.map Grid.ofRows
private theorem box27516_8_gram44_right_eq : splitChild? row27516Orientation.signs box27516_8_gram32_right 0 0 1 9 (109929323610833) true = box27516_8_gram44_right := by decide +kernel

private def box27516_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram44_left.bind (run row27516Orientation.signs 32 0x9750974075a885a787a5859370628541534187907590764075a86094965485937062769154918741534154907190609480917091509150314031719481935391439196419031))).map Grid.toRows)
private def box27516_8_gram45_run0 : Option (Grid 12) := box27516_8_gram45_run0Rows.map Grid.ofRows
private theorem box27516_8_gram45_run0_eq : (box27516_8_gram44_left.bind (run row27516Orientation.signs 32 0x9750974075a885a787a5859370628541534187907590764075a86094965485937062769154918741534154907190609480917091509150314031719481935391439196419031)) = box27516_8_gram45_run0 := by decide +kernel

private def box27516_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram45_run0.bind (run row27516Orientation.signs 3 0x9750974075a8))).map Grid.toRows)
private def box27516_8_gram45_run32 : Option (Grid 12) := box27516_8_gram45_run32Rows.map Grid.ofRows
private theorem box27516_8_gram45_run32_eq : (box27516_8_gram45_run0.bind (run row27516Orientation.signs 3 0x9750974075a8)) = box27516_8_gram45_run32 := by decide +kernel

private theorem box27516_8_gram45_run : box27516_8_gram44_left.bind (run row27516Orientation.signs 35 0x9750974075a885a787a5859370628541534187907590764075a86094965485937062769154918741534154907190609480917091509150314031719481935391439196419031) = box27516_8_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 3 0x9750974075a885a787a5859370628541534187907590764075a86094965485937062769154918741534154907190609480917091509150314031719481935391439196419031 box27516_8_gram45_run0_eq (box27516_8_gram45_run32_eq)

def box27516_8_gram45 : Tree 12 := .close 35 0x9750974075a885a787a5859370628541534187907590764075a86094965485937062769154918741534154907190609480917091509150314031719481935391439196419031
private theorem box27516_8_gram45_checked : box27516_8_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram45_run (by decide +kernel)

private def box27516_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram44_right.bind (run row27516Orientation.signs 8 0x7062764060944031819396b143919031))).map Grid.toRows)
private def box27516_8_gram46_run0 : Option (Grid 12) := box27516_8_gram46_run0Rows.map Grid.ofRows
private theorem box27516_8_gram46_run0_eq : (box27516_8_gram44_right.bind (run row27516Orientation.signs 8 0x7062764060944031819396b143919031)) = box27516_8_gram46_run0 := by decide +kernel

private theorem box27516_8_gram46_run : box27516_8_gram44_right.bind (run row27516Orientation.signs 8 0x7062764060944031819396b143919031) = box27516_8_gram46_run0 :=
  box27516_8_gram46_run0_eq

private def box27516_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram46_run0 0 0 5 9 (-73510871571935) false).map Grid.toRows)
private def box27516_8_gram46_left : Option (Grid 12) := box27516_8_gram46_leftRows.map Grid.ofRows
private theorem box27516_8_gram46_left_eq : splitChild? row27516Orientation.signs box27516_8_gram46_run0 0 0 5 9 (-73510871571935) false = box27516_8_gram46_left := by decide +kernel

private def box27516_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram46_run0 0 0 5 9 (-73510871571935) true).map Grid.toRows)
private def box27516_8_gram46_right : Option (Grid 12) := box27516_8_gram46_rightRows.map Grid.ofRows
private theorem box27516_8_gram46_right_eq : splitChild? row27516Orientation.signs box27516_8_gram46_run0 0 0 5 9 (-73510871571935) true = box27516_8_gram46_right := by decide +kernel

private theorem box27516_8_gram47_run : box27516_8_gram46_left.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram46_left :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram46_left

private def box27516_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram46_left 0 0 1 9 (119647671879840) false).map Grid.toRows)
private def box27516_8_gram47_left : Option (Grid 12) := box27516_8_gram47_leftRows.map Grid.ofRows
private theorem box27516_8_gram47_left_eq : splitChild? row27516Orientation.signs box27516_8_gram46_left 0 0 1 9 (119647671879840) false = box27516_8_gram47_left := by decide +kernel

private def box27516_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram46_left 0 0 1 9 (119647671879840) true).map Grid.toRows)
private def box27516_8_gram47_right : Option (Grid 12) := box27516_8_gram47_rightRows.map Grid.ofRows
private theorem box27516_8_gram47_right_eq : splitChild? row27516Orientation.signs box27516_8_gram46_left 0 0 1 9 (119647671879840) true = box27516_8_gram47_right := by decide +kernel

private def box27516_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram47_left.bind (run row27516Orientation.signs 8 0x61206094964140316120609443919031))).map Grid.toRows)
private def box27516_8_gram48_run0 : Option (Grid 12) := box27516_8_gram48_run0Rows.map Grid.ofRows
private theorem box27516_8_gram48_run0_eq : (box27516_8_gram47_left.bind (run row27516Orientation.signs 8 0x61206094964140316120609443919031)) = box27516_8_gram48_run0 := by decide +kernel

private theorem box27516_8_gram48_run : box27516_8_gram47_left.bind (run row27516Orientation.signs 8 0x61206094964140316120609443919031) = box27516_8_gram48_run0 :=
  box27516_8_gram48_run0_eq

def box27516_8_gram48 : Tree 12 := .close 8 0x61206094964140316120609443919031
private theorem box27516_8_gram48_checked : box27516_8_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram48_run (by decide +kernel)

private def box27516_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram47_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391))).map Grid.toRows)
private def box27516_8_gram49_run0 : Option (Grid 12) := box27516_8_gram49_run0Rows.map Grid.ofRows
private theorem box27516_8_gram49_run0_eq : (box27516_8_gram47_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391)) = box27516_8_gram49_run0 := by decide +kernel

private theorem box27516_8_gram49_run : box27516_8_gram47_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391) = box27516_8_gram49_run0 :=
  box27516_8_gram49_run0_eq

def box27516_8_gram49 : Tree 12 := .close 8 0x61206094964140316120609496b14391
private theorem box27516_8_gram49_checked : box27516_8_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram49_run (by decide +kernel)

def box27516_8_gram47 : Tree 12 := .split 0 0x0 1 9 (119647671879840) box27516_8_gram48 box27516_8_gram49
private theorem box27516_8_gram47_checked : box27516_8_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram47_run box27516_8_gram47_left_eq box27516_8_gram47_right_eq box27516_8_gram48_checked box27516_8_gram49_checked

private theorem box27516_8_gram50_run : box27516_8_gram46_right.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram46_right :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram46_right

private def box27516_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram46_right 0 0 1 9 (119647671879840) false).map Grid.toRows)
private def box27516_8_gram50_left : Option (Grid 12) := box27516_8_gram50_leftRows.map Grid.ofRows
private theorem box27516_8_gram50_left_eq : splitChild? row27516Orientation.signs box27516_8_gram46_right 0 0 1 9 (119647671879840) false = box27516_8_gram50_left := by decide +kernel

private def box27516_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram46_right 0 0 1 9 (119647671879840) true).map Grid.toRows)
private def box27516_8_gram50_right : Option (Grid 12) := box27516_8_gram50_rightRows.map Grid.ofRows
private theorem box27516_8_gram50_right_eq : splitChild? row27516Orientation.signs box27516_8_gram46_right 0 0 1 9 (119647671879840) true = box27516_8_gram50_right := by decide +kernel

private def box27516_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram50_left.bind (run row27516Orientation.signs 14 0x80a7a097a095a9858593a08370627691539180915091874190317190))).map Grid.toRows)
private def box27516_8_gram51_run0 : Option (Grid 12) := box27516_8_gram51_run0Rows.map Grid.ofRows
private theorem box27516_8_gram51_run0_eq : (box27516_8_gram50_left.bind (run row27516Orientation.signs 14 0x80a7a097a095a9858593a08370627691539180915091874190317190)) = box27516_8_gram51_run0 := by decide +kernel

private theorem box27516_8_gram51_run : box27516_8_gram50_left.bind (run row27516Orientation.signs 14 0x80a7a097a095a9858593a08370627691539180915091874190317190) = box27516_8_gram51_run0 :=
  box27516_8_gram51_run0_eq

def box27516_8_gram51 : Tree 12 := .close 14 0x80a7a097a095a9858593a08370627691539180915091874190317190
private theorem box27516_8_gram51_checked : box27516_8_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram51_run (by decide +kernel)

private def box27516_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram50_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391))).map Grid.toRows)
private def box27516_8_gram52_run0 : Option (Grid 12) := box27516_8_gram52_run0Rows.map Grid.ofRows
private theorem box27516_8_gram52_run0_eq : (box27516_8_gram50_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391)) = box27516_8_gram52_run0 := by decide +kernel

private theorem box27516_8_gram52_run : box27516_8_gram50_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391) = box27516_8_gram52_run0 :=
  box27516_8_gram52_run0_eq

def box27516_8_gram52 : Tree 12 := .close 8 0x61206094964140316120609496b14391
private theorem box27516_8_gram52_checked : box27516_8_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram52_run (by decide +kernel)

def box27516_8_gram50 : Tree 12 := .split 0 0x0 1 9 (119647671879840) box27516_8_gram51 box27516_8_gram52
private theorem box27516_8_gram50_checked : box27516_8_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram50_run box27516_8_gram50_left_eq box27516_8_gram50_right_eq box27516_8_gram51_checked box27516_8_gram52_checked

def box27516_8_gram46 : Tree 12 := .split 8 0x7062764060944031819396b143919031 5 9 (-73510871571935) box27516_8_gram47 box27516_8_gram50
private theorem box27516_8_gram46_checked : box27516_8_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram46_run box27516_8_gram46_left_eq box27516_8_gram46_right_eq box27516_8_gram47_checked box27516_8_gram50_checked

def box27516_8_gram44 : Tree 12 := .split 0 0x0 1 9 (109929323610833) box27516_8_gram45 box27516_8_gram46
private theorem box27516_8_gram44_checked : box27516_8_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram44_run box27516_8_gram44_left_eq box27516_8_gram44_right_eq box27516_8_gram45_checked box27516_8_gram46_checked

def box27516_8_gram32 : Tree 12 := .split 0 0x0 5 9 (-83766839006703) box27516_8_gram33 box27516_8_gram44
private theorem box27516_8_gram32_checked : box27516_8_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram32_run box27516_8_gram32_left_eq box27516_8_gram32_right_eq box27516_8_gram33_checked box27516_8_gram44_checked

def box27516_8_gram22 : Tree 12 := .split 0 0x0 1 9 (90492627072818) box27516_8_gram23 box27516_8_gram32
private theorem box27516_8_gram22_checked : box27516_8_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram22_run box27516_8_gram22_left_eq box27516_8_gram22_right_eq box27516_8_gram23_checked box27516_8_gram32_checked

private theorem box27516_8_gram53_run : box27516_8_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram21_right

private def box27516_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram21_right 0 0 1 9 (90492627072818) false).map Grid.toRows)
private def box27516_8_gram53_left : Option (Grid 12) := box27516_8_gram53_leftRows.map Grid.ofRows
private theorem box27516_8_gram53_left_eq : splitChild? row27516Orientation.signs box27516_8_gram21_right 0 0 1 9 (90492627072818) false = box27516_8_gram53_left := by decide +kernel

private def box27516_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram21_right 0 0 1 9 (90492627072818) true).map Grid.toRows)
private def box27516_8_gram53_right : Option (Grid 12) := box27516_8_gram53_rightRows.map Grid.ofRows
private theorem box27516_8_gram53_right_eq : splitChild? row27516Orientation.signs box27516_8_gram21_right 0 0 1 9 (90492627072818) true = box27516_8_gram53_right := by decide +kernel

private def box27516_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram53_left.bind (run row27516Orientation.signs 11 0x65909560965065109053506160516094659150919641))).map Grid.toRows)
private def box27516_8_gram54_run0 : Option (Grid 12) := box27516_8_gram54_run0Rows.map Grid.ofRows
private theorem box27516_8_gram54_run0_eq : (box27516_8_gram53_left.bind (run row27516Orientation.signs 11 0x65909560965065109053506160516094659150919641)) = box27516_8_gram54_run0 := by decide +kernel

private theorem box27516_8_gram54_run : box27516_8_gram53_left.bind (run row27516Orientation.signs 11 0x65909560965065109053506160516094659150919641) = box27516_8_gram54_run0 :=
  box27516_8_gram54_run0_eq

def box27516_8_gram54 : Tree 12 := .close 11 0x65909560965065109053506160516094659150919641
private theorem box27516_8_gram54_checked : box27516_8_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram54_run (by decide +kernel)

private def box27516_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram53_right.bind (run row27516Orientation.signs 7 0x8091874173414031819343919031))).map Grid.toRows)
private def box27516_8_gram55_run0 : Option (Grid 12) := box27516_8_gram55_run0Rows.map Grid.ofRows
private theorem box27516_8_gram55_run0_eq : (box27516_8_gram53_right.bind (run row27516Orientation.signs 7 0x8091874173414031819343919031)) = box27516_8_gram55_run0 := by decide +kernel

private theorem box27516_8_gram55_run : box27516_8_gram53_right.bind (run row27516Orientation.signs 7 0x8091874173414031819343919031) = box27516_8_gram55_run0 :=
  box27516_8_gram55_run0_eq

private def box27516_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram55_run0 0 0 5 9 (-42742969267629) false).map Grid.toRows)
private def box27516_8_gram55_left : Option (Grid 12) := box27516_8_gram55_leftRows.map Grid.ofRows
private theorem box27516_8_gram55_left_eq : splitChild? row27516Orientation.signs box27516_8_gram55_run0 0 0 5 9 (-42742969267629) false = box27516_8_gram55_left := by decide +kernel

private def box27516_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram55_run0 0 0 5 9 (-42742969267629) true).map Grid.toRows)
private def box27516_8_gram55_right : Option (Grid 12) := box27516_8_gram55_rightRows.map Grid.ofRows
private theorem box27516_8_gram55_right_eq : splitChild? row27516Orientation.signs box27516_8_gram55_run0 0 0 5 9 (-42742969267629) true = box27516_8_gram55_right := by decide +kernel

private theorem box27516_8_gram56_run : box27516_8_gram55_left.bind (run row27516Orientation.signs 0 0x0) = box27516_8_gram55_left :=
  run_from_zero row27516Orientation.signs 0 box27516_8_gram55_left

private def box27516_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram55_left 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27516_8_gram56_left : Option (Grid 12) := box27516_8_gram56_leftRows.map Grid.ofRows
private theorem box27516_8_gram56_left_eq : splitChild? row27516Orientation.signs box27516_8_gram55_left 0 0 1 9 (109929323610833) false = box27516_8_gram56_left := by decide +kernel

private def box27516_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_8_gram55_left 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27516_8_gram56_right : Option (Grid 12) := box27516_8_gram56_rightRows.map Grid.ofRows
private theorem box27516_8_gram56_right_eq : splitChild? row27516Orientation.signs box27516_8_gram55_left 0 0 1 9 (109929323610833) true = box27516_8_gram56_right := by decide +kernel

private def box27516_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram56_left.bind (run row27516Orientation.signs 23 0x975075a885a787a58593706276918741754153415490719071946094819370627691549143916091509196419031))).map Grid.toRows)
private def box27516_8_gram57_run0 : Option (Grid 12) := box27516_8_gram57_run0Rows.map Grid.ofRows
private theorem box27516_8_gram57_run0_eq : (box27516_8_gram56_left.bind (run row27516Orientation.signs 23 0x975075a885a787a58593706276918741754153415490719071946094819370627691549143916091509196419031)) = box27516_8_gram57_run0 := by decide +kernel

private theorem box27516_8_gram57_run : box27516_8_gram56_left.bind (run row27516Orientation.signs 23 0x975075a885a787a58593706276918741754153415490719071946094819370627691549143916091509196419031) = box27516_8_gram57_run0 :=
  box27516_8_gram57_run0_eq

def box27516_8_gram57 : Tree 12 := .close 23 0x975075a885a787a58593706276918741754153415490719071946094819370627691549143916091509196419031
private theorem box27516_8_gram57_checked : box27516_8_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_8_gram57_run (by decide +kernel)

private def box27516_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram56_right.bind (run row27516Orientation.signs 32 0x5074706254617651654160217590719097509740612075a885a787a56094859370629641854153418790759021607640612075a860949654859370625491809187418541403154907190764060948493819396b154914391509140919031))).map Grid.toRows)
private def box27516_8_gram58_run0 : Option (Grid 12) := box27516_8_gram58_run0Rows.map Grid.ofRows
private theorem box27516_8_gram58_run0_eq : (box27516_8_gram56_right.bind (run row27516Orientation.signs 32 0x5074706254617651654160217590719097509740612075a885a787a56094859370629641854153418790759021607640612075a860949654859370625491809187418541403154907190764060948493819396b154914391509140919031)) = box27516_8_gram58_run0 := by decide +kernel

private def box27516_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram58_run0.bind (run row27516Orientation.signs 15 0x5074706254617651654160217590719097509740612075a885a787a56094))).map Grid.toRows)
private def box27516_8_gram58_run32 : Option (Grid 12) := box27516_8_gram58_run32Rows.map Grid.ofRows
private theorem box27516_8_gram58_run32_eq : (box27516_8_gram58_run0.bind (run row27516Orientation.signs 15 0x5074706254617651654160217590719097509740612075a885a787a56094)) = box27516_8_gram58_run32 := by decide +kernel

private theorem box27516_8_gram58_run : box27516_8_gram56_right.bind (run row27516Orientation.signs 47 0x5074706254617651654160217590719097509740612075a885a787a56094859370629641854153418790759021607640612075a860949654859370625491809187418541403154907190764060948493819396b154914391509140919031) = box27516_8_gram58_run32 :=
  run_from_eq row27516Orientation.signs 32 15 0x5074706254617651654160217590719097509740612075a885a787a56094859370629641854153418790759021607640612075a860949654859370625491809187418541403154907190764060948493819396b154914391509140919031 box27516_8_gram58_run0_eq (box27516_8_gram58_run32_eq)

def box27516_8_gram58 : Tree 12 := .close 47 0x5074706254617651654160217590719097509740612075a885a787a56094859370629641854153418790759021607640612075a860949654859370625491809187418541403154907190764060948493819396b154914391509140919031
private theorem box27516_8_gram58_checked : box27516_8_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram58_run (by decide +kernel)

def box27516_8_gram56 : Tree 12 := .split 0 0x0 1 9 (109929323610833) box27516_8_gram57 box27516_8_gram58
private theorem box27516_8_gram56_checked : box27516_8_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram56_run box27516_8_gram56_left_eq box27516_8_gram56_right_eq box27516_8_gram57_checked box27516_8_gram58_checked

private def box27516_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram55_right.bind (run row27516Orientation.signs 32 0x87307398809787a5739585935341759075a887a585937062546153417590549076406120609470625061764096b46094968186b9b495965486b15491549085b953b9b895b19585935091))).map Grid.toRows)
private def box27516_8_gram59_run0 : Option (Grid 12) := box27516_8_gram59_run0Rows.map Grid.ofRows
private theorem box27516_8_gram59_run0_eq : (box27516_8_gram55_right.bind (run row27516Orientation.signs 32 0x87307398809787a5739585935341759075a887a585937062546153417590549076406120609470625061764096b46094968186b9b495965486b15491549085b953b9b895b19585935091)) = box27516_8_gram59_run0 := by decide +kernel

private def box27516_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_8_gram59_run0.bind (run row27516Orientation.signs 5 0x87307398809787a57395))).map Grid.toRows)
private def box27516_8_gram59_run32 : Option (Grid 12) := box27516_8_gram59_run32Rows.map Grid.ofRows
private theorem box27516_8_gram59_run32_eq : (box27516_8_gram59_run0.bind (run row27516Orientation.signs 5 0x87307398809787a57395)) = box27516_8_gram59_run32 := by decide +kernel

private theorem box27516_8_gram59_run : box27516_8_gram55_right.bind (run row27516Orientation.signs 37 0x87307398809787a5739585935341759075a887a585937062546153417590549076406120609470625061764096b46094968186b9b495965486b15491549085b953b9b895b19585935091) = box27516_8_gram59_run32 :=
  run_from_eq row27516Orientation.signs 32 5 0x87307398809787a5739585935341759075a887a585937062546153417590549076406120609470625061764096b46094968186b9b495965486b15491549085b953b9b895b19585935091 box27516_8_gram59_run0_eq (box27516_8_gram59_run32_eq)

def box27516_8_gram59 : Tree 12 := .close 37 0x87307398809787a5739585935341759075a887a585937062546153417590549076406120609470625061764096b46094968186b9b495965486b15491549085b953b9b895b19585935091
private theorem box27516_8_gram59_checked : box27516_8_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_8_gram59_run (by decide +kernel)

def box27516_8_gram55 : Tree 12 := .split 7 0x8091874173414031819343919031 5 9 (-42742969267629) box27516_8_gram56 box27516_8_gram59
private theorem box27516_8_gram55_checked : box27516_8_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram55_run box27516_8_gram55_left_eq box27516_8_gram55_right_eq box27516_8_gram56_checked box27516_8_gram59_checked

def box27516_8_gram53 : Tree 12 := .split 0 0x0 1 9 (90492627072818) box27516_8_gram54 box27516_8_gram55
private theorem box27516_8_gram53_checked : box27516_8_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_8_gram53_run box27516_8_gram53_left_eq box27516_8_gram53_right_eq box27516_8_gram54_checked box27516_8_gram55_checked

def box27516_8_gram21 : Tree 12 := .split 1 0x7194 5 9 (-63254904137166) box27516_8_gram22 box27516_8_gram53
theorem box27516_8_gram21_checked : box27516_8_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_8_gram21_run box27516_8_gram21_left_eq box27516_8_gram21_right_eq box27516_8_gram22_checked box27516_8_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
