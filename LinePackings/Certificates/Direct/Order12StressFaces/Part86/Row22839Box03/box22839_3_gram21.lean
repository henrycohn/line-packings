module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.Bounds

/-! # Gram checks for row 22839 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_3_gram21_run : box22839_3_gram20_left.bind (run row22839Orientation.signs 0 0x0) = box22839_3_gram20_left :=
  run_from_zero row22839Orientation.signs 0 box22839_3_gram20_left

private def box22839_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram20_left 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box22839_3_gram21_left : Option (Grid 12) := box22839_3_gram21_leftRows.map Grid.ofRows
private theorem box22839_3_gram21_left_eq : splitChild? row22839Orientation.signs box22839_3_gram20_left 0 0 0 5 (162140989275806) false = box22839_3_gram21_left := by decide +kernel

private def box22839_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram20_left 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box22839_3_gram21_right : Option (Grid 12) := box22839_3_gram21_rightRows.map Grid.ofRows
private theorem box22839_3_gram21_right_eq : splitChild? row22839Orientation.signs box22839_3_gram20_left 0 0 0 5 (162140989275806) true = box22839_3_gram21_right := by decide +kernel

private def box22839_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram21_left.bind (run row22839Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22839_3_gram22_run0 : Option (Grid 12) := box22839_3_gram22_run0Rows.map Grid.ofRows
private theorem box22839_3_gram22_run0_eq : (box22839_3_gram21_left.bind (run row22839Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150)) = box22839_3_gram22_run0 := by decide +kernel

private theorem box22839_3_gram22_run : box22839_3_gram21_left.bind (run row22839Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150) = box22839_3_gram22_run0 :=
  box22839_3_gram22_run0_eq

def box22839_3_gram22 : Tree 12 := .close 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box22839_3_gram22_checked : box22839_3_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram22_run (by decide +kernel)

private def box22839_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram21_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_3_gram23_run0 : Option (Grid 12) := box22839_3_gram23_run0Rows.map Grid.ofRows
private theorem box22839_3_gram23_run0_eq : (box22839_3_gram21_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_3_gram23_run0 := by decide +kernel

private theorem box22839_3_gram23_run : box22839_3_gram21_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_3_gram23_run0 :=
  box22839_3_gram23_run0_eq

private def box22839_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram23_run0 0 0 4 5 (136349961869815) false).map Grid.toRows)
private def box22839_3_gram23_left : Option (Grid 12) := box22839_3_gram23_leftRows.map Grid.ofRows
private theorem box22839_3_gram23_left_eq : splitChild? row22839Orientation.signs box22839_3_gram23_run0 0 0 4 5 (136349961869815) false = box22839_3_gram23_left := by decide +kernel

private def box22839_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram23_run0 0 0 4 5 (136349961869815) true).map Grid.toRows)
private def box22839_3_gram23_right : Option (Grid 12) := box22839_3_gram23_rightRows.map Grid.ofRows
private theorem box22839_3_gram23_right_eq : splitChild? row22839Orientation.signs box22839_3_gram23_run0 0 0 4 5 (136349961869815) true = box22839_3_gram23_right := by decide +kernel

private def box22839_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram23_left.bind (run row22839Orientation.signs 4 0xb396635295416540))).map Grid.toRows)
private def box22839_3_gram24_run0 : Option (Grid 12) := box22839_3_gram24_run0Rows.map Grid.ofRows
private theorem box22839_3_gram24_run0_eq : (box22839_3_gram23_left.bind (run row22839Orientation.signs 4 0xb396635295416540)) = box22839_3_gram24_run0 := by decide +kernel

private theorem box22839_3_gram24_run : box22839_3_gram23_left.bind (run row22839Orientation.signs 4 0xb396635295416540) = box22839_3_gram24_run0 :=
  box22839_3_gram24_run0_eq

private def box22839_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram24_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22839_3_gram24_left : Option (Grid 12) := box22839_3_gram24_leftRows.map Grid.ofRows
private theorem box22839_3_gram24_left_eq : splitChild? row22839Orientation.signs box22839_3_gram24_run0 0 0 0 5 (183703308021025) false = box22839_3_gram24_left := by decide +kernel

private def box22839_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram24_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22839_3_gram24_right : Option (Grid 12) := box22839_3_gram24_rightRows.map Grid.ofRows
private theorem box22839_3_gram24_right_eq : splitChild? row22839Orientation.signs box22839_3_gram24_run0 0 0 0 5 (183703308021025) true = box22839_3_gram24_right := by decide +kernel

private def box22839_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram24_left.bind (run row22839Orientation.signs 28 0x84b5b4858475b8a48574854184bab8958475b890b960b460b054b062b460b265b054b0626540b26598536490954065406052405185315310))).map Grid.toRows)
private def box22839_3_gram25_run0 : Option (Grid 12) := box22839_3_gram25_run0Rows.map Grid.ofRows
private theorem box22839_3_gram25_run0_eq : (box22839_3_gram24_left.bind (run row22839Orientation.signs 28 0x84b5b4858475b8a48574854184bab8958475b890b960b460b054b062b460b265b054b0626540b26598536490954065406052405185315310)) = box22839_3_gram25_run0 := by decide +kernel

private theorem box22839_3_gram25_run : box22839_3_gram24_left.bind (run row22839Orientation.signs 28 0x84b5b4858475b8a48574854184bab8958475b890b960b460b054b062b460b265b054b0626540b26598536490954065406052405185315310) = box22839_3_gram25_run0 :=
  box22839_3_gram25_run0_eq

def box22839_3_gram25 : Tree 12 := .close 28 0x84b5b4858475b8a48574854184bab8958475b890b960b460b054b062b460b265b054b0626540b26598536490954065406052405185315310
private theorem box22839_3_gram25_checked : box22839_3_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram25_run (by decide +kernel)

private def box22839_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram24_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_3_gram26_run0 : Option (Grid 12) := box22839_3_gram26_run0Rows.map Grid.ofRows
private theorem box22839_3_gram26_run0_eq : (box22839_3_gram24_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_3_gram26_run0 := by decide +kernel

private theorem box22839_3_gram26_run : box22839_3_gram24_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_3_gram26_run0 :=
  box22839_3_gram26_run0_eq

private def box22839_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram26_run0 0 0 4 5 (124864017720410) false).map Grid.toRows)
private def box22839_3_gram26_left : Option (Grid 12) := box22839_3_gram26_leftRows.map Grid.ofRows
private theorem box22839_3_gram26_left_eq : splitChild? row22839Orientation.signs box22839_3_gram26_run0 0 0 4 5 (124864017720410) false = box22839_3_gram26_left := by decide +kernel

private def box22839_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram26_run0 0 0 4 5 (124864017720410) true).map Grid.toRows)
private def box22839_3_gram26_right : Option (Grid 12) := box22839_3_gram26_rightRows.map Grid.ofRows
private theorem box22839_3_gram26_right_eq : splitChild? row22839Orientation.signs box22839_3_gram26_run0 0 0 4 5 (124864017720410) true = box22839_3_gram26_right := by decide +kernel

private def box22839_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram26_left.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_3_gram27_run0 : Option (Grid 12) := box22839_3_gram27_run0Rows.map Grid.ofRows
private theorem box22839_3_gram27_run0_eq : (box22839_3_gram26_left.bind (run row22839Orientation.signs 1 0x4051)) = box22839_3_gram27_run0 := by decide +kernel

private theorem box22839_3_gram27_run : box22839_3_gram26_left.bind (run row22839Orientation.signs 1 0x4051) = box22839_3_gram27_run0 :=
  box22839_3_gram27_run0_eq

private def box22839_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram27_run0 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box22839_3_gram27_left : Option (Grid 12) := box22839_3_gram27_leftRows.map Grid.ofRows
private theorem box22839_3_gram27_left_eq : splitChild? row22839Orientation.signs box22839_3_gram27_run0 0 0 0 5 (194484467393635) false = box22839_3_gram27_left := by decide +kernel

private def box22839_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram27_run0 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box22839_3_gram27_right : Option (Grid 12) := box22839_3_gram27_rightRows.map Grid.ofRows
private theorem box22839_3_gram27_right_eq : splitChild? row22839Orientation.signs box22839_3_gram27_run0 0 0 0 5 (194484467393635) true = box22839_3_gram27_right := by decide +kernel

private def box22839_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram27_left.bind (run row22839Orientation.signs 32 0x843242818251854184bab895b960b460b0549853b0626052853282716490b46065408475b2654253b06260526490954065403210b265b0546052435140518531215065405310))).map Grid.toRows)
private def box22839_3_gram28_run0 : Option (Grid 12) := box22839_3_gram28_run0Rows.map Grid.ofRows
private theorem box22839_3_gram28_run0_eq : (box22839_3_gram27_left.bind (run row22839Orientation.signs 32 0x843242818251854184bab895b960b460b0549853b0626052853282716490b46065408475b2654253b06260526490954065403210b265b0546052435140518531215065405310)) = box22839_3_gram28_run0 := by decide +kernel

private def box22839_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram28_run0.bind (run row22839Orientation.signs 3 0x843242818251))).map Grid.toRows)
private def box22839_3_gram28_run32 : Option (Grid 12) := box22839_3_gram28_run32Rows.map Grid.ofRows
private theorem box22839_3_gram28_run32_eq : (box22839_3_gram28_run0.bind (run row22839Orientation.signs 3 0x843242818251)) = box22839_3_gram28_run32 := by decide +kernel

private theorem box22839_3_gram28_run : box22839_3_gram27_left.bind (run row22839Orientation.signs 35 0x843242818251854184bab895b960b460b0549853b0626052853282716490b46065408475b2654253b06260526490954065403210b265b0546052435140518531215065405310) = box22839_3_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x843242818251854184bab895b960b460b0549853b0626052853282716490b46065408475b2654253b06260526490954065403210b265b0546052435140518531215065405310 box22839_3_gram28_run0_eq (box22839_3_gram28_run32_eq)

def box22839_3_gram28 : Tree 12 := .close 35 0x843242818251854184bab895b960b460b0549853b0626052853282716490b46065408475b2654253b06260526490954065403210b265b0546052435140518531215065405310
private theorem box22839_3_gram28_checked : box22839_3_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram28_run (by decide +kernel)

private def box22839_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram27_right.bind (run row22839Orientation.signs 6 0x215380328271325021505310))).map Grid.toRows)
private def box22839_3_gram29_run0 : Option (Grid 12) := box22839_3_gram29_run0Rows.map Grid.ofRows
private theorem box22839_3_gram29_run0_eq : (box22839_3_gram27_right.bind (run row22839Orientation.signs 6 0x215380328271325021505310)) = box22839_3_gram29_run0 := by decide +kernel

private theorem box22839_3_gram29_run : box22839_3_gram27_right.bind (run row22839Orientation.signs 6 0x215380328271325021505310) = box22839_3_gram29_run0 :=
  box22839_3_gram29_run0_eq

private def box22839_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram29_run0 0 0 4 5 (119121045645707) false).map Grid.toRows)
private def box22839_3_gram29_left : Option (Grid 12) := box22839_3_gram29_leftRows.map Grid.ofRows
private theorem box22839_3_gram29_left_eq : splitChild? row22839Orientation.signs box22839_3_gram29_run0 0 0 4 5 (119121045645707) false = box22839_3_gram29_left := by decide +kernel

private def box22839_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram29_run0 0 0 4 5 (119121045645707) true).map Grid.toRows)
private def box22839_3_gram29_right : Option (Grid 12) := box22839_3_gram29_rightRows.map Grid.ofRows
private theorem box22839_3_gram29_right_eq : splitChild? row22839Orientation.signs box22839_3_gram29_run0 0 0 4 5 (119121045645707) true = box22839_3_gram29_right := by decide +kernel

private def box22839_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram29_left.bind (run row22839Orientation.signs 32 0x84bab895b8a4b960b460b095b054b0436052b46065408430b043605280216490b4609853b0438532843282719541b3547154b0544253914390434351405195406540))).map Grid.toRows)
private def box22839_3_gram30_run0 : Option (Grid 12) := box22839_3_gram30_run0Rows.map Grid.ofRows
private theorem box22839_3_gram30_run0_eq : (box22839_3_gram29_left.bind (run row22839Orientation.signs 32 0x84bab895b8a4b960b460b095b054b0436052b46065408430b043605280216490b4609853b0438532843282719541b3547154b0544253914390434351405195406540)) = box22839_3_gram30_run0 := by decide +kernel

private def box22839_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram30_run0.bind (run row22839Orientation.signs 1 0x84ba))).map Grid.toRows)
private def box22839_3_gram30_run32 : Option (Grid 12) := box22839_3_gram30_run32Rows.map Grid.ofRows
private theorem box22839_3_gram30_run32_eq : (box22839_3_gram30_run0.bind (run row22839Orientation.signs 1 0x84ba)) = box22839_3_gram30_run32 := by decide +kernel

private theorem box22839_3_gram30_run : box22839_3_gram29_left.bind (run row22839Orientation.signs 33 0x84bab895b8a4b960b460b095b054b0436052b46065408430b043605280216490b4609853b0438532843282719541b3547154b0544253914390434351405195406540) = box22839_3_gram30_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x84bab895b8a4b960b460b095b054b0436052b46065408430b043605280216490b4609853b0438532843282719541b3547154b0544253914390434351405195406540 box22839_3_gram30_run0_eq (box22839_3_gram30_run32_eq)

def box22839_3_gram30 : Tree 12 := .close 33 0x84bab895b8a4b960b460b095b054b0436052b46065408430b043605280216490b4609853b0438532843282719541b3547154b0544253914390434351405195406540
private theorem box22839_3_gram30_checked : box22839_3_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram30_run (by decide +kernel)

private def box22839_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram29_right.bind (run row22839Orientation.signs 18 0x84bab8959853853284328271b960b4603240b095b0544253b043b3547154435140519540))).map Grid.toRows)
private def box22839_3_gram31_run0 : Option (Grid 12) := box22839_3_gram31_run0Rows.map Grid.ofRows
private theorem box22839_3_gram31_run0_eq : (box22839_3_gram29_right.bind (run row22839Orientation.signs 18 0x84bab8959853853284328271b960b4603240b095b0544253b043b3547154435140519540)) = box22839_3_gram31_run0 := by decide +kernel

private theorem box22839_3_gram31_run : box22839_3_gram29_right.bind (run row22839Orientation.signs 18 0x84bab8959853853284328271b960b4603240b095b0544253b043b3547154435140519540) = box22839_3_gram31_run0 :=
  box22839_3_gram31_run0_eq

def box22839_3_gram31 : Tree 12 := .close 18 0x84bab8959853853284328271b960b4603240b095b0544253b043b3547154435140519540
private theorem box22839_3_gram31_checked : box22839_3_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram31_run (by decide +kernel)

def box22839_3_gram29 : Tree 12 := .split 6 0x215380328271325021505310 4 5 (119121045645707) box22839_3_gram30 box22839_3_gram31
private theorem box22839_3_gram29_checked : box22839_3_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram29_run box22839_3_gram29_left_eq box22839_3_gram29_right_eq box22839_3_gram30_checked box22839_3_gram31_checked

def box22839_3_gram27 : Tree 12 := .split 1 0x4051 0 5 (194484467393635) box22839_3_gram28 box22839_3_gram29
private theorem box22839_3_gram27_checked : box22839_3_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram27_run box22839_3_gram27_left_eq box22839_3_gram27_right_eq box22839_3_gram28_checked box22839_3_gram29_checked

private def box22839_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram26_right.bind (run row22839Orientation.signs 4 0x9541a15491434351))).map Grid.toRows)
private def box22839_3_gram32_run0 : Option (Grid 12) := box22839_3_gram32_run0Rows.map Grid.ofRows
private theorem box22839_3_gram32_run0_eq : (box22839_3_gram26_right.bind (run row22839Orientation.signs 4 0x9541a15491434351)) = box22839_3_gram32_run0 := by decide +kernel

private theorem box22839_3_gram32_run : box22839_3_gram26_right.bind (run row22839Orientation.signs 4 0x9541a15491434351) = box22839_3_gram32_run0 :=
  box22839_3_gram32_run0_eq

private def box22839_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram32_run0 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box22839_3_gram32_left : Option (Grid 12) := box22839_3_gram32_leftRows.map Grid.ofRows
private theorem box22839_3_gram32_left_eq : splitChild? row22839Orientation.signs box22839_3_gram32_run0 0 0 0 5 (194484467393635) false = box22839_3_gram32_left := by decide +kernel

private def box22839_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram32_run0 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box22839_3_gram32_right : Option (Grid 12) := box22839_3_gram32_rightRows.map Grid.ofRows
private theorem box22839_3_gram32_right_eq : splitChild? row22839Orientation.signs box22839_3_gram32_run0 0 0 0 5 (194484467393635) true = box22839_3_gram32_right := by decide +kernel

private def box22839_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram32_left.bind (run row22839Orientation.signs 32 0xa38585a4a354845185a9a5b6a6b5a540a5b6a054a083a590a64065408430a398a08398538532a0418021649095403210a398a354904360528271435180514051853121505310))).map Grid.toRows)
private def box22839_3_gram33_run0 : Option (Grid 12) := box22839_3_gram33_run0Rows.map Grid.ofRows
private theorem box22839_3_gram33_run0_eq : (box22839_3_gram32_left.bind (run row22839Orientation.signs 32 0xa38585a4a354845185a9a5b6a6b5a540a5b6a054a083a590a64065408430a398a08398538532a0418021649095403210a398a354904360528271435180514051853121505310)) = box22839_3_gram33_run0 := by decide +kernel

private def box22839_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram33_run0.bind (run row22839Orientation.signs 3 0xa38585a4a354))).map Grid.toRows)
private def box22839_3_gram33_run32 : Option (Grid 12) := box22839_3_gram33_run32Rows.map Grid.ofRows
private theorem box22839_3_gram33_run32_eq : (box22839_3_gram33_run0.bind (run row22839Orientation.signs 3 0xa38585a4a354)) = box22839_3_gram33_run32 := by decide +kernel

private theorem box22839_3_gram33_run : box22839_3_gram32_left.bind (run row22839Orientation.signs 35 0xa38585a4a354845185a9a5b6a6b5a540a5b6a054a083a590a64065408430a398a08398538532a0418021649095403210a398a354904360528271435180514051853121505310) = box22839_3_gram33_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0xa38585a4a354845185a9a5b6a6b5a540a5b6a054a083a590a64065408430a398a08398538532a0418021649095403210a398a354904360528271435180514051853121505310 box22839_3_gram33_run0_eq (box22839_3_gram33_run32_eq)

def box22839_3_gram33 : Tree 12 := .close 35 0xa38585a4a354845185a9a5b6a6b5a540a5b6a054a083a590a64065408430a398a08398538532a0418021649095403210a398a354904360528271435180514051853121505310
private theorem box22839_3_gram33_checked : box22839_3_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram33_run (by decide +kernel)

private def box22839_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram32_right.bind (run row22839Orientation.signs 32 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590a640634084303210a3986593a08398532153635285328271a041802164903210a398a35465938093985321539543904363528271435140513250215065405310))).map Grid.toRows)
private def box22839_3_gram34_run0 : Option (Grid 12) := box22839_3_gram34_run0Rows.map Grid.ofRows
private theorem box22839_3_gram34_run0_eq : (box22839_3_gram32_right.bind (run row22839Orientation.signs 32 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590a640634084303210a3986593a08398532153635285328271a041802164903210a398a35465938093985321539543904363528271435140513250215065405310)) = box22839_3_gram34_run0 := by decide +kernel

private def box22839_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram34_run0.bind (run row22839Orientation.signs 32 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590))).map Grid.toRows)
private def box22839_3_gram34_run32 : Option (Grid 12) := box22839_3_gram34_run32Rows.map Grid.ofRows
private theorem box22839_3_gram34_run32_eq : (box22839_3_gram34_run0.bind (run row22839Orientation.signs 32 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590)) = box22839_3_gram34_run32 := by decide +kernel

private def box22839_3_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram34_run32.bind (run row22839Orientation.signs 5 0x53a8a398a5b6a6b585a4))).map Grid.toRows)
private def box22839_3_gram34_run64 : Option (Grid 12) := box22839_3_gram34_run64Rows.map Grid.ofRows
private theorem box22839_3_gram34_run64_eq : (box22839_3_gram34_run32.bind (run row22839Orientation.signs 5 0x53a8a398a5b6a6b585a4)) = box22839_3_gram34_run64 := by decide +kernel

private theorem box22839_3_gram34_run : box22839_3_gram32_right.bind (run row22839Orientation.signs 69 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590a640634084303210a3986593a08398532153635285328271a041802164903210a398a35465938093985321539543904363528271435140513250215065405310) = box22839_3_gram34_run64 :=
  run_from_eq row22839Orientation.signs 32 37 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590a640634084303210a3986593a08398532153635285328271a041802164903210a398a35465938093985321539543904363528271435140513250215065405310 box22839_3_gram34_run0_eq (run_from_eq row22839Orientation.signs 32 5 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590 box22839_3_gram34_run32_eq (box22839_3_gram34_run64_eq))

def box22839_3_gram34 : Tree 12 := .close 69 0x53a8a398a5b6a6b585a4a354659398536352a640a540843085a9a5b6a6b580a4a0546593a083985363528532843282718021a640a540a095a354a5b66593a0834253215363528021a590a640634084303210a3986593a08398532153635285328271a041802164903210a398a35465938093985321539543904363528271435140513250215065405310
private theorem box22839_3_gram34_checked : box22839_3_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram34_run (by decide +kernel)

def box22839_3_gram32 : Tree 12 := .split 4 0x9541a15491434351 0 5 (194484467393635) box22839_3_gram33 box22839_3_gram34
private theorem box22839_3_gram32_checked : box22839_3_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram32_run box22839_3_gram32_left_eq box22839_3_gram32_right_eq box22839_3_gram33_checked box22839_3_gram34_checked

def box22839_3_gram26 : Tree 12 := .split 1 0x5310 4 5 (124864017720410) box22839_3_gram27 box22839_3_gram32
private theorem box22839_3_gram26_checked : box22839_3_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram26_run box22839_3_gram26_left_eq box22839_3_gram26_right_eq box22839_3_gram27_checked box22839_3_gram32_checked

def box22839_3_gram24 : Tree 12 := .split 4 0xb396635295416540 0 5 (183703308021025) box22839_3_gram25 box22839_3_gram26
private theorem box22839_3_gram24_checked : box22839_3_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram24_run box22839_3_gram24_left_eq box22839_3_gram24_right_eq box22839_3_gram25_checked box22839_3_gram26_checked

private def box22839_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram23_right.bind (run row22839Orientation.signs 2 0x4375a154))).map Grid.toRows)
private def box22839_3_gram35_run0 : Option (Grid 12) := box22839_3_gram35_run0Rows.map Grid.ofRows
private theorem box22839_3_gram35_run0_eq : (box22839_3_gram23_right.bind (run row22839Orientation.signs 2 0x4375a154)) = box22839_3_gram35_run0 := by decide +kernel

private theorem box22839_3_gram35_run : box22839_3_gram23_right.bind (run row22839Orientation.signs 2 0x4375a154) = box22839_3_gram35_run0 :=
  box22839_3_gram35_run0_eq

private def box22839_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram35_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22839_3_gram35_left : Option (Grid 12) := box22839_3_gram35_leftRows.map Grid.ofRows
private theorem box22839_3_gram35_left_eq : splitChild? row22839Orientation.signs box22839_3_gram35_run0 0 0 0 5 (183703308021025) false = box22839_3_gram35_left := by decide +kernel

private def box22839_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram35_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22839_3_gram35_right : Option (Grid 12) := box22839_3_gram35_rightRows.map Grid.ofRows
private theorem box22839_3_gram35_right_eq : splitChild? row22839Orientation.signs box22839_3_gram35_run0 0 0 0 5 (183703308021025) true = box22839_3_gram35_right := by decide +kernel

private def box22839_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram35_left.bind (run row22839Orientation.signs 20 0xa57375323210a398a795985321539541a04164904390954091436052735143514051853165405310))).map Grid.toRows)
private def box22839_3_gram36_run0 : Option (Grid 12) := box22839_3_gram36_run0Rows.map Grid.ofRows
private theorem box22839_3_gram36_run0_eq : (box22839_3_gram35_left.bind (run row22839Orientation.signs 20 0xa57375323210a398a795985321539541a04164904390954091436052735143514051853165405310)) = box22839_3_gram36_run0 := by decide +kernel

private theorem box22839_3_gram36_run : box22839_3_gram35_left.bind (run row22839Orientation.signs 20 0xa57375323210a398a795985321539541a04164904390954091436052735143514051853165405310) = box22839_3_gram36_run0 :=
  box22839_3_gram36_run0_eq

private def box22839_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram36_run0 0 0 4 5 (147835906019220) false).map Grid.toRows)
private def box22839_3_gram36_left : Option (Grid 12) := box22839_3_gram36_leftRows.map Grid.ofRows
private theorem box22839_3_gram36_left_eq : splitChild? row22839Orientation.signs box22839_3_gram36_run0 0 0 4 5 (147835906019220) false = box22839_3_gram36_left := by decide +kernel

private def box22839_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram36_run0 0 0 4 5 (147835906019220) true).map Grid.toRows)
private def box22839_3_gram36_right : Option (Grid 12) := box22839_3_gram36_rightRows.map Grid.ofRows
private theorem box22839_3_gram36_right_eq : splitChild? row22839Orientation.signs box22839_3_gram36_run0 0 0 4 5 (147835906019220) true = box22839_3_gram36_right := by decide +kernel

private def box22839_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram36_left.bind (run row22839Orientation.signs 32 0x705275a8a5b6a6b5a795978585a470a4a054a083a573a753a7818451a5b6a6b585a4a354a154a640a5b6a6b5a083a640a5408430a598a39880957094a083985397539540654080958475a354a0544351405195419540))).map Grid.toRows)
private def box22839_3_gram37_run0 : Option (Grid 12) := box22839_3_gram37_run0Rows.map Grid.ofRows
private theorem box22839_3_gram37_run0_eq : (box22839_3_gram36_left.bind (run row22839Orientation.signs 32 0x705275a8a5b6a6b5a795978585a470a4a054a083a573a753a7818451a5b6a6b585a4a354a154a640a5b6a6b5a083a640a5408430a598a39880957094a083985397539540654080958475a354a0544351405195419540)) = box22839_3_gram37_run0 := by decide +kernel

private def box22839_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram37_run0.bind (run row22839Orientation.signs 11 0x705275a8a5b6a6b5a795978585a470a4a054a083a573))).map Grid.toRows)
private def box22839_3_gram37_run32 : Option (Grid 12) := box22839_3_gram37_run32Rows.map Grid.ofRows
private theorem box22839_3_gram37_run32_eq : (box22839_3_gram37_run0.bind (run row22839Orientation.signs 11 0x705275a8a5b6a6b5a795978585a470a4a054a083a573)) = box22839_3_gram37_run32 := by decide +kernel

private theorem box22839_3_gram37_run : box22839_3_gram36_left.bind (run row22839Orientation.signs 43 0x705275a8a5b6a6b5a795978585a470a4a054a083a573a753a7818451a5b6a6b585a4a354a154a640a5b6a6b5a083a640a5408430a598a39880957094a083985397539540654080958475a354a0544351405195419540) = box22839_3_gram37_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x705275a8a5b6a6b5a795978585a470a4a054a083a573a753a7818451a5b6a6b585a4a354a154a640a5b6a6b5a083a640a5408430a598a39880957094a083985397539540654080958475a354a0544351405195419540 box22839_3_gram37_run0_eq (box22839_3_gram37_run32_eq)

def box22839_3_gram37 : Tree 12 := .close 43 0x705275a8a5b6a6b5a795978585a470a4a054a083a573a753a7818451a5b6a6b585a4a354a154a640a5b6a6b5a083a640a5408430a598a39880957094a083985397539540654080958475a354a0544351405195419540
private theorem box22839_3_gram37_checked : box22839_3_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram37_run (by decide +kernel)

private def box22839_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram36_right.bind (run row22839Orientation.signs 17 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a35498534351405195406540))).map Grid.toRows)
private def box22839_3_gram38_run0 : Option (Grid 12) := box22839_3_gram38_run0Rows.map Grid.ofRows
private theorem box22839_3_gram38_run0_eq : (box22839_3_gram36_right.bind (run row22839Orientation.signs 17 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a35498534351405195406540)) = box22839_3_gram38_run0 := by decide +kernel

private theorem box22839_3_gram38_run : box22839_3_gram36_right.bind (run row22839Orientation.signs 17 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a35498534351405195406540) = box22839_3_gram38_run0 :=
  box22839_3_gram38_run0_eq

def box22839_3_gram38 : Tree 12 := .close 17 0x65baa5b6a6b5a640a540a598a054a083a398a0958095a35498534351405195406540
private theorem box22839_3_gram38_checked : box22839_3_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram38_run (by decide +kernel)

def box22839_3_gram36 : Tree 12 := .split 20 0xa57375323210a398a795985321539541a04164904390954091436052735143514051853165405310 4 5 (147835906019220) box22839_3_gram37 box22839_3_gram38
private theorem box22839_3_gram36_checked : box22839_3_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram36_run box22839_3_gram36_left_eq box22839_3_gram36_right_eq box22839_3_gram37_checked box22839_3_gram38_checked

private def box22839_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram35_right.bind (run row22839Orientation.signs 9 0x439063403240425391439043439043515310))).map Grid.toRows)
private def box22839_3_gram39_run0 : Option (Grid 12) := box22839_3_gram39_run0Rows.map Grid.ofRows
private theorem box22839_3_gram39_run0_eq : (box22839_3_gram35_right.bind (run row22839Orientation.signs 9 0x439063403240425391439043439043515310)) = box22839_3_gram39_run0 := by decide +kernel

private theorem box22839_3_gram39_run : box22839_3_gram35_right.bind (run row22839Orientation.signs 9 0x439063403240425391439043439043515310) = box22839_3_gram39_run0 :=
  box22839_3_gram39_run0_eq

private def box22839_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram39_run0 0 0 4 5 (147835906019220) false).map Grid.toRows)
private def box22839_3_gram39_left : Option (Grid 12) := box22839_3_gram39_leftRows.map Grid.ofRows
private theorem box22839_3_gram39_left_eq : splitChild? row22839Orientation.signs box22839_3_gram39_run0 0 0 4 5 (147835906019220) false = box22839_3_gram39_left := by decide +kernel

private def box22839_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram39_run0 0 0 4 5 (147835906019220) true).map Grid.toRows)
private def box22839_3_gram39_right : Option (Grid 12) := box22839_3_gram39_rightRows.map Grid.ofRows
private theorem box22839_3_gram39_right_eq : splitChild? row22839Orientation.signs box22839_3_gram39_run0 0 0 4 5 (147835906019220) true = box22839_3_gram39_right := by decide +kernel

private def box22839_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram39_left.bind (run row22839Orientation.signs 15 0x3240b9a6a640a083a041a398a354a1546593809398534253435140519541))).map Grid.toRows)
private def box22839_3_gram40_run0 : Option (Grid 12) := box22839_3_gram40_run0Rows.map Grid.ofRows
private theorem box22839_3_gram40_run0_eq : (box22839_3_gram39_left.bind (run row22839Orientation.signs 15 0x3240b9a6a640a083a041a398a354a1546593809398534253435140519541)) = box22839_3_gram40_run0 := by decide +kernel

private theorem box22839_3_gram40_run : box22839_3_gram39_left.bind (run row22839Orientation.signs 15 0x3240b9a6a640a083a041a398a354a1546593809398534253435140519541) = box22839_3_gram40_run0 :=
  box22839_3_gram40_run0_eq

private def box22839_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram40_run0 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box22839_3_gram40_left : Option (Grid 12) := box22839_3_gram40_leftRows.map Grid.ofRows
private theorem box22839_3_gram40_left_eq : splitChild? row22839Orientation.signs box22839_3_gram40_run0 0 0 0 5 (194484467393635) false = box22839_3_gram40_left := by decide +kernel

private def box22839_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_3_gram40_run0 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box22839_3_gram40_right : Option (Grid 12) := box22839_3_gram40_rightRows.map Grid.ofRows
private theorem box22839_3_gram40_right_eq : splitChild? row22839Orientation.signs box22839_3_gram40_run0 0 0 0 5 (194484467393635) true = box22839_3_gram40_right := by decide +kernel

private def box22839_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram40_left.bind (run row22839Orientation.signs 32 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba85a9a398a5b6b9a6a6b5b2956593a083985392536352954180216490a640a540a354a0546593a083954391439043635260528032827143514051a59021505310))).map Grid.toRows)
private def box22839_3_gram41_run0 : Option (Grid 12) := box22839_3_gram41_run0Rows.map Grid.ofRows
private theorem box22839_3_gram41_run0_eq : (box22839_3_gram40_left.bind (run row22839Orientation.signs 32 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba85a9a398a5b6b9a6a6b5b2956593a083985392536352954180216490a640a540a354a0546593a083954391439043635260528032827143514051a59021505310)) = box22839_3_gram41_run0 := by decide +kernel

private def box22839_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram41_run0.bind (run row22839Orientation.signs 12 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba))).map Grid.toRows)
private def box22839_3_gram41_run32 : Option (Grid 12) := box22839_3_gram41_run32Rows.map Grid.ofRows
private theorem box22839_3_gram41_run32_eq : (box22839_3_gram41_run0.bind (run row22839Orientation.signs 12 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba)) = box22839_3_gram41_run32 := by decide +kernel

private theorem box22839_3_gram41_run : box22839_3_gram40_left.bind (run row22839Orientation.signs 44 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba85a9a398a5b6b9a6a6b5b2956593a083985392536352954180216490a640a540a354a0546593a083954391439043635260528032827143514051a59021505310) = box22839_3_gram41_run32 :=
  run_from_eq row22839Orientation.signs 32 12 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba85a9a398a5b6b9a6a6b5b2956593a083985392536352954180216490a640a540a354a0546593a083954391439043635260528032827143514051a59021505310 box22839_3_gram41_run0_eq (box22839_3_gram41_run32_eq)

def box22839_3_gram41 : Tree 12 := .close 44 0x50b6b0a6a096a6b5b095a083b05260528051a640a54065ba85a9a398a5b6b9a6a6b5b2956593a083985392536352954180216490a640a540a354a0546593a083954391439043635260528032827143514051a59021505310
private theorem box22839_3_gram41_checked : box22839_3_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box22839_3_gram41_run (by decide +kernel)

private def box22839_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram40_right.bind (run row22839Orientation.signs 24 0xb064b054604264b0b4a06490b460b095a0839043b0526042a398b295a095a35480939853925342539543435140515310))).map Grid.toRows)
private def box22839_3_gram42_run0 : Option (Grid 12) := box22839_3_gram42_run0Rows.map Grid.ofRows
private theorem box22839_3_gram42_run0_eq : (box22839_3_gram40_right.bind (run row22839Orientation.signs 24 0xb064b054604264b0b4a06490b460b095a0839043b0526042a398b295a095a35480939853925342539543435140515310)) = box22839_3_gram42_run0 := by decide +kernel

private theorem box22839_3_gram42_run : box22839_3_gram40_right.bind (run row22839Orientation.signs 24 0xb064b054604264b0b4a06490b460b095a0839043b0526042a398b295a095a35480939853925342539543435140515310) = box22839_3_gram42_run0 :=
  box22839_3_gram42_run0_eq

def box22839_3_gram42 : Tree 12 := .close 24 0xb064b054604264b0b4a06490b460b095a0839043b0526042a398b295a095a35480939853925342539543435140515310
private theorem box22839_3_gram42_checked : box22839_3_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram42_run (by decide +kernel)

def box22839_3_gram40 : Tree 12 := .split 15 0x3240b9a6a640a083a041a398a354a1546593809398534253435140519541 0 5 (194484467393635) box22839_3_gram41 box22839_3_gram42
private theorem box22839_3_gram40_checked : box22839_3_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram40_run box22839_3_gram40_left_eq box22839_3_gram40_right_eq box22839_3_gram41_checked box22839_3_gram42_checked

private def box22839_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram39_right.bind (run row22839Orientation.signs 32 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a64063403240a1986593a083985342539143904363526042857195415341649043906340a39871949754a3546593809398539753425395439143904343514051a5419541))).map Grid.toRows)
private def box22839_3_gram43_run0 : Option (Grid 12) := box22839_3_gram43_run0Rows.map Grid.ofRows
private theorem box22839_3_gram43_run0_eq : (box22839_3_gram39_right.bind (run row22839Orientation.signs 32 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a64063403240a1986593a083985342539143904363526042857195415341649043906340a39871949754a3546593809398539753425395439143904343514051a5419541)) = box22839_3_gram43_run0 := by decide +kernel

private def box22839_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_3_gram43_run0.bind (run row22839Orientation.signs 27 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a6406340))).map Grid.toRows)
private def box22839_3_gram43_run32 : Option (Grid 12) := box22839_3_gram43_run32Rows.map Grid.ofRows
private theorem box22839_3_gram43_run32_eq : (box22839_3_gram43_run0.bind (run row22839Orientation.signs 27 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a6406340)) = box22839_3_gram43_run32 := by decide +kernel

private theorem box22839_3_gram43_run : box22839_3_gram39_right.bind (run row22839Orientation.signs 59 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a64063403240a1986593a083985342539143904363526042857195415341649043906340a39871949754a3546593809398539753425395439143904343514051a5419541) = box22839_3_gram43_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a64063403240a1986593a083985342539143904363526042857195415341649043906340a39871949754a3546593809398539753425395439143904343514051a5419541 box22839_3_gram43_run0_eq (box22839_3_gram43_run32_eq)

def box22839_3_gram43 : Tree 12 := .close 59 0x10656154659361936453635260525341649043909560324065baa5b6a6b565934253904363526042a5419541534164904390a64063403240a1986593a083985342539143904363526042857195415341649043906340a39871949754a3546593809398539753425395439143904343514051a5419541
private theorem box22839_3_gram43_checked : box22839_3_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box22839_3_gram43_run (by decide +kernel)

def box22839_3_gram39 : Tree 12 := .split 9 0x439063403240425391439043439043515310 4 5 (147835906019220) box22839_3_gram40 box22839_3_gram43
private theorem box22839_3_gram39_checked : box22839_3_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram39_run box22839_3_gram39_left_eq box22839_3_gram39_right_eq box22839_3_gram40_checked box22839_3_gram43_checked

def box22839_3_gram35 : Tree 12 := .split 2 0x4375a154 0 5 (183703308021025) box22839_3_gram36 box22839_3_gram39
private theorem box22839_3_gram35_checked : box22839_3_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram35_run box22839_3_gram35_left_eq box22839_3_gram35_right_eq box22839_3_gram36_checked box22839_3_gram39_checked

def box22839_3_gram23 : Tree 12 := .split 2 0x64904051 4 5 (136349961869815) box22839_3_gram24 box22839_3_gram35
private theorem box22839_3_gram23_checked : box22839_3_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram23_run box22839_3_gram23_left_eq box22839_3_gram23_right_eq box22839_3_gram24_checked box22839_3_gram35_checked

def box22839_3_gram21 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box22839_3_gram22 box22839_3_gram23
theorem box22839_3_gram21_checked : box22839_3_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box22839_3_gram21_run box22839_3_gram21_left_eq box22839_3_gram21_right_eq box22839_3_gram22_checked box22839_3_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
