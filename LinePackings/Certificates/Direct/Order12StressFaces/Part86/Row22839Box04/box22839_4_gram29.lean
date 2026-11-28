module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.Bounds

/-! # Gram checks for row 22839 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_4_gram29_run : box22839_4_gram28_left.bind (run row22839Orientation.signs 0 0x0) = box22839_4_gram28_left :=
  run_from_zero row22839Orientation.signs 0 box22839_4_gram28_left

private def box22839_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram28_left 0 0 0 5 (162551577998148) false).map Grid.toRows)
private def box22839_4_gram29_left : Option (Grid 12) := box22839_4_gram29_leftRows.map Grid.ofRows
private theorem box22839_4_gram29_left_eq : splitChild? row22839Orientation.signs box22839_4_gram28_left 0 0 0 5 (162551577998148) false = box22839_4_gram29_left := by decide +kernel

private def box22839_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram28_left 0 0 0 5 (162551577998148) true).map Grid.toRows)
private def box22839_4_gram29_right : Option (Grid 12) := box22839_4_gram29_rightRows.map Grid.ofRows
private theorem box22839_4_gram29_right_eq : splitChild? row22839Orientation.signs box22839_4_gram28_left 0 0 0 5 (162551577998148) true = box22839_4_gram29_right := by decide +kernel

private def box22839_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram29_left.bind (run row22839Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22839_4_gram30_run0 : Option (Grid 12) := box22839_4_gram30_run0Rows.map Grid.ofRows
private theorem box22839_4_gram30_run0_eq : (box22839_4_gram29_left.bind (run row22839Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150)) = box22839_4_gram30_run0 := by decide +kernel

private theorem box22839_4_gram30_run : box22839_4_gram29_left.bind (run row22839Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150) = box22839_4_gram30_run0 :=
  box22839_4_gram30_run0_eq

def box22839_4_gram30 : Tree 12 := .close 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box22839_4_gram30_checked : box22839_4_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram30_run (by decide +kernel)

private theorem box22839_4_gram31_run : box22839_4_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_4_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_4_gram29_right

private def box22839_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram29_right 0 0 4 5 (136958655073413) false).map Grid.toRows)
private def box22839_4_gram31_left : Option (Grid 12) := box22839_4_gram31_leftRows.map Grid.ofRows
private theorem box22839_4_gram31_left_eq : splitChild? row22839Orientation.signs box22839_4_gram29_right 0 0 4 5 (136958655073413) false = box22839_4_gram31_left := by decide +kernel

private def box22839_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram29_right 0 0 4 5 (136958655073413) true).map Grid.toRows)
private def box22839_4_gram31_right : Option (Grid 12) := box22839_4_gram31_rightRows.map Grid.ofRows
private theorem box22839_4_gram31_right_eq : splitChild? row22839Orientation.signs box22839_4_gram29_right 0 0 4 5 (136958655073413) true = box22839_4_gram31_right := by decide +kernel

private def box22839_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram31_left.bind (run row22839Orientation.signs 4 0xb396635295416540))).map Grid.toRows)
private def box22839_4_gram32_run0 : Option (Grid 12) := box22839_4_gram32_run0Rows.map Grid.ofRows
private theorem box22839_4_gram32_run0_eq : (box22839_4_gram31_left.bind (run row22839Orientation.signs 4 0xb396635295416540)) = box22839_4_gram32_run0 := by decide +kernel

private theorem box22839_4_gram32_run : box22839_4_gram31_left.bind (run row22839Orientation.signs 4 0xb396635295416540) = box22839_4_gram32_run0 :=
  box22839_4_gram32_run0_eq

private def box22839_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram32_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22839_4_gram32_left : Option (Grid 12) := box22839_4_gram32_leftRows.map Grid.ofRows
private theorem box22839_4_gram32_left_eq : splitChild? row22839Orientation.signs box22839_4_gram32_run0 0 0 0 5 (184093320335662) false = box22839_4_gram32_left := by decide +kernel

private def box22839_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram32_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22839_4_gram32_right : Option (Grid 12) := box22839_4_gram32_rightRows.map Grid.ofRows
private theorem box22839_4_gram32_right_eq : splitChild? row22839Orientation.signs box22839_4_gram32_run0 0 0 0 5 (184093320335662) true = box22839_4_gram32_right := by decide +kernel

private def box22839_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram32_left.bind (run row22839Orientation.signs 32 0x84b5b4858475b8a485748541b46084bab8958475b054b890b960b460b054b460b054b062b460b265b054b0626540b26598536490954065406052405185315310))).map Grid.toRows)
private def box22839_4_gram33_run0 : Option (Grid 12) := box22839_4_gram33_run0Rows.map Grid.ofRows
private theorem box22839_4_gram33_run0_eq : (box22839_4_gram32_left.bind (run row22839Orientation.signs 32 0x84b5b4858475b8a485748541b46084bab8958475b054b890b960b460b054b460b054b062b460b265b054b0626540b26598536490954065406052405185315310)) = box22839_4_gram33_run0 := by decide +kernel

private theorem box22839_4_gram33_run : box22839_4_gram32_left.bind (run row22839Orientation.signs 32 0x84b5b4858475b8a485748541b46084bab8958475b054b890b960b460b054b460b054b062b460b265b054b0626540b26598536490954065406052405185315310) = box22839_4_gram33_run0 :=
  box22839_4_gram33_run0_eq

def box22839_4_gram33 : Tree 12 := .close 32 0x84b5b4858475b8a485748541b46084bab8958475b054b890b960b460b054b460b054b062b460b265b054b0626540b26598536490954065406052405185315310
private theorem box22839_4_gram33_checked : box22839_4_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram33_run (by decide +kernel)

private def box22839_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram32_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_4_gram34_run0 : Option (Grid 12) := box22839_4_gram34_run0Rows.map Grid.ofRows
private theorem box22839_4_gram34_run0_eq : (box22839_4_gram32_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_4_gram34_run0 := by decide +kernel

private theorem box22839_4_gram34_run : box22839_4_gram32_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_4_gram34_run0 :=
  box22839_4_gram34_run0_eq

private def box22839_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram34_run0 0 0 4 5 (125512587140119) false).map Grid.toRows)
private def box22839_4_gram34_left : Option (Grid 12) := box22839_4_gram34_leftRows.map Grid.ofRows
private theorem box22839_4_gram34_left_eq : splitChild? row22839Orientation.signs box22839_4_gram34_run0 0 0 4 5 (125512587140119) false = box22839_4_gram34_left := by decide +kernel

private def box22839_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram34_run0 0 0 4 5 (125512587140119) true).map Grid.toRows)
private def box22839_4_gram34_right : Option (Grid 12) := box22839_4_gram34_rightRows.map Grid.ofRows
private theorem box22839_4_gram34_right_eq : splitChild? row22839Orientation.signs box22839_4_gram34_run0 0 0 4 5 (125512587140119) true = box22839_4_gram34_right := by decide +kernel

private theorem box22839_4_gram35_run : box22839_4_gram34_left.bind (run row22839Orientation.signs 0 0x0) = box22839_4_gram34_left :=
  run_from_zero row22839Orientation.signs 0 box22839_4_gram34_left

private def box22839_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram34_left 0 0 0 5 (194864191504419) false).map Grid.toRows)
private def box22839_4_gram35_left : Option (Grid 12) := box22839_4_gram35_leftRows.map Grid.ofRows
private theorem box22839_4_gram35_left_eq : splitChild? row22839Orientation.signs box22839_4_gram34_left 0 0 0 5 (194864191504419) false = box22839_4_gram35_left := by decide +kernel

private def box22839_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram34_left 0 0 0 5 (194864191504419) true).map Grid.toRows)
private def box22839_4_gram35_right : Option (Grid 12) := box22839_4_gram35_rightRows.map Grid.ofRows
private theorem box22839_4_gram35_right_eq : splitChild? row22839Orientation.signs box22839_4_gram34_left 0 0 0 5 (194864191504419) true = box22839_4_gram35_right := by decide +kernel

private def box22839_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram35_left.bind (run row22839Orientation.signs 25 0x80438042824084bab895b960b460b054b062b9a6b26598536540847564904250954060528271435180514051853121505310))).map Grid.toRows)
private def box22839_4_gram36_run0 : Option (Grid 12) := box22839_4_gram36_run0Rows.map Grid.ofRows
private theorem box22839_4_gram36_run0_eq : (box22839_4_gram35_left.bind (run row22839Orientation.signs 25 0x80438042824084bab895b960b460b054b062b9a6b26598536540847564904250954060528271435180514051853121505310)) = box22839_4_gram36_run0 := by decide +kernel

private theorem box22839_4_gram36_run : box22839_4_gram35_left.bind (run row22839Orientation.signs 25 0x80438042824084bab895b960b460b054b062b9a6b26598536540847564904250954060528271435180514051853121505310) = box22839_4_gram36_run0 :=
  box22839_4_gram36_run0_eq

def box22839_4_gram36 : Tree 12 := .close 25 0x80438042824084bab895b960b460b054b062b9a6b26598536540847564904250954060528271435180514051853121505310
private theorem box22839_4_gram36_checked : box22839_4_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram36_run (by decide +kernel)

private def box22839_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram35_right.bind (run row22839Orientation.signs 12 0x215375323210b9a621533210215380328271325021505310))).map Grid.toRows)
private def box22839_4_gram37_run0 : Option (Grid 12) := box22839_4_gram37_run0Rows.map Grid.ofRows
private theorem box22839_4_gram37_run0_eq : (box22839_4_gram35_right.bind (run row22839Orientation.signs 12 0x215375323210b9a621533210215380328271325021505310)) = box22839_4_gram37_run0 := by decide +kernel

private theorem box22839_4_gram37_run : box22839_4_gram35_right.bind (run row22839Orientation.signs 12 0x215375323210b9a621533210215380328271325021505310) = box22839_4_gram37_run0 :=
  box22839_4_gram37_run0_eq

private def box22839_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram37_run0 0 0 4 5 (119789553173472) false).map Grid.toRows)
private def box22839_4_gram37_left : Option (Grid 12) := box22839_4_gram37_leftRows.map Grid.ofRows
private theorem box22839_4_gram37_left_eq : splitChild? row22839Orientation.signs box22839_4_gram37_run0 0 0 4 5 (119789553173472) false = box22839_4_gram37_left := by decide +kernel

private def box22839_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram37_run0 0 0 4 5 (119789553173472) true).map Grid.toRows)
private def box22839_4_gram37_right : Option (Grid 12) := box22839_4_gram37_rightRows.map Grid.ofRows
private theorem box22839_4_gram37_right_eq : splitChild? row22839Orientation.signs box22839_4_gram37_run0 0 0 4 5 (119789553173472) true = box22839_4_gram37_right := by decide +kernel

private def box22839_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram37_left.bind (run row22839Orientation.signs 32 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b46065408430b354b054a054a083b0436052a5328021b4606540a398a2749853a743a243b043857182719541a0416490b354a354a1547154b05442539143904343514051))).map Grid.toRows)
private def box22839_4_gram38_run0 : Option (Grid 12) := box22839_4_gram38_run0Rows.map Grid.ofRows
private theorem box22839_4_gram38_run0_eq : (box22839_4_gram37_left.bind (run row22839Orientation.signs 32 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b46065408430b354b054a054a083b0436052a5328021b4606540a398a2749853a743a243b043857182719541a0416490b354a354a1547154b05442539143904343514051)) = box22839_4_gram38_run0 := by decide +kernel

private def box22839_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram38_run0.bind (run row22839Orientation.signs 32 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b4606540))).map Grid.toRows)
private def box22839_4_gram38_run32 : Option (Grid 12) := box22839_4_gram38_run32Rows.map Grid.ofRows
private theorem box22839_4_gram38_run32_eq : (box22839_4_gram38_run0.bind (run row22839Orientation.signs 32 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b4606540)) = box22839_4_gram38_run32 := by decide +kernel

private def box22839_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram38_run32.bind (run row22839Orientation.signs 22 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054))).map Grid.toRows)
private def box22839_4_gram38_run64 : Option (Grid 12) := box22839_4_gram38_run64Rows.map Grid.ofRows
private theorem box22839_4_gram38_run64_eq : (box22839_4_gram38_run32.bind (run row22839Orientation.signs 22 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054)) = box22839_4_gram38_run64 := by decide +kernel

private theorem box22839_4_gram38_run : box22839_4_gram37_left.bind (run row22839Orientation.signs 86 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b46065408430b354b054a054a083b0436052a5328021b4606540a398a2749853a743a243b043857182719541a0416490b354a354a1547154b05442539143904343514051) = box22839_4_gram38_run64 :=
  run_from_eq row22839Orientation.signs 32 54 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b46065408430b354b054a054a083b0436052a5328021b4606540a398a2749853a743a243b043857182719541a0416490b354a354a1547154b05442539143904343514051 box22839_4_gram38_run0_eq (run_from_eq row22839Orientation.signs 32 22 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b4606540 box22839_4_gram38_run32_eq (box22839_4_gram38_run64_eq))

private def box22839_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram38_run64 0 0 0 5 (200249627088798) false).map Grid.toRows)
private def box22839_4_gram38_left : Option (Grid 12) := box22839_4_gram38_leftRows.map Grid.ofRows
private theorem box22839_4_gram38_left_eq : splitChild? row22839Orientation.signs box22839_4_gram38_run64 0 0 0 5 (200249627088798) false = box22839_4_gram38_left := by decide +kernel

private def box22839_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram38_run64 0 0 0 5 (200249627088798) true).map Grid.toRows)
private def box22839_4_gram38_right : Option (Grid 12) := box22839_4_gram38_rightRows.map Grid.ofRows
private theorem box22839_4_gram38_right_eq : splitChild? row22839Orientation.signs box22839_4_gram38_run64 0 0 0 5 (200249627088798) true = box22839_4_gram38_right := by decide +kernel

private def box22839_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram38_left.bind (run row22839Orientation.signs 9 0x84bab895b8a48432b960b4609540b0546052))).map Grid.toRows)
private def box22839_4_gram39_run0 : Option (Grid 12) := box22839_4_gram39_run0Rows.map Grid.ofRows
private theorem box22839_4_gram39_run0_eq : (box22839_4_gram38_left.bind (run row22839Orientation.signs 9 0x84bab895b8a48432b960b4609540b0546052)) = box22839_4_gram39_run0 := by decide +kernel

private theorem box22839_4_gram39_run : box22839_4_gram38_left.bind (run row22839Orientation.signs 9 0x84bab895b8a48432b960b4609540b0546052) = box22839_4_gram39_run0 :=
  box22839_4_gram39_run0_eq

def box22839_4_gram39 : Tree 12 := .close 9 0x84bab895b8a48432b960b4609540b0546052
private theorem box22839_4_gram39_checked : box22839_4_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram39_run (by decide +kernel)

private def box22839_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram38_right.bind (run row22839Orientation.signs 32 0x98b5b8a4853284328271b960b460954084303210b4a8b895b0957154b0549853425380539543904360528532753284328271435140518021b46042503250215065405310))).map Grid.toRows)
private def box22839_4_gram40_run0 : Option (Grid 12) := box22839_4_gram40_run0Rows.map Grid.ofRows
private theorem box22839_4_gram40_run0_eq : (box22839_4_gram38_right.bind (run row22839Orientation.signs 32 0x98b5b8a4853284328271b960b460954084303210b4a8b895b0957154b0549853425380539543904360528532753284328271435140518021b46042503250215065405310)) = box22839_4_gram40_run0 := by decide +kernel

private def box22839_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram40_run0.bind (run row22839Orientation.signs 2 0x98b5b8a4))).map Grid.toRows)
private def box22839_4_gram40_run32 : Option (Grid 12) := box22839_4_gram40_run32Rows.map Grid.ofRows
private theorem box22839_4_gram40_run32_eq : (box22839_4_gram40_run0.bind (run row22839Orientation.signs 2 0x98b5b8a4)) = box22839_4_gram40_run32 := by decide +kernel

private theorem box22839_4_gram40_run : box22839_4_gram38_right.bind (run row22839Orientation.signs 34 0x98b5b8a4853284328271b960b460954084303210b4a8b895b0957154b0549853425380539543904360528532753284328271435140518021b46042503250215065405310) = box22839_4_gram40_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x98b5b8a4853284328271b960b460954084303210b4a8b895b0957154b0549853425380539543904360528532753284328271435140518021b46042503250215065405310 box22839_4_gram40_run0_eq (box22839_4_gram40_run32_eq)

def box22839_4_gram40 : Tree 12 := .close 34 0x98b5b8a4853284328271b960b460954084303210b4a8b895b0957154b0549853425380539543904360528532753284328271435140518021b46042503250215065405310
private theorem box22839_4_gram40_checked : box22839_4_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram40_run (by decide +kernel)

def box22839_4_gram38 : Tree 12 := .split 86 0xb054b04360526490b4606540b354b054b0436052b4606540b9a6b354b054b0436052b460a6406540b354b054b04360526490b4606540b354b054b0436052b4606540b354b054b04360526490b4606540b354b054b0436052b4606540b354b0436490b460b0436052b46065408430b354b054a054a083b0436052a5328021b4606540a398a2749853a743a243b043857182719541a0416490b354a354a1547154b05442539143904343514051 0 5 (200249627088798) box22839_4_gram39 box22839_4_gram40
private theorem box22839_4_gram38_checked : box22839_4_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram38_run box22839_4_gram38_left_eq box22839_4_gram38_right_eq box22839_4_gram39_checked box22839_4_gram40_checked

private def box22839_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram37_right.bind (run row22839Orientation.signs 21 0x84bab895b8a4985384328271b960b46032408430b0957154b0544253b04395416490b354914343514051))).map Grid.toRows)
private def box22839_4_gram41_run0 : Option (Grid 12) := box22839_4_gram41_run0Rows.map Grid.ofRows
private theorem box22839_4_gram41_run0_eq : (box22839_4_gram37_right.bind (run row22839Orientation.signs 21 0x84bab895b8a4985384328271b960b46032408430b0957154b0544253b04395416490b354914343514051)) = box22839_4_gram41_run0 := by decide +kernel

private theorem box22839_4_gram41_run : box22839_4_gram37_right.bind (run row22839Orientation.signs 21 0x84bab895b8a4985384328271b960b46032408430b0957154b0544253b04395416490b354914343514051) = box22839_4_gram41_run0 :=
  box22839_4_gram41_run0_eq

def box22839_4_gram41 : Tree 12 := .close 21 0x84bab895b8a4985384328271b960b46032408430b0957154b0544253b04395416490b354914343514051
private theorem box22839_4_gram41_checked : box22839_4_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram41_run (by decide +kernel)

def box22839_4_gram37 : Tree 12 := .split 12 0x215375323210b9a621533210215380328271325021505310 4 5 (119789553173472) box22839_4_gram38 box22839_4_gram41
private theorem box22839_4_gram37_checked : box22839_4_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram37_run box22839_4_gram37_left_eq box22839_4_gram37_right_eq box22839_4_gram38_checked box22839_4_gram41_checked

def box22839_4_gram35 : Tree 12 := .split 0 0x0 0 5 (194864191504419) box22839_4_gram36 box22839_4_gram37
private theorem box22839_4_gram35_checked : box22839_4_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram35_run box22839_4_gram35_left_eq box22839_4_gram35_right_eq box22839_4_gram36_checked box22839_4_gram37_checked

private def box22839_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram34_right.bind (run row22839Orientation.signs 4 0x9541a15491434351))).map Grid.toRows)
private def box22839_4_gram42_run0 : Option (Grid 12) := box22839_4_gram42_run0Rows.map Grid.ofRows
private theorem box22839_4_gram42_run0_eq : (box22839_4_gram34_right.bind (run row22839Orientation.signs 4 0x9541a15491434351)) = box22839_4_gram42_run0 := by decide +kernel

private theorem box22839_4_gram42_run : box22839_4_gram34_right.bind (run row22839Orientation.signs 4 0x9541a15491434351) = box22839_4_gram42_run0 :=
  box22839_4_gram42_run0_eq

private def box22839_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram42_run0 0 0 0 5 (194864191504419) false).map Grid.toRows)
private def box22839_4_gram42_left : Option (Grid 12) := box22839_4_gram42_leftRows.map Grid.ofRows
private theorem box22839_4_gram42_left_eq : splitChild? row22839Orientation.signs box22839_4_gram42_run0 0 0 0 5 (194864191504419) false = box22839_4_gram42_left := by decide +kernel

private def box22839_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram42_run0 0 0 0 5 (194864191504419) true).map Grid.toRows)
private def box22839_4_gram42_right : Option (Grid 12) := box22839_4_gram42_rightRows.map Grid.ofRows
private theorem box22839_4_gram42_right_eq : splitChild? row22839Orientation.signs box22839_4_gram42_run0 0 0 0 5 (194864191504419) true = box22839_4_gram42_right := by decide +kernel

private def box22839_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram42_left.bind (run row22839Orientation.signs 32 0x65baa5b6a6b5a640a540a5b6a6b5a083a540a5b6a354a054a640a5b6a083a590a6406540a398a0839853a041802164909540a398a35490436052827143518051405121505310))).map Grid.toRows)
private def box22839_4_gram43_run0 : Option (Grid 12) := box22839_4_gram43_run0Rows.map Grid.ofRows
private theorem box22839_4_gram43_run0_eq : (box22839_4_gram42_left.bind (run row22839Orientation.signs 32 0x65baa5b6a6b5a640a540a5b6a6b5a083a540a5b6a354a054a640a5b6a083a590a6406540a398a0839853a041802164909540a398a35490436052827143518051405121505310)) = box22839_4_gram43_run0 := by decide +kernel

private def box22839_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram43_run0.bind (run row22839Orientation.signs 3 0x65baa5b6a6b5))).map Grid.toRows)
private def box22839_4_gram43_run32 : Option (Grid 12) := box22839_4_gram43_run32Rows.map Grid.ofRows
private theorem box22839_4_gram43_run32_eq : (box22839_4_gram43_run0.bind (run row22839Orientation.signs 3 0x65baa5b6a6b5)) = box22839_4_gram43_run32 := by decide +kernel

private theorem box22839_4_gram43_run : box22839_4_gram42_left.bind (run row22839Orientation.signs 35 0x65baa5b6a6b5a640a540a5b6a6b5a083a540a5b6a354a054a640a5b6a083a590a6406540a398a0839853a041802164909540a398a35490436052827143518051405121505310) = box22839_4_gram43_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x65baa5b6a6b5a640a540a5b6a6b5a083a540a5b6a354a054a640a5b6a083a590a6406540a398a0839853a041802164909540a398a35490436052827143518051405121505310 box22839_4_gram43_run0_eq (box22839_4_gram43_run32_eq)

def box22839_4_gram43 : Tree 12 := .close 35 0x65baa5b6a6b5a640a540a5b6a6b5a083a540a5b6a354a054a640a5b6a083a590a6406540a398a0839853a041802164909540a398a35490436052827143518051405121505310
private theorem box22839_4_gram43_checked : box22839_4_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram43_run (by decide +kernel)

private def box22839_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram42_right.bind (run row22839Orientation.signs 27 0xb354b043b460b095b354b9a6b0438271b460a640a083b043a04164903210a398b354a354b05480939853954390434351405121505310))).map Grid.toRows)
private def box22839_4_gram44_run0 : Option (Grid 12) := box22839_4_gram44_run0Rows.map Grid.ofRows
private theorem box22839_4_gram44_run0_eq : (box22839_4_gram42_right.bind (run row22839Orientation.signs 27 0xb354b043b460b095b354b9a6b0438271b460a640a083b043a04164903210a398b354a354b05480939853954390434351405121505310)) = box22839_4_gram44_run0 := by decide +kernel

private theorem box22839_4_gram44_run : box22839_4_gram42_right.bind (run row22839Orientation.signs 27 0xb354b043b460b095b354b9a6b0438271b460a640a083b043a04164903210a398b354a354b05480939853954390434351405121505310) = box22839_4_gram44_run0 :=
  box22839_4_gram44_run0_eq

private def box22839_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram44_run0 0 0 4 5 (131235621106766) false).map Grid.toRows)
private def box22839_4_gram44_left : Option (Grid 12) := box22839_4_gram44_leftRows.map Grid.ofRows
private theorem box22839_4_gram44_left_eq : splitChild? row22839Orientation.signs box22839_4_gram44_run0 0 0 4 5 (131235621106766) false = box22839_4_gram44_left := by decide +kernel

private def box22839_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram44_run0 0 0 4 5 (131235621106766) true).map Grid.toRows)
private def box22839_4_gram44_right : Option (Grid 12) := box22839_4_gram44_rightRows.map Grid.ofRows
private theorem box22839_4_gram44_right_eq : splitChild? row22839Orientation.signs box22839_4_gram44_run0 0 0 4 5 (131235621106766) true = box22839_4_gram44_right := by decide +kernel

private def box22839_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram44_left.bind (run row22839Orientation.signs 16 0x84bab8a9b8959853853284329541b960b4603240b0544253b04343514051b460))).map Grid.toRows)
private def box22839_4_gram45_run0 : Option (Grid 12) := box22839_4_gram45_run0Rows.map Grid.ofRows
private theorem box22839_4_gram45_run0_eq : (box22839_4_gram44_left.bind (run row22839Orientation.signs 16 0x84bab8a9b8959853853284329541b960b4603240b0544253b04343514051b460)) = box22839_4_gram45_run0 := by decide +kernel

private theorem box22839_4_gram45_run : box22839_4_gram44_left.bind (run row22839Orientation.signs 16 0x84bab8a9b8959853853284329541b960b4603240b0544253b04343514051b460) = box22839_4_gram45_run0 :=
  box22839_4_gram45_run0_eq

def box22839_4_gram45 : Tree 12 := .close 16 0x84bab8a9b8959853853284329541b960b4603240b0544253b04343514051b460
private theorem box22839_4_gram45_checked : box22839_4_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram45_run (by decide +kernel)

private def box22839_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram44_right.bind (run row22839Orientation.signs 27 0xb0a4b064b054b4a0b460b095b054a054a0836042803282713240a598a398b49571949754a35498539753425395439043435140519541))).map Grid.toRows)
private def box22839_4_gram46_run0 : Option (Grid 12) := box22839_4_gram46_run0Rows.map Grid.ofRows
private theorem box22839_4_gram46_run0_eq : (box22839_4_gram44_right.bind (run row22839Orientation.signs 27 0xb0a4b064b054b4a0b460b095b054a054a0836042803282713240a598a398b49571949754a35498539753425395439043435140519541)) = box22839_4_gram46_run0 := by decide +kernel

private theorem box22839_4_gram46_run : box22839_4_gram44_right.bind (run row22839Orientation.signs 27 0xb0a4b064b054b4a0b460b095b054a054a0836042803282713240a598a398b49571949754a35498539753425395439043435140519541) = box22839_4_gram46_run0 :=
  box22839_4_gram46_run0_eq

def box22839_4_gram46 : Tree 12 := .close 27 0xb0a4b064b054b4a0b460b095b054a054a0836042803282713240a598a398b49571949754a35498539753425395439043435140519541
private theorem box22839_4_gram46_checked : box22839_4_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram46_run (by decide +kernel)

def box22839_4_gram44 : Tree 12 := .split 27 0xb354b043b460b095b354b9a6b0438271b460a640a083b043a04164903210a398b354a354b05480939853954390434351405121505310 4 5 (131235621106766) box22839_4_gram45 box22839_4_gram46
private theorem box22839_4_gram44_checked : box22839_4_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram44_run box22839_4_gram44_left_eq box22839_4_gram44_right_eq box22839_4_gram45_checked box22839_4_gram46_checked

def box22839_4_gram42 : Tree 12 := .split 4 0x9541a15491434351 0 5 (194864191504419) box22839_4_gram43 box22839_4_gram44
private theorem box22839_4_gram42_checked : box22839_4_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram42_run box22839_4_gram42_left_eq box22839_4_gram42_right_eq box22839_4_gram43_checked box22839_4_gram44_checked

def box22839_4_gram34 : Tree 12 := .split 1 0x5310 4 5 (125512587140119) box22839_4_gram35 box22839_4_gram42
private theorem box22839_4_gram34_checked : box22839_4_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram34_run box22839_4_gram34_left_eq box22839_4_gram34_right_eq box22839_4_gram35_checked box22839_4_gram42_checked

def box22839_4_gram32 : Tree 12 := .split 4 0xb396635295416540 0 5 (184093320335662) box22839_4_gram33 box22839_4_gram34
private theorem box22839_4_gram32_checked : box22839_4_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram32_run box22839_4_gram32_left_eq box22839_4_gram32_right_eq box22839_4_gram33_checked box22839_4_gram34_checked

private def box22839_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram31_right.bind (run row22839Orientation.signs 2 0x43754051))).map Grid.toRows)
private def box22839_4_gram47_run0 : Option (Grid 12) := box22839_4_gram47_run0Rows.map Grid.ofRows
private theorem box22839_4_gram47_run0_eq : (box22839_4_gram31_right.bind (run row22839Orientation.signs 2 0x43754051)) = box22839_4_gram47_run0 := by decide +kernel

private theorem box22839_4_gram47_run : box22839_4_gram31_right.bind (run row22839Orientation.signs 2 0x43754051) = box22839_4_gram47_run0 :=
  box22839_4_gram47_run0_eq

private def box22839_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram47_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22839_4_gram47_left : Option (Grid 12) := box22839_4_gram47_leftRows.map Grid.ofRows
private theorem box22839_4_gram47_left_eq : splitChild? row22839Orientation.signs box22839_4_gram47_run0 0 0 0 5 (184093320335662) false = box22839_4_gram47_left := by decide +kernel

private def box22839_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram47_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22839_4_gram47_right : Option (Grid 12) := box22839_4_gram47_rightRows.map Grid.ofRows
private theorem box22839_4_gram47_right_eq : splitChild? row22839Orientation.signs box22839_4_gram47_run0 0 0 0 5 (184093320335662) true = box22839_4_gram47_right := by decide +kernel

private def box22839_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram47_left.bind (run row22839Orientation.signs 12 0x649043909143605275327351435140518531325065405310))).map Grid.toRows)
private def box22839_4_gram48_run0 : Option (Grid 12) := box22839_4_gram48_run0Rows.map Grid.ofRows
private theorem box22839_4_gram48_run0_eq : (box22839_4_gram47_left.bind (run row22839Orientation.signs 12 0x649043909143605275327351435140518531325065405310)) = box22839_4_gram48_run0 := by decide +kernel

private theorem box22839_4_gram48_run : box22839_4_gram47_left.bind (run row22839Orientation.signs 12 0x649043909143605275327351435140518531325065405310) = box22839_4_gram48_run0 :=
  box22839_4_gram48_run0_eq

private def box22839_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram48_run0 0 0 4 5 (148404723006707) false).map Grid.toRows)
private def box22839_4_gram48_left : Option (Grid 12) := box22839_4_gram48_leftRows.map Grid.ofRows
private theorem box22839_4_gram48_left_eq : splitChild? row22839Orientation.signs box22839_4_gram48_run0 0 0 4 5 (148404723006707) false = box22839_4_gram48_left := by decide +kernel

private def box22839_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram48_run0 0 0 4 5 (148404723006707) true).map Grid.toRows)
private def box22839_4_gram48_right : Option (Grid 12) := box22839_4_gram48_rightRows.map Grid.ofRows
private theorem box22839_4_gram48_right_eq : splitChild? row22839Orientation.signs box22839_4_gram48_run0 0 0 4 5 (148404723006707) true = box22839_4_gram48_right := by decide +kernel

private def box22839_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram48_left.bind (run row22839Orientation.signs 32 0x8043438280424281824084bab895b8a4b960b460b054b051b460b154b051b460b154b051b460b154b051b46084308095b154b0548271b051b4607194b15498539753b051b46084759754b15442534051954195402130))).map Grid.toRows)
private def box22839_4_gram49_run0 : Option (Grid 12) := box22839_4_gram49_run0Rows.map Grid.ofRows
private theorem box22839_4_gram49_run0_eq : (box22839_4_gram48_left.bind (run row22839Orientation.signs 32 0x8043438280424281824084bab895b8a4b960b460b054b051b460b154b051b460b154b051b460b154b051b46084308095b154b0548271b051b4607194b15498539753b051b46084759754b15442534051954195402130)) = box22839_4_gram49_run0 := by decide +kernel

private def box22839_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram49_run0.bind (run row22839Orientation.signs 11 0x8043438280424281824084bab895b8a4b960b460b054))).map Grid.toRows)
private def box22839_4_gram49_run32 : Option (Grid 12) := box22839_4_gram49_run32Rows.map Grid.ofRows
private theorem box22839_4_gram49_run32_eq : (box22839_4_gram49_run0.bind (run row22839Orientation.signs 11 0x8043438280424281824084bab895b8a4b960b460b054)) = box22839_4_gram49_run32 := by decide +kernel

private theorem box22839_4_gram49_run : box22839_4_gram48_left.bind (run row22839Orientation.signs 43 0x8043438280424281824084bab895b8a4b960b460b054b051b460b154b051b460b154b051b460b154b051b46084308095b154b0548271b051b4607194b15498539753b051b46084759754b15442534051954195402130) = box22839_4_gram49_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x8043438280424281824084bab895b8a4b960b460b054b051b460b154b051b460b154b051b460b154b051b46084308095b154b0548271b051b4607194b15498539753b051b46084759754b15442534051954195402130 box22839_4_gram49_run0_eq (box22839_4_gram49_run32_eq)

def box22839_4_gram49 : Tree 12 := .close 43 0x8043438280424281824084bab895b8a4b960b460b054b051b460b154b051b460b154b051b460b154b051b46084308095b154b0548271b051b4607194b15498539753b051b46084759754b15442534051954195402130
private theorem box22839_4_gram49_checked : box22839_4_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram49_run (by decide +kernel)

private def box22839_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram48_right.bind (run row22839Orientation.signs 32 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6a6b5a0839853425385719541a640a54080a471949754a054a08397539540654032408430a598a398a09580958475a35498534253914343514051a54195419540))).map Grid.toRows)
private def box22839_4_gram50_run0 : Option (Grid 12) := box22839_4_gram50_run0Rows.map Grid.ofRows
private theorem box22839_4_gram50_run0_eq : (box22839_4_gram48_right.bind (run row22839Orientation.signs 32 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6a6b5a0839853425385719541a640a54080a471949754a054a08397539540654032408430a598a398a09580958475a35498534253914343514051a54195419540)) = box22839_4_gram50_run0 := by decide +kernel

private def box22839_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram50_run0.bind (run row22839Orientation.signs 20 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6))).map Grid.toRows)
private def box22839_4_gram50_run32 : Option (Grid 12) := box22839_4_gram50_run32Rows.map Grid.ofRows
private theorem box22839_4_gram50_run32_eq : (box22839_4_gram50_run0.bind (run row22839Orientation.signs 20 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6)) = box22839_4_gram50_run32 := by decide +kernel

private theorem box22839_4_gram50_run : box22839_4_gram48_right.bind (run row22839Orientation.signs 52 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6a6b5a0839853425385719541a640a54080a471949754a054a08397539540654032408430a598a398a09580958475a35498534253914343514051a54195419540) = box22839_4_gram50_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6a6b5a0839853425385719541a640a54080a471949754a054a08397539540654032408430a598a398a09580958475a35498534253914343514051a54195419540 box22839_4_gram50_run0_eq (box22839_4_gram50_run32_eq)

def box22839_4_gram50 : Tree 12 := .close 52 0x84a6a6b586958495867585a48693985376526352753284519560a640a5403240843065ba85a9a5b6a6b5a0839853425385719541a640a54080a471949754a054a08397539540654032408430a598a398a09580958475a35498534253914343514051a54195419540
private theorem box22839_4_gram50_checked : box22839_4_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram50_run (by decide +kernel)

def box22839_4_gram48 : Tree 12 := .split 12 0x649043909143605275327351435140518531325065405310 4 5 (148404723006707) box22839_4_gram49 box22839_4_gram50
private theorem box22839_4_gram48_checked : box22839_4_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram48_run box22839_4_gram48_left_eq box22839_4_gram48_right_eq box22839_4_gram49_checked box22839_4_gram50_checked

private def box22839_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram47_right.bind (run row22839Orientation.signs 8 0x32404390634042539143904343515310))).map Grid.toRows)
private def box22839_4_gram51_run0 : Option (Grid 12) := box22839_4_gram51_run0Rows.map Grid.ofRows
private theorem box22839_4_gram51_run0_eq : (box22839_4_gram47_right.bind (run row22839Orientation.signs 8 0x32404390634042539143904343515310)) = box22839_4_gram51_run0 := by decide +kernel

private theorem box22839_4_gram51_run : box22839_4_gram47_right.bind (run row22839Orientation.signs 8 0x32404390634042539143904343515310) = box22839_4_gram51_run0 :=
  box22839_4_gram51_run0_eq

private def box22839_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram51_run0 0 0 4 5 (148404723006707) false).map Grid.toRows)
private def box22839_4_gram51_left : Option (Grid 12) := box22839_4_gram51_leftRows.map Grid.ofRows
private theorem box22839_4_gram51_left_eq : splitChild? row22839Orientation.signs box22839_4_gram51_run0 0 0 4 5 (148404723006707) false = box22839_4_gram51_left := by decide +kernel

private def box22839_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram51_run0 0 0 4 5 (148404723006707) true).map Grid.toRows)
private def box22839_4_gram51_right : Option (Grid 12) := box22839_4_gram51_rightRows.map Grid.ofRows
private theorem box22839_4_gram51_right_eq : splitChild? row22839Orientation.signs box22839_4_gram51_run0 0 0 4 5 (148404723006707) true = box22839_4_gram51_right := by decide +kernel

private def box22839_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram51_left.bind (run row22839Orientation.signs 9 0x3240b9a6a640a09565934253435140519541))).map Grid.toRows)
private def box22839_4_gram52_run0 : Option (Grid 12) := box22839_4_gram52_run0Rows.map Grid.ofRows
private theorem box22839_4_gram52_run0_eq : (box22839_4_gram51_left.bind (run row22839Orientation.signs 9 0x3240b9a6a640a09565934253435140519541)) = box22839_4_gram52_run0 := by decide +kernel

private theorem box22839_4_gram52_run : box22839_4_gram51_left.bind (run row22839Orientation.signs 9 0x3240b9a6a640a09565934253435140519541) = box22839_4_gram52_run0 :=
  box22839_4_gram52_run0_eq

private def box22839_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram52_run0 0 0 0 5 (194864191504419) false).map Grid.toRows)
private def box22839_4_gram52_left : Option (Grid 12) := box22839_4_gram52_leftRows.map Grid.ofRows
private theorem box22839_4_gram52_left_eq : splitChild? row22839Orientation.signs box22839_4_gram52_run0 0 0 0 5 (194864191504419) false = box22839_4_gram52_left := by decide +kernel

private def box22839_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram52_run0 0 0 0 5 (194864191504419) true).map Grid.toRows)
private def box22839_4_gram52_right : Option (Grid 12) := box22839_4_gram52_rightRows.map Grid.ofRows
private theorem box22839_4_gram52_right_eq : splitChild? row22839Orientation.signs box22839_4_gram52_run0 0 0 0 5 (194864191504419) true = box22839_4_gram52_right := by decide +kernel

private def box22839_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram52_left.bind (run row22839Orientation.signs 27 0x65baa5b6a6b565936352a640a540a0546593a083635295416490a598a398a0958095a354659398539543914390436052435140515310))).map Grid.toRows)
private def box22839_4_gram53_run0 : Option (Grid 12) := box22839_4_gram53_run0Rows.map Grid.ofRows
private theorem box22839_4_gram53_run0_eq : (box22839_4_gram52_left.bind (run row22839Orientation.signs 27 0x65baa5b6a6b565936352a640a540a0546593a083635295416490a598a398a0958095a354659398539543914390436052435140515310)) = box22839_4_gram53_run0 := by decide +kernel

private theorem box22839_4_gram53_run : box22839_4_gram52_left.bind (run row22839Orientation.signs 27 0x65baa5b6a6b565936352a640a540a0546593a083635295416490a598a398a0958095a354659398539543914390436052435140515310) = box22839_4_gram53_run0 :=
  box22839_4_gram53_run0_eq

def box22839_4_gram53 : Tree 12 := .close 27 0x65baa5b6a6b565936352a640a540a0546593a083635295416490a598a398a0958095a354659398539543914390436052435140515310
private theorem box22839_4_gram53_checked : box22839_4_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram53_run (by decide +kernel)

private def box22839_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram52_right.bind (run row22839Orientation.signs 32 0xb095b0a4a083954390434390b960b460a398b095a3548093985395439043b0526042853282716490439032404395b295925342532153954390434351405121505310))).map Grid.toRows)
private def box22839_4_gram54_run0 : Option (Grid 12) := box22839_4_gram54_run0Rows.map Grid.ofRows
private theorem box22839_4_gram54_run0_eq : (box22839_4_gram52_right.bind (run row22839Orientation.signs 32 0xb095b0a4a083954390434390b960b460a398b095a3548093985395439043b0526042853282716490439032404395b295925342532153954390434351405121505310)) = box22839_4_gram54_run0 := by decide +kernel

private def box22839_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram54_run0.bind (run row22839Orientation.signs 1 0xb095))).map Grid.toRows)
private def box22839_4_gram54_run32 : Option (Grid 12) := box22839_4_gram54_run32Rows.map Grid.ofRows
private theorem box22839_4_gram54_run32_eq : (box22839_4_gram54_run0.bind (run row22839Orientation.signs 1 0xb095)) = box22839_4_gram54_run32 := by decide +kernel

private theorem box22839_4_gram54_run : box22839_4_gram52_right.bind (run row22839Orientation.signs 33 0xb095b0a4a083954390434390b960b460a398b095a3548093985395439043b0526042853282716490439032404395b295925342532153954390434351405121505310) = box22839_4_gram54_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0xb095b0a4a083954390434390b960b460a398b095a3548093985395439043b0526042853282716490439032404395b295925342532153954390434351405121505310 box22839_4_gram54_run0_eq (box22839_4_gram54_run32_eq)

def box22839_4_gram54 : Tree 12 := .close 33 0xb095b0a4a083954390434390b960b460a398b095a3548093985395439043b0526042853282716490439032404395b295925342532153954390434351405121505310
private theorem box22839_4_gram54_checked : box22839_4_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram54_run (by decide +kernel)

def box22839_4_gram52 : Tree 12 := .split 9 0x3240b9a6a640a09565934253435140519541 0 5 (194864191504419) box22839_4_gram53 box22839_4_gram54
private theorem box22839_4_gram52_checked : box22839_4_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram52_run box22839_4_gram52_left_eq box22839_4_gram52_right_eq box22839_4_gram53_checked box22839_4_gram54_checked

private def box22839_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram51_right.bind (run row22839Orientation.signs 32 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a0839853975342539143904363526042753285717351954153416490439063403240a39871949754a3546593809398539753425395439143904343514051a5419541))).map Grid.toRows)
private def box22839_4_gram55_run0 : Option (Grid 12) := box22839_4_gram55_run0Rows.map Grid.ofRows
private theorem box22839_4_gram55_run0_eq : (box22839_4_gram51_right.bind (run row22839Orientation.signs 32 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a0839853975342539143904363526042753285717351954153416490439063403240a39871949754a3546593809398539753425395439143904343514051a5419541)) = box22839_4_gram55_run0 := by decide +kernel

private def box22839_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram55_run0.bind (run row22839Orientation.signs 32 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a083))).map Grid.toRows)
private def box22839_4_gram55_run32 : Option (Grid 12) := box22839_4_gram55_run32Rows.map Grid.ofRows
private theorem box22839_4_gram55_run32_eq : (box22839_4_gram55_run0.bind (run row22839Orientation.signs 32 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a083)) = box22839_4_gram55_run32 := by decide +kernel

private theorem box22839_4_gram55_run : box22839_4_gram51_right.bind (run row22839Orientation.signs 64 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a0839853975342539143904363526042753285717351954153416490439063403240a39871949754a3546593809398539753425395439143904343514051a5419541) = box22839_4_gram55_run32 :=
  run_from_eq row22839Orientation.signs 32 32 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a0839853975342539143904363526042753285717351954153416490439063403240a39871949754a3546593809398539753425395439143904343514051a5419541 box22839_4_gram55_run0_eq (box22839_4_gram55_run32_eq)

def box22839_4_gram55 : Tree 12 := .close 64 0xa6b565936352a5419541a64065baa198a5b6a6b56593a08398539143635260428571a5419541534164904390a64063403240a398a1987194a35465938093a0839853975342539143904363526042753285717351954153416490439063403240a39871949754a3546593809398539753425395439143904343514051a5419541
private theorem box22839_4_gram55_checked : box22839_4_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram55_run (by decide +kernel)

def box22839_4_gram51 : Tree 12 := .split 8 0x32404390634042539143904343515310 4 5 (148404723006707) box22839_4_gram52 box22839_4_gram55
private theorem box22839_4_gram51_checked : box22839_4_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram51_run box22839_4_gram51_left_eq box22839_4_gram51_right_eq box22839_4_gram52_checked box22839_4_gram55_checked

def box22839_4_gram47 : Tree 12 := .split 2 0x43754051 0 5 (184093320335662) box22839_4_gram48 box22839_4_gram51
private theorem box22839_4_gram47_checked : box22839_4_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram47_run box22839_4_gram47_left_eq box22839_4_gram47_right_eq box22839_4_gram48_checked box22839_4_gram51_checked

def box22839_4_gram31 : Tree 12 := .split 0 0x0 4 5 (136958655073413) box22839_4_gram32 box22839_4_gram47
private theorem box22839_4_gram31_checked : box22839_4_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram31_run box22839_4_gram31_left_eq box22839_4_gram31_right_eq box22839_4_gram32_checked box22839_4_gram47_checked

def box22839_4_gram29 : Tree 12 := .split 0 0x0 0 5 (162551577998148) box22839_4_gram30 box22839_4_gram31
theorem box22839_4_gram29_checked : box22839_4_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram29_run box22839_4_gram29_left_eq box22839_4_gram29_right_eq box22839_4_gram30_checked box22839_4_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
