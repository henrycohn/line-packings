module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds

/-! # Gram checks for row 22839 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_6_gram31_run : box22839_6_gram30_left.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram30_left :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram30_left

private def box22839_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram30_left 0 0 0 5 (163466032778168) false).map Grid.toRows)
private def box22839_6_gram31_left : Option (Grid 12) := box22839_6_gram31_leftRows.map Grid.ofRows
private theorem box22839_6_gram31_left_eq : splitChild? row22839Orientation.signs box22839_6_gram30_left 0 0 0 5 (163466032778168) false = box22839_6_gram31_left := by decide +kernel

private def box22839_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram30_left 0 0 0 5 (163466032778168) true).map Grid.toRows)
private def box22839_6_gram31_right : Option (Grid 12) := box22839_6_gram31_rightRows.map Grid.ofRows
private theorem box22839_6_gram31_right_eq : splitChild? row22839Orientation.signs box22839_6_gram30_left 0 0 0 5 (163466032778168) true = box22839_6_gram31_right := by decide +kernel

private def box22839_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram31_left.bind (run row22839Orientation.signs 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22839_6_gram32_run0 : Option (Grid 12) := box22839_6_gram32_run0Rows.map Grid.ofRows
private theorem box22839_6_gram32_run0_eq : (box22839_6_gram31_left.bind (run row22839Orientation.signs 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150)) = box22839_6_gram32_run0 := by decide +kernel

private theorem box22839_6_gram32_run : box22839_6_gram31_left.bind (run row22839Orientation.signs 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150) = box22839_6_gram32_run0 :=
  box22839_6_gram32_run0_eq

def box22839_6_gram32 : Tree 12 := .close 25 0x3120215332515321215021305320321021535321502121502130532032105021215021303210502121502130321050212150
private theorem box22839_6_gram32_checked : box22839_6_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram32_run (by decide +kernel)

private theorem box22839_6_gram33_run : box22839_6_gram31_right.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram31_right :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram31_right

private def box22839_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram31_right 0 0 4 5 (138179019285479) false).map Grid.toRows)
private def box22839_6_gram33_left : Option (Grid 12) := box22839_6_gram33_leftRows.map Grid.ofRows
private theorem box22839_6_gram33_left_eq : splitChild? row22839Orientation.signs box22839_6_gram31_right 0 0 4 5 (138179019285479) false = box22839_6_gram33_left := by decide +kernel

private def box22839_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram31_right 0 0 4 5 (138179019285479) true).map Grid.toRows)
private def box22839_6_gram33_right : Option (Grid 12) := box22839_6_gram33_rightRows.map Grid.ofRows
private theorem box22839_6_gram33_right_eq : splitChild? row22839Orientation.signs box22839_6_gram31_right 0 0 4 5 (138179019285479) true = box22839_6_gram33_right := by decide +kernel

private def box22839_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram33_left.bind (run row22839Orientation.signs 4 0xb396635295416540))).map Grid.toRows)
private def box22839_6_gram34_run0 : Option (Grid 12) := box22839_6_gram34_run0Rows.map Grid.ofRows
private theorem box22839_6_gram34_run0_eq : (box22839_6_gram33_left.bind (run row22839Orientation.signs 4 0xb396635295416540)) = box22839_6_gram34_run0 := by decide +kernel

private theorem box22839_6_gram34_run : box22839_6_gram33_left.bind (run row22839Orientation.signs 4 0xb396635295416540) = box22839_6_gram34_run0 :=
  box22839_6_gram34_run0_eq

private def box22839_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram34_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22839_6_gram34_left : Option (Grid 12) := box22839_6_gram34_leftRows.map Grid.ofRows
private theorem box22839_6_gram34_left_eq : splitChild? row22839Orientation.signs box22839_6_gram34_run0 0 0 0 5 (184919983632605) false = box22839_6_gram34_left := by decide +kernel

private def box22839_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram34_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22839_6_gram34_right : Option (Grid 12) := box22839_6_gram34_rightRows.map Grid.ofRows
private theorem box22839_6_gram34_right_eq : splitChild? row22839Orientation.signs box22839_6_gram34_run0 0 0 0 5 (184919983632605) true = box22839_6_gram34_right := by decide +kernel

private def box22839_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram34_left.bind (run row22839Orientation.signs 12 0xb460b054b062b9a6b2656540649060524051853165405310))).map Grid.toRows)
private def box22839_6_gram35_run0 : Option (Grid 12) := box22839_6_gram35_run0Rows.map Grid.ofRows
private theorem box22839_6_gram35_run0_eq : (box22839_6_gram34_left.bind (run row22839Orientation.signs 12 0xb460b054b062b9a6b2656540649060524051853165405310)) = box22839_6_gram35_run0 := by decide +kernel

private theorem box22839_6_gram35_run : box22839_6_gram34_left.bind (run row22839Orientation.signs 12 0xb460b054b062b9a6b2656540649060524051853165405310) = box22839_6_gram35_run0 :=
  box22839_6_gram35_run0_eq

private def box22839_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram35_run0 0 0 4 5 (126813200085218) false).map Grid.toRows)
private def box22839_6_gram35_left : Option (Grid 12) := box22839_6_gram35_leftRows.map Grid.ofRows
private theorem box22839_6_gram35_left_eq : splitChild? row22839Orientation.signs box22839_6_gram35_run0 0 0 4 5 (126813200085218) false = box22839_6_gram35_left := by decide +kernel

private def box22839_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram35_run0 0 0 4 5 (126813200085218) true).map Grid.toRows)
private def box22839_6_gram35_right : Option (Grid 12) := box22839_6_gram35_rightRows.map Grid.ofRows
private theorem box22839_6_gram35_right_eq : splitChild? row22839Orientation.signs box22839_6_gram35_run0 0 0 4 5 (126813200085218) true = box22839_6_gram35_right := by decide +kernel

private def box22839_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram35_left.bind (run row22839Orientation.signs 16 0xb4858475b8a48574b8548541b46084bab895b0549853b960b46095408475b054))).map Grid.toRows)
private def box22839_6_gram36_run0 : Option (Grid 12) := box22839_6_gram36_run0Rows.map Grid.ofRows
private theorem box22839_6_gram36_run0_eq : (box22839_6_gram35_left.bind (run row22839Orientation.signs 16 0xb4858475b8a48574b8548541b46084bab895b0549853b960b46095408475b054)) = box22839_6_gram36_run0 := by decide +kernel

private theorem box22839_6_gram36_run : box22839_6_gram35_left.bind (run row22839Orientation.signs 16 0xb4858475b8a48574b8548541b46084bab895b0549853b960b46095408475b054) = box22839_6_gram36_run0 :=
  box22839_6_gram36_run0_eq

def box22839_6_gram36 : Tree 12 := .close 16 0xb4858475b8a48574b8548541b46084bab895b0549853b960b46095408475b054
private theorem box22839_6_gram36_checked : box22839_6_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram36_run (by decide +kernel)

private def box22839_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram35_right.bind (run row22839Orientation.signs 10 0x8574854184bab8959853b960b4609540b0544051))).map Grid.toRows)
private def box22839_6_gram37_run0 : Option (Grid 12) := box22839_6_gram37_run0Rows.map Grid.ofRows
private theorem box22839_6_gram37_run0_eq : (box22839_6_gram35_right.bind (run row22839Orientation.signs 10 0x8574854184bab8959853b960b4609540b0544051)) = box22839_6_gram37_run0 := by decide +kernel

private theorem box22839_6_gram37_run : box22839_6_gram35_right.bind (run row22839Orientation.signs 10 0x8574854184bab8959853b960b4609540b0544051) = box22839_6_gram37_run0 :=
  box22839_6_gram37_run0_eq

def box22839_6_gram37 : Tree 12 := .close 10 0x8574854184bab8959853b960b4609540b0544051
private theorem box22839_6_gram37_checked : box22839_6_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram37_run (by decide +kernel)

def box22839_6_gram35 : Tree 12 := .split 12 0xb460b054b062b9a6b2656540649060524051853165405310 4 5 (126813200085218) box22839_6_gram36 box22839_6_gram37
private theorem box22839_6_gram35_checked : box22839_6_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram35_run box22839_6_gram35_left_eq box22839_6_gram35_right_eq box22839_6_gram36_checked box22839_6_gram37_checked

private theorem box22839_6_gram38_run : box22839_6_gram34_right.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram34_right :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram34_right

private def box22839_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram34_right 0 0 4 5 (126813200085218) false).map Grid.toRows)
private def box22839_6_gram38_left : Option (Grid 12) := box22839_6_gram38_leftRows.map Grid.ofRows
private theorem box22839_6_gram38_left_eq : splitChild? row22839Orientation.signs box22839_6_gram34_right 0 0 4 5 (126813200085218) false = box22839_6_gram38_left := by decide +kernel

private def box22839_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram34_right 0 0 4 5 (126813200085218) true).map Grid.toRows)
private def box22839_6_gram38_right : Option (Grid 12) := box22839_6_gram38_rightRows.map Grid.ofRows
private theorem box22839_6_gram38_right_eq : splitChild? row22839Orientation.signs box22839_6_gram34_right 0 0 4 5 (126813200085218) true = box22839_6_gram38_right := by decide +kernel

private theorem box22839_6_gram39_run : box22839_6_gram38_left.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram38_left :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram38_left

private def box22839_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram38_left 0 0 0 5 (195646959059824) false).map Grid.toRows)
private def box22839_6_gram39_left : Option (Grid 12) := box22839_6_gram39_leftRows.map Grid.ofRows
private theorem box22839_6_gram39_left_eq : splitChild? row22839Orientation.signs box22839_6_gram38_left 0 0 0 5 (195646959059824) false = box22839_6_gram39_left := by decide +kernel

private def box22839_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram38_left 0 0 0 5 (195646959059824) true).map Grid.toRows)
private def box22839_6_gram39_right : Option (Grid 12) := box22839_6_gram39_rightRows.map Grid.ofRows
private theorem box22839_6_gram39_right_eq : splitChild? row22839Orientation.signs box22839_6_gram38_left 0 0 0 5 (195646959059824) true = box22839_6_gram39_right := by decide +kernel

private def box22839_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram39_left.bind (run row22839Orientation.signs 12 0xb062b2656540605265406490605240518531215065405310))).map Grid.toRows)
private def box22839_6_gram40_run0 : Option (Grid 12) := box22839_6_gram40_run0Rows.map Grid.ofRows
private theorem box22839_6_gram40_run0_eq : (box22839_6_gram39_left.bind (run row22839Orientation.signs 12 0xb062b2656540605265406490605240518531215065405310)) = box22839_6_gram40_run0 := by decide +kernel

private theorem box22839_6_gram40_run : box22839_6_gram39_left.bind (run row22839Orientation.signs 12 0xb062b2656540605265406490605240518531215065405310) = box22839_6_gram40_run0 :=
  box22839_6_gram40_run0_eq

private def box22839_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram40_run0 0 0 4 5 (121130290485088) false).map Grid.toRows)
private def box22839_6_gram40_left : Option (Grid 12) := box22839_6_gram40_leftRows.map Grid.ofRows
private theorem box22839_6_gram40_left_eq : splitChild? row22839Orientation.signs box22839_6_gram40_run0 0 0 4 5 (121130290485088) false = box22839_6_gram40_left := by decide +kernel

private def box22839_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram40_run0 0 0 4 5 (121130290485088) true).map Grid.toRows)
private def box22839_6_gram40_right : Option (Grid 12) := box22839_6_gram40_rightRows.map Grid.ofRows
private theorem box22839_6_gram40_right_eq : splitChild? row22839Orientation.signs box22839_6_gram40_run0 0 0 4 5 (121130290485088) true = box22839_6_gram40_right := by decide +kernel

private def box22839_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram40_left.bind (run row22839Orientation.signs 20 0x8043804284bab895b960b460b9a6b0549853b0628271b4609540b265715442534351405142506540))).map Grid.toRows)
private def box22839_6_gram41_run0 : Option (Grid 12) := box22839_6_gram41_run0Rows.map Grid.ofRows
private theorem box22839_6_gram41_run0_eq : (box22839_6_gram40_left.bind (run row22839Orientation.signs 20 0x8043804284bab895b960b460b9a6b0549853b0628271b4609540b265715442534351405142506540)) = box22839_6_gram41_run0 := by decide +kernel

private theorem box22839_6_gram41_run : box22839_6_gram40_left.bind (run row22839Orientation.signs 20 0x8043804284bab895b960b460b9a6b0549853b0628271b4609540b265715442534351405142506540) = box22839_6_gram41_run0 :=
  box22839_6_gram41_run0_eq

def box22839_6_gram41 : Tree 12 := .close 20 0x8043804284bab895b960b460b9a6b0549853b0628271b4609540b265715442534351405142506540
private theorem box22839_6_gram41_checked : box22839_6_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram41_run (by decide +kernel)

private def box22839_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram40_right.bind (run row22839Orientation.signs 19 0x8043804284bab895b960b460b9a6b0549853b04382719541b460b3544253914343514051b460))).map Grid.toRows)
private def box22839_6_gram42_run0 : Option (Grid 12) := box22839_6_gram42_run0Rows.map Grid.ofRows
private theorem box22839_6_gram42_run0_eq : (box22839_6_gram40_right.bind (run row22839Orientation.signs 19 0x8043804284bab895b960b460b9a6b0549853b04382719541b460b3544253914343514051b460)) = box22839_6_gram42_run0 := by decide +kernel

private theorem box22839_6_gram42_run : box22839_6_gram40_right.bind (run row22839Orientation.signs 19 0x8043804284bab895b960b460b9a6b0549853b04382719541b460b3544253914343514051b460) = box22839_6_gram42_run0 :=
  box22839_6_gram42_run0_eq

def box22839_6_gram42 : Tree 12 := .close 19 0x8043804284bab895b960b460b9a6b0549853b04382719541b460b3544253914343514051b460
private theorem box22839_6_gram42_checked : box22839_6_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram42_run (by decide +kernel)

def box22839_6_gram40 : Tree 12 := .split 12 0xb062b2656540605265406490605240518531215065405310 4 5 (121130290485088) box22839_6_gram41 box22839_6_gram42
private theorem box22839_6_gram40_checked : box22839_6_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram40_run box22839_6_gram40_left_eq box22839_6_gram40_right_eq box22839_6_gram41_checked box22839_6_gram42_checked

private def box22839_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram39_right.bind (run row22839Orientation.signs 5 0xb9a69143435121505310))).map Grid.toRows)
private def box22839_6_gram43_run0 : Option (Grid 12) := box22839_6_gram43_run0Rows.map Grid.ofRows
private theorem box22839_6_gram43_run0_eq : (box22839_6_gram39_right.bind (run row22839Orientation.signs 5 0xb9a69143435121505310)) = box22839_6_gram43_run0 := by decide +kernel

private theorem box22839_6_gram43_run : box22839_6_gram39_right.bind (run row22839Orientation.signs 5 0xb9a69143435121505310) = box22839_6_gram43_run0 :=
  box22839_6_gram43_run0_eq

private def box22839_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram43_run0 0 0 4 5 (121130290485088) false).map Grid.toRows)
private def box22839_6_gram43_left : Option (Grid 12) := box22839_6_gram43_leftRows.map Grid.ofRows
private theorem box22839_6_gram43_left_eq : splitChild? row22839Orientation.signs box22839_6_gram43_run0 0 0 4 5 (121130290485088) false = box22839_6_gram43_left := by decide +kernel

private def box22839_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram43_run0 0 0 4 5 (121130290485088) true).map Grid.toRows)
private def box22839_6_gram43_right : Option (Grid 12) := box22839_6_gram43_rightRows.map Grid.ofRows
private theorem box22839_6_gram43_right_eq : splitChild? row22839Orientation.signs box22839_6_gram43_run0 0 0 4 5 (121130290485088) true = box22839_6_gram43_right := by decide +kernel

private def box22839_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram43_left.bind (run row22839Orientation.signs 2 0xb3544351))).map Grid.toRows)
private def box22839_6_gram44_run0 : Option (Grid 12) := box22839_6_gram44_run0Rows.map Grid.ofRows
private theorem box22839_6_gram44_run0_eq : (box22839_6_gram43_left.bind (run row22839Orientation.signs 2 0xb3544351)) = box22839_6_gram44_run0 := by decide +kernel

private theorem box22839_6_gram44_run : box22839_6_gram43_left.bind (run row22839Orientation.signs 2 0xb3544351) = box22839_6_gram44_run0 :=
  box22839_6_gram44_run0_eq

private def box22839_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram44_run0 0 0 0 5 (201010446773433) false).map Grid.toRows)
private def box22839_6_gram44_left : Option (Grid 12) := box22839_6_gram44_leftRows.map Grid.ofRows
private theorem box22839_6_gram44_left_eq : splitChild? row22839Orientation.signs box22839_6_gram44_run0 0 0 0 5 (201010446773433) false = box22839_6_gram44_left := by decide +kernel

private def box22839_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram44_run0 0 0 0 5 (201010446773433) true).map Grid.toRows)
private def box22839_6_gram44_right : Option (Grid 12) := box22839_6_gram44_rightRows.map Grid.ofRows
private theorem box22839_6_gram44_right_eq : splitChild? row22839Orientation.signs box22839_6_gram44_run0 0 0 0 5 (201010446773433) true = box22839_6_gram44_right := by decide +kernel

private def box22839_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram44_left.bind (run row22839Orientation.signs 25 0x84bab4a8b895b8a49853853284328271b960b460425095407154b0549543b043605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_6_gram45_run0 : Option (Grid 12) := box22839_6_gram45_run0Rows.map Grid.ofRows
private theorem box22839_6_gram45_run0_eq : (box22839_6_gram44_left.bind (run row22839Orientation.signs 25 0x84bab4a8b895b8a49853853284328271b960b460425095407154b0549543b043605275327351435140513250215065405310)) = box22839_6_gram45_run0 := by decide +kernel

private theorem box22839_6_gram45_run : box22839_6_gram44_left.bind (run row22839Orientation.signs 25 0x84bab4a8b895b8a49853853284328271b960b460425095407154b0549543b043605275327351435140513250215065405310) = box22839_6_gram45_run0 :=
  box22839_6_gram45_run0_eq

def box22839_6_gram45 : Tree 12 := .close 25 0x84bab4a8b895b8a49853853284328271b960b460425095407154b0549543b043605275327351435140513250215065405310
private theorem box22839_6_gram45_checked : box22839_6_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram45_run (by decide +kernel)

private def box22839_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram44_right.bind (run row22839Orientation.signs 20 0x84bab895b8a484328271b960b46084303210b0957154b054985342539543b0434351405121505310))).map Grid.toRows)
private def box22839_6_gram46_run0 : Option (Grid 12) := box22839_6_gram46_run0Rows.map Grid.ofRows
private theorem box22839_6_gram46_run0_eq : (box22839_6_gram44_right.bind (run row22839Orientation.signs 20 0x84bab895b8a484328271b960b46084303210b0957154b054985342539543b0434351405121505310)) = box22839_6_gram46_run0 := by decide +kernel

private theorem box22839_6_gram46_run : box22839_6_gram44_right.bind (run row22839Orientation.signs 20 0x84bab895b8a484328271b960b46084303210b0957154b054985342539543b0434351405121505310) = box22839_6_gram46_run0 :=
  box22839_6_gram46_run0_eq

def box22839_6_gram46 : Tree 12 := .close 20 0x84bab895b8a484328271b960b46084303210b0957154b054985342539543b0434351405121505310
private theorem box22839_6_gram46_checked : box22839_6_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram46_run (by decide +kernel)

def box22839_6_gram44 : Tree 12 := .split 2 0xb3544351 0 5 (201010446773433) box22839_6_gram45 box22839_6_gram46
private theorem box22839_6_gram44_checked : box22839_6_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram44_run box22839_6_gram44_left_eq box22839_6_gram44_right_eq box22839_6_gram45_checked box22839_6_gram46_checked

private def box22839_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram43_right.bind (run row22839Orientation.signs 23 0x84328241824084bab89580328271b960b460b095b05498534253b04364903240b495b35442539543435140519541))).map Grid.toRows)
private def box22839_6_gram47_run0 : Option (Grid 12) := box22839_6_gram47_run0Rows.map Grid.ofRows
private theorem box22839_6_gram47_run0_eq : (box22839_6_gram43_right.bind (run row22839Orientation.signs 23 0x84328241824084bab89580328271b960b460b095b05498534253b04364903240b495b35442539543435140519541)) = box22839_6_gram47_run0 := by decide +kernel

private theorem box22839_6_gram47_run : box22839_6_gram43_right.bind (run row22839Orientation.signs 23 0x84328241824084bab89580328271b960b460b095b05498534253b04364903240b495b35442539543435140519541) = box22839_6_gram47_run0 :=
  box22839_6_gram47_run0_eq

def box22839_6_gram47 : Tree 12 := .close 23 0x84328241824084bab89580328271b960b460b095b05498534253b04364903240b495b35442539543435140519541
private theorem box22839_6_gram47_checked : box22839_6_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram47_run (by decide +kernel)

def box22839_6_gram43 : Tree 12 := .split 5 0xb9a69143435121505310 4 5 (121130290485088) box22839_6_gram44 box22839_6_gram47
private theorem box22839_6_gram43_checked : box22839_6_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram43_run box22839_6_gram43_left_eq box22839_6_gram43_right_eq box22839_6_gram44_checked box22839_6_gram47_checked

def box22839_6_gram39 : Tree 12 := .split 0 0x0 0 5 (195646959059824) box22839_6_gram40 box22839_6_gram43
private theorem box22839_6_gram39_checked : box22839_6_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram39_run box22839_6_gram39_left_eq box22839_6_gram39_right_eq box22839_6_gram40_checked box22839_6_gram43_checked

private theorem box22839_6_gram48_run : box22839_6_gram38_right.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram38_right :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram38_right

private def box22839_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram38_right 0 0 0 5 (195646959059824) false).map Grid.toRows)
private def box22839_6_gram48_left : Option (Grid 12) := box22839_6_gram48_leftRows.map Grid.ofRows
private theorem box22839_6_gram48_left_eq : splitChild? row22839Orientation.signs box22839_6_gram38_right 0 0 0 5 (195646959059824) false = box22839_6_gram48_left := by decide +kernel

private def box22839_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram38_right 0 0 0 5 (195646959059824) true).map Grid.toRows)
private def box22839_6_gram48_right : Option (Grid 12) := box22839_6_gram48_rightRows.map Grid.ofRows
private theorem box22839_6_gram48_right_eq : splitChild? row22839Orientation.signs box22839_6_gram38_right 0 0 0 5 (195646959059824) true = box22839_6_gram48_right := by decide +kernel

private def box22839_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram48_left.bind (run row22839Orientation.signs 8 0xb3546052435185313250215065405310))).map Grid.toRows)
private def box22839_6_gram49_run0 : Option (Grid 12) := box22839_6_gram49_run0Rows.map Grid.ofRows
private theorem box22839_6_gram49_run0_eq : (box22839_6_gram48_left.bind (run row22839Orientation.signs 8 0xb3546052435185313250215065405310)) = box22839_6_gram49_run0 := by decide +kernel

private theorem box22839_6_gram49_run : box22839_6_gram48_left.bind (run row22839Orientation.signs 8 0xb3546052435185313250215065405310) = box22839_6_gram49_run0 :=
  box22839_6_gram49_run0_eq

private def box22839_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram49_run0 0 0 4 5 (132496109685348) false).map Grid.toRows)
private def box22839_6_gram49_left : Option (Grid 12) := box22839_6_gram49_leftRows.map Grid.ofRows
private theorem box22839_6_gram49_left_eq : splitChild? row22839Orientation.signs box22839_6_gram49_run0 0 0 4 5 (132496109685348) false = box22839_6_gram49_left := by decide +kernel

private def box22839_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram49_run0 0 0 4 5 (132496109685348) true).map Grid.toRows)
private def box22839_6_gram49_right : Option (Grid 12) := box22839_6_gram49_rightRows.map Grid.ofRows
private theorem box22839_6_gram49_right_eq : splitChild? row22839Orientation.signs box22839_6_gram49_run0 0 0 4 5 (132496109685348) true = box22839_6_gram49_right := by decide +kernel

private def box22839_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram49_left.bind (run row22839Orientation.signs 22 0x84328241824084bab895b960b460b9a6b0549853b0438032827195416490b460b35442539143b04343514051))).map Grid.toRows)
private def box22839_6_gram50_run0 : Option (Grid 12) := box22839_6_gram50_run0Rows.map Grid.ofRows
private theorem box22839_6_gram50_run0_eq : (box22839_6_gram49_left.bind (run row22839Orientation.signs 22 0x84328241824084bab895b960b460b9a6b0549853b0438032827195416490b460b35442539143b04343514051)) = box22839_6_gram50_run0 := by decide +kernel

private theorem box22839_6_gram50_run : box22839_6_gram49_left.bind (run row22839Orientation.signs 22 0x84328241824084bab895b960b460b9a6b0549853b0438032827195416490b460b35442539143b04343514051) = box22839_6_gram50_run0 :=
  box22839_6_gram50_run0_eq

def box22839_6_gram50 : Tree 12 := .close 22 0x84328241824084bab895b960b460b9a6b0549853b0438032827195416490b460b35442539143b04343514051
private theorem box22839_6_gram50_checked : box22839_6_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram50_run (by decide +kernel)

private def box22839_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram49_right.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960b460a640a5406540a598a398b9a680957194b054a08398539753b04375329541a0416490b460a39880959754b354a354a15495439143b0439043435140519540))).map Grid.toRows)
private def box22839_6_gram51_run0 : Option (Grid 12) := box22839_6_gram51_run0Rows.map Grid.ofRows
private theorem box22839_6_gram51_run0_eq : (box22839_6_gram49_right.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960b460a640a5406540a598a398b9a680957194b054a08398539753b04375329541a0416490b460a39880959754b354a354a15495439143b0439043435140519540)) = box22839_6_gram51_run0 := by decide +kernel

private def box22839_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram51_run0.bind (run row22839Orientation.signs 13 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960))).map Grid.toRows)
private def box22839_6_gram51_run32 : Option (Grid 12) := box22839_6_gram51_run32Rows.map Grid.ofRows
private theorem box22839_6_gram51_run32_eq : (box22839_6_gram51_run0.bind (run row22839Orientation.signs 13 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960)) = box22839_6_gram51_run32 := by decide +kernel

private theorem box22839_6_gram51_run : box22839_6_gram49_right.bind (run row22839Orientation.signs 45 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960b460a640a5406540a598a398b9a680957194b054a08398539753b04375329541a0416490b460a39880959754b354a354a15495439143b0439043435140519540) = box22839_6_gram51_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960b460a640a5406540a598a398b9a680957194b054a08398539753b04375329541a0416490b460a39880959754b354a354a15495439143b0439043435140519540 box22839_6_gram51_run0_eq (box22839_6_gram51_run32_eq)

def box22839_6_gram51 : Tree 12 := .close 45 0x843084bab8a980a9a0b6a6b5b895b095b0a4a08398538571b960b460a640a5406540a598a398b9a680957194b054a08398539753b04375329541a0416490b460a39880959754b354a354a15495439143b0439043435140519540
private theorem box22839_6_gram51_checked : box22839_6_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram51_run (by decide +kernel)

def box22839_6_gram49 : Tree 12 := .split 8 0xb3546052435185313250215065405310 4 5 (132496109685348) box22839_6_gram50 box22839_6_gram51
private theorem box22839_6_gram49_checked : box22839_6_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram49_run box22839_6_gram49_left_eq box22839_6_gram49_right_eq box22839_6_gram50_checked box22839_6_gram51_checked

private def box22839_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram48_right.bind (run row22839Orientation.signs 5 0xb9a69143435132505310))).map Grid.toRows)
private def box22839_6_gram52_run0 : Option (Grid 12) := box22839_6_gram52_run0Rows.map Grid.ofRows
private theorem box22839_6_gram52_run0_eq : (box22839_6_gram48_right.bind (run row22839Orientation.signs 5 0xb9a69143435132505310)) = box22839_6_gram52_run0 := by decide +kernel

private theorem box22839_6_gram52_run : box22839_6_gram48_right.bind (run row22839Orientation.signs 5 0xb9a69143435132505310) = box22839_6_gram52_run0 :=
  box22839_6_gram52_run0_eq

private def box22839_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram52_run0 0 0 4 5 (132496109685348) false).map Grid.toRows)
private def box22839_6_gram52_left : Option (Grid 12) := box22839_6_gram52_leftRows.map Grid.ofRows
private theorem box22839_6_gram52_left_eq : splitChild? row22839Orientation.signs box22839_6_gram52_run0 0 0 4 5 (132496109685348) false = box22839_6_gram52_left := by decide +kernel

private def box22839_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram52_run0 0 0 4 5 (132496109685348) true).map Grid.toRows)
private def box22839_6_gram52_right : Option (Grid 12) := box22839_6_gram52_rightRows.map Grid.ofRows
private theorem box22839_6_gram52_right_eq : splitChild? row22839Orientation.signs box22839_6_gram52_run0 0 0 4 5 (132496109685348) true = box22839_6_gram52_right := by decide +kernel

private def box22839_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram52_left.bind (run row22839Orientation.signs 22 0x84328240843084bab8a9b89580328271b960b460b095b054985342532153b0433240b3544253435140519541))).map Grid.toRows)
private def box22839_6_gram53_run0 : Option (Grid 12) := box22839_6_gram53_run0Rows.map Grid.ofRows
private theorem box22839_6_gram53_run0_eq : (box22839_6_gram52_left.bind (run row22839Orientation.signs 22 0x84328240843084bab8a9b89580328271b960b460b095b054985342532153b0433240b3544253435140519541)) = box22839_6_gram53_run0 := by decide +kernel

private theorem box22839_6_gram53_run : box22839_6_gram52_left.bind (run row22839Orientation.signs 22 0x84328240843084bab8a9b89580328271b960b460b095b054985342532153b0433240b3544253435140519541) = box22839_6_gram53_run0 :=
  box22839_6_gram53_run0_eq

def box22839_6_gram53 : Tree 12 := .close 22 0x84328240843084bab8a9b89580328271b960b460b095b054985342532153b0433240b3544253435140519541
private theorem box22839_6_gram53_checked : box22839_6_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram53_run (by decide +kernel)

private def box22839_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram52_right.bind (run row22839Orientation.signs 27 0x84bab8a9b895985385328271b960b46032408430b095b054809398532153b05260426490b495b2959253425395439043435140519541))).map Grid.toRows)
private def box22839_6_gram54_run0 : Option (Grid 12) := box22839_6_gram54_run0Rows.map Grid.ofRows
private theorem box22839_6_gram54_run0_eq : (box22839_6_gram52_right.bind (run row22839Orientation.signs 27 0x84bab8a9b895985385328271b960b46032408430b095b054809398532153b05260426490b495b2959253425395439043435140519541)) = box22839_6_gram54_run0 := by decide +kernel

private theorem box22839_6_gram54_run : box22839_6_gram52_right.bind (run row22839Orientation.signs 27 0x84bab8a9b895985385328271b960b46032408430b095b054809398532153b05260426490b495b2959253425395439043435140519541) = box22839_6_gram54_run0 :=
  box22839_6_gram54_run0_eq

def box22839_6_gram54 : Tree 12 := .close 27 0x84bab8a9b895985385328271b960b46032408430b095b054809398532153b05260426490b495b2959253425395439043435140519541
private theorem box22839_6_gram54_checked : box22839_6_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram54_run (by decide +kernel)

def box22839_6_gram52 : Tree 12 := .split 5 0xb9a69143435132505310 4 5 (132496109685348) box22839_6_gram53 box22839_6_gram54
private theorem box22839_6_gram52_checked : box22839_6_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram52_run box22839_6_gram52_left_eq box22839_6_gram52_right_eq box22839_6_gram53_checked box22839_6_gram54_checked

def box22839_6_gram48 : Tree 12 := .split 0 0x0 0 5 (195646959059824) box22839_6_gram49 box22839_6_gram52
private theorem box22839_6_gram48_checked : box22839_6_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram48_run box22839_6_gram48_left_eq box22839_6_gram48_right_eq box22839_6_gram49_checked box22839_6_gram52_checked

def box22839_6_gram38 : Tree 12 := .split 0 0x0 4 5 (126813200085218) box22839_6_gram39 box22839_6_gram48
private theorem box22839_6_gram38_checked : box22839_6_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram38_run box22839_6_gram38_left_eq box22839_6_gram38_right_eq box22839_6_gram39_checked box22839_6_gram48_checked

def box22839_6_gram34 : Tree 12 := .split 4 0xb396635295416540 0 5 (184919983632605) box22839_6_gram35 box22839_6_gram38
private theorem box22839_6_gram34_checked : box22839_6_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram34_run box22839_6_gram34_left_eq box22839_6_gram34_right_eq box22839_6_gram35_checked box22839_6_gram38_checked

private def box22839_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram33_right.bind (run row22839Orientation.signs 2 0x43754051))).map Grid.toRows)
private def box22839_6_gram55_run0 : Option (Grid 12) := box22839_6_gram55_run0Rows.map Grid.ofRows
private theorem box22839_6_gram55_run0_eq : (box22839_6_gram33_right.bind (run row22839Orientation.signs 2 0x43754051)) = box22839_6_gram55_run0 := by decide +kernel

private theorem box22839_6_gram55_run : box22839_6_gram33_right.bind (run row22839Orientation.signs 2 0x43754051) = box22839_6_gram55_run0 :=
  box22839_6_gram55_run0_eq

private def box22839_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram55_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22839_6_gram55_left : Option (Grid 12) := box22839_6_gram55_leftRows.map Grid.ofRows
private theorem box22839_6_gram55_left_eq : splitChild? row22839Orientation.signs box22839_6_gram55_run0 0 0 0 5 (184919983632605) false = box22839_6_gram55_left := by decide +kernel

private def box22839_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram55_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22839_6_gram55_right : Option (Grid 12) := box22839_6_gram55_rightRows.map Grid.ofRows
private theorem box22839_6_gram55_right_eq : splitChild? row22839Orientation.signs box22839_6_gram55_run0 0 0 0 5 (184919983632605) true = box22839_6_gram55_right := by decide +kernel

private def box22839_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram55_left.bind (run row22839Orientation.signs 5 0x64906052853165405310))).map Grid.toRows)
private def box22839_6_gram56_run0 : Option (Grid 12) := box22839_6_gram56_run0Rows.map Grid.ofRows
private theorem box22839_6_gram56_run0_eq : (box22839_6_gram55_left.bind (run row22839Orientation.signs 5 0x64906052853165405310)) = box22839_6_gram56_run0 := by decide +kernel

private theorem box22839_6_gram56_run : box22839_6_gram55_left.bind (run row22839Orientation.signs 5 0x64906052853165405310) = box22839_6_gram56_run0 :=
  box22839_6_gram56_run0_eq

private def box22839_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram56_run0 0 0 4 5 (149544838485739) false).map Grid.toRows)
private def box22839_6_gram56_left : Option (Grid 12) := box22839_6_gram56_leftRows.map Grid.ofRows
private theorem box22839_6_gram56_left_eq : splitChild? row22839Orientation.signs box22839_6_gram56_run0 0 0 4 5 (149544838485739) false = box22839_6_gram56_left := by decide +kernel

private def box22839_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram56_run0 0 0 4 5 (149544838485739) true).map Grid.toRows)
private def box22839_6_gram56_right : Option (Grid 12) := box22839_6_gram56_rightRows.map Grid.ofRows
private theorem box22839_6_gram56_right_eq : splitChild? row22839Orientation.signs box22839_6_gram56_run0 0 0 4 5 (149544838485739) true = box22839_6_gram56_right := by decide +kernel

private def box22839_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram56_left.bind (run row22839Orientation.signs 8 0xb054b051b154b460b051b154b4604051))).map Grid.toRows)
private def box22839_6_gram57_run0 : Option (Grid 12) := box22839_6_gram57_run0Rows.map Grid.ofRows
private theorem box22839_6_gram57_run0_eq : (box22839_6_gram56_left.bind (run row22839Orientation.signs 8 0xb054b051b154b460b051b154b4604051)) = box22839_6_gram57_run0 := by decide +kernel

private theorem box22839_6_gram57_run : box22839_6_gram56_left.bind (run row22839Orientation.signs 8 0xb054b051b154b460b051b154b4604051) = box22839_6_gram57_run0 :=
  box22839_6_gram57_run0_eq

private def box22839_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram57_run0 0 0 0 5 (174193008205386) false).map Grid.toRows)
private def box22839_6_gram57_left : Option (Grid 12) := box22839_6_gram57_leftRows.map Grid.ofRows
private theorem box22839_6_gram57_left_eq : splitChild? row22839Orientation.signs box22839_6_gram57_run0 0 0 0 5 (174193008205386) false = box22839_6_gram57_left := by decide +kernel

private def box22839_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram57_run0 0 0 0 5 (174193008205386) true).map Grid.toRows)
private def box22839_6_gram57_right : Option (Grid 12) := box22839_6_gram57_rightRows.map Grid.ofRows
private theorem box22839_6_gram57_right_eq : splitChild? row22839Orientation.signs box22839_6_gram57_run0 0 0 0 5 (174193008205386) true = box22839_6_gram57_right := by decide +kernel

private def box22839_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram57_left.bind (run row22839Orientation.signs 26 0xb098b09698b5b895b985b8a4b85498538532b960b4609540843032108475b0548053605282714351805140518531b46021505310))).map Grid.toRows)
private def box22839_6_gram58_run0 : Option (Grid 12) := box22839_6_gram58_run0Rows.map Grid.ofRows
private theorem box22839_6_gram58_run0_eq : (box22839_6_gram57_left.bind (run row22839Orientation.signs 26 0xb098b09698b5b895b985b8a4b85498538532b960b4609540843032108475b0548053605282714351805140518531b46021505310)) = box22839_6_gram58_run0 := by decide +kernel

private theorem box22839_6_gram58_run : box22839_6_gram57_left.bind (run row22839Orientation.signs 26 0xb098b09698b5b895b985b8a4b85498538532b960b4609540843032108475b0548053605282714351805140518531b46021505310) = box22839_6_gram58_run0 :=
  box22839_6_gram58_run0_eq

def box22839_6_gram58 : Tree 12 := .close 26 0xb098b09698b5b895b985b8a4b85498538532b960b4609540843032108475b0548053605282714351805140518531b46021505310
private theorem box22839_6_gram58_checked : box22839_6_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram58_run (by decide +kernel)

private def box22839_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram57_right.bind (run row22839Orientation.signs 12 0x84bab895847598539541b960b4609540b05491434351b460))).map Grid.toRows)
private def box22839_6_gram59_run0 : Option (Grid 12) := box22839_6_gram59_run0Rows.map Grid.ofRows
private theorem box22839_6_gram59_run0_eq : (box22839_6_gram57_right.bind (run row22839Orientation.signs 12 0x84bab895847598539541b960b4609540b05491434351b460)) = box22839_6_gram59_run0 := by decide +kernel

private theorem box22839_6_gram59_run : box22839_6_gram57_right.bind (run row22839Orientation.signs 12 0x84bab895847598539541b960b4609540b05491434351b460) = box22839_6_gram59_run0 :=
  box22839_6_gram59_run0_eq

def box22839_6_gram59 : Tree 12 := .close 12 0x84bab895847598539541b960b4609540b05491434351b460
private theorem box22839_6_gram59_checked : box22839_6_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram59_run (by decide +kernel)

def box22839_6_gram57 : Tree 12 := .split 8 0xb054b051b154b460b051b154b4604051 0 5 (174193008205386) box22839_6_gram58 box22839_6_gram59
private theorem box22839_6_gram57_checked : box22839_6_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram57_run box22839_6_gram57_left_eq box22839_6_gram57_right_eq box22839_6_gram58_checked box22839_6_gram59_checked

private def box22839_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram56_right.bind (run row22839Orientation.signs 32 0x8754854184bab895b890b960b4609875b054b051b460b154b054b052b460b9a6b2959754b054b052b4609240b2954253b05195414390954092403240b154b0544253914343514051))).map Grid.toRows)
private def box22839_6_gram60_run0 : Option (Grid 12) := box22839_6_gram60_run0Rows.map Grid.ofRows
private theorem box22839_6_gram60_run0_eq : (box22839_6_gram56_right.bind (run row22839Orientation.signs 32 0x8754854184bab895b890b960b4609875b054b051b460b154b054b052b460b9a6b2959754b054b052b4609240b2954253b05195414390954092403240b154b0544253914343514051)) = box22839_6_gram60_run0 := by decide +kernel

private def box22839_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram60_run0.bind (run row22839Orientation.signs 4 0x8754854184bab895))).map Grid.toRows)
private def box22839_6_gram60_run32 : Option (Grid 12) := box22839_6_gram60_run32Rows.map Grid.ofRows
private theorem box22839_6_gram60_run32_eq : (box22839_6_gram60_run0.bind (run row22839Orientation.signs 4 0x8754854184bab895)) = box22839_6_gram60_run32 := by decide +kernel

private theorem box22839_6_gram60_run : box22839_6_gram56_right.bind (run row22839Orientation.signs 36 0x8754854184bab895b890b960b4609875b054b051b460b154b054b052b460b9a6b2959754b054b052b4609240b2954253b05195414390954092403240b154b0544253914343514051) = box22839_6_gram60_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x8754854184bab895b890b960b4609875b054b051b460b154b054b052b460b9a6b2959754b054b052b4609240b2954253b05195414390954092403240b154b0544253914343514051 box22839_6_gram60_run0_eq (box22839_6_gram60_run32_eq)

def box22839_6_gram60 : Tree 12 := .close 36 0x8754854184bab895b890b960b4609875b054b051b460b154b054b052b460b9a6b2959754b054b052b4609240b2954253b05195414390954092403240b154b0544253914343514051
private theorem box22839_6_gram60_checked : box22839_6_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram60_run (by decide +kernel)

def box22839_6_gram56 : Tree 12 := .split 5 0x64906052853165405310 4 5 (149544838485739) box22839_6_gram57 box22839_6_gram60
private theorem box22839_6_gram56_checked : box22839_6_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram56_run box22839_6_gram56_left_eq box22839_6_gram56_right_eq box22839_6_gram57_checked box22839_6_gram60_checked

private def box22839_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram55_right.bind (run row22839Orientation.signs 16 0x7532649043903240659342539143904395414390634032404253914343515310))).map Grid.toRows)
private def box22839_6_gram61_run0 : Option (Grid 12) := box22839_6_gram61_run0Rows.map Grid.ofRows
private theorem box22839_6_gram61_run0_eq : (box22839_6_gram55_right.bind (run row22839Orientation.signs 16 0x7532649043903240659342539143904395414390634032404253914343515310)) = box22839_6_gram61_run0 := by decide +kernel

private theorem box22839_6_gram61_run : box22839_6_gram55_right.bind (run row22839Orientation.signs 16 0x7532649043903240659342539143904395414390634032404253914343515310) = box22839_6_gram61_run0 :=
  box22839_6_gram61_run0_eq

private def box22839_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram61_run0 0 0 4 5 (149544838485739) false).map Grid.toRows)
private def box22839_6_gram61_left : Option (Grid 12) := box22839_6_gram61_leftRows.map Grid.ofRows
private theorem box22839_6_gram61_left_eq : splitChild? row22839Orientation.signs box22839_6_gram61_run0 0 0 4 5 (149544838485739) false = box22839_6_gram61_left := by decide +kernel

private def box22839_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram61_run0 0 0 4 5 (149544838485739) true).map Grid.toRows)
private def box22839_6_gram61_right : Option (Grid 12) := box22839_6_gram61_rightRows.map Grid.ofRows
private theorem box22839_6_gram61_right_eq : splitChild? row22839Orientation.signs box22839_6_gram61_run0 0 0 4 5 (149544838485739) true = box22839_6_gram61_right := by decide +kernel

private def box22839_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram61_left.bind (run row22839Orientation.signs 2 0x9541b9a6))).map Grid.toRows)
private def box22839_6_gram62_run0 : Option (Grid 12) := box22839_6_gram62_run0Rows.map Grid.ofRows
private theorem box22839_6_gram62_run0_eq : (box22839_6_gram61_left.bind (run row22839Orientation.signs 2 0x9541b9a6)) = box22839_6_gram62_run0 := by decide +kernel

private theorem box22839_6_gram62_run : box22839_6_gram61_left.bind (run row22839Orientation.signs 2 0x9541b9a6) = box22839_6_gram62_run0 :=
  box22839_6_gram62_run0_eq

private def box22839_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram62_run0 0 0 0 5 (195646959059824) false).map Grid.toRows)
private def box22839_6_gram62_left : Option (Grid 12) := box22839_6_gram62_leftRows.map Grid.ofRows
private theorem box22839_6_gram62_left_eq : splitChild? row22839Orientation.signs box22839_6_gram62_run0 0 0 0 5 (195646959059824) false = box22839_6_gram62_left := by decide +kernel

private def box22839_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram62_run0 0 0 0 5 (195646959059824) true).map Grid.toRows)
private def box22839_6_gram62_right : Option (Grid 12) := box22839_6_gram62_rightRows.map Grid.ofRows
private theorem box22839_6_gram62_right_eq : splitChild? row22839Orientation.signs box22839_6_gram62_run0 0 0 0 5 (195646959059824) true = box22839_6_gram62_right := by decide +kernel

private def box22839_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram62_left.bind (run row22839Orientation.signs 32 0x53a8a398a5b6a6b585a4a354659398536352845165ba85a9a5b6a6b5659398536352a640a540a0546593a08363529541649063408430a598a398a0958095a35465939853954391439043635260524351405185315310))).map Grid.toRows)
private def box22839_6_gram63_run0 : Option (Grid 12) := box22839_6_gram63_run0Rows.map Grid.ofRows
private theorem box22839_6_gram63_run0_eq : (box22839_6_gram62_left.bind (run row22839Orientation.signs 32 0x53a8a398a5b6a6b585a4a354659398536352845165ba85a9a5b6a6b5659398536352a640a540a0546593a08363529541649063408430a598a398a0958095a35465939853954391439043635260524351405185315310)) = box22839_6_gram63_run0 := by decide +kernel

private def box22839_6_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram63_run0.bind (run row22839Orientation.signs 11 0x53a8a398a5b6a6b585a4a354659398536352845165ba))).map Grid.toRows)
private def box22839_6_gram63_run32 : Option (Grid 12) := box22839_6_gram63_run32Rows.map Grid.ofRows
private theorem box22839_6_gram63_run32_eq : (box22839_6_gram63_run0.bind (run row22839Orientation.signs 11 0x53a8a398a5b6a6b585a4a354659398536352845165ba)) = box22839_6_gram63_run32 := by decide +kernel

private theorem box22839_6_gram63_run : box22839_6_gram62_left.bind (run row22839Orientation.signs 43 0x53a8a398a5b6a6b585a4a354659398536352845165ba85a9a5b6a6b5659398536352a640a540a0546593a08363529541649063408430a598a398a0958095a35465939853954391439043635260524351405185315310) = box22839_6_gram63_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x53a8a398a5b6a6b585a4a354659398536352845165ba85a9a5b6a6b5659398536352a640a540a0546593a08363529541649063408430a598a398a0958095a35465939853954391439043635260524351405185315310 box22839_6_gram63_run0_eq (box22839_6_gram63_run32_eq)

def box22839_6_gram63 : Tree 12 := .close 43 0x53a8a398a5b6a6b585a4a354659398536352845165ba85a9a5b6a6b5659398536352a640a540a0546593a08363529541649063408430a598a398a0958095a35465939853954391439043635260524351405185315310
private theorem box22839_6_gram63_checked : box22839_6_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram63_run (by decide +kernel)

private def box22839_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram62_right.bind (run row22839Orientation.signs 19 0x84bab895b8a4b960b4608430b095b0548093b0526042b495b295985392534253954343515310))).map Grid.toRows)
private def box22839_6_gram64_run0 : Option (Grid 12) := box22839_6_gram64_run0Rows.map Grid.ofRows
private theorem box22839_6_gram64_run0_eq : (box22839_6_gram62_right.bind (run row22839Orientation.signs 19 0x84bab895b8a4b960b4608430b095b0548093b0526042b495b295985392534253954343515310)) = box22839_6_gram64_run0 := by decide +kernel

private theorem box22839_6_gram64_run : box22839_6_gram62_right.bind (run row22839Orientation.signs 19 0x84bab895b8a4b960b4608430b095b0548093b0526042b495b295985392534253954343515310) = box22839_6_gram64_run0 :=
  box22839_6_gram64_run0_eq

def box22839_6_gram64 : Tree 12 := .close 19 0x84bab895b8a4b960b4608430b095b0548093b0526042b495b295985392534253954343515310
private theorem box22839_6_gram64_checked : box22839_6_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram64_run (by decide +kernel)

def box22839_6_gram62 : Tree 12 := .split 2 0x9541b9a6 0 5 (195646959059824) box22839_6_gram63 box22839_6_gram64
private theorem box22839_6_gram62_checked : box22839_6_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram62_run box22839_6_gram62_left_eq box22839_6_gram62_right_eq box22839_6_gram63_checked box22839_6_gram64_checked

private def box22839_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram61_right.bind (run row22839Orientation.signs 32 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a08398534253914390436352604275328571a541954153416490439063403240a3987395987571949754a35465938093975342539543914390436352435140519541))).map Grid.toRows)
private def box22839_6_gram65_run0 : Option (Grid 12) := box22839_6_gram65_run0Rows.map Grid.ofRows
private theorem box22839_6_gram65_run0_eq : (box22839_6_gram61_right.bind (run row22839Orientation.signs 32 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a08398534253914390436352604275328571a541954153416490439063403240a3987395987571949754a35465938093975342539543914390436352435140519541)) = box22839_6_gram65_run0 := by decide +kernel

private def box22839_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram65_run0.bind (run row22839Orientation.signs 32 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a083))).map Grid.toRows)
private def box22839_6_gram65_run32 : Option (Grid 12) := box22839_6_gram65_run32Rows.map Grid.ofRows
private theorem box22839_6_gram65_run32_eq : (box22839_6_gram65_run0.bind (run row22839Orientation.signs 32 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a083)) = box22839_6_gram65_run32 := by decide +kernel

private def box22839_6_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram65_run32.bind (run row22839Orientation.signs 17 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a6406340))).map Grid.toRows)
private def box22839_6_gram65_run64 : Option (Grid 12) := box22839_6_gram65_run64Rows.map Grid.ofRows
private theorem box22839_6_gram65_run64_eq : (box22839_6_gram65_run32.bind (run row22839Orientation.signs 17 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a6406340)) = box22839_6_gram65_run64 := by decide +kernel

private theorem box22839_6_gram65_run : box22839_6_gram61_right.bind (run row22839Orientation.signs 81 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a08398534253914390436352604275328571a541954153416490439063403240a3987395987571949754a35465938093975342539543914390436352435140519541) = box22839_6_gram65_run64 :=
  run_from_eq row22839Orientation.signs 32 49 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a08398534253914390436352604275328571a541954153416490439063403240a3987395987571949754a35465938093975342539543914390436352435140519541 box22839_6_gram65_run0_eq (run_from_eq row22839Orientation.signs 32 17 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a083 box22839_6_gram65_run32_eq (box22839_6_gram65_run64_eq))

def box22839_6_gram65 : Tree 12 := .close 81 0x60526051615065baa5b6a6b56593619363526042a5419541534164904390a640634065baa198a5b6a6b5987597546593a08391439043635260427532a54195415341853164904390a64063403240a398a198a098739598759754a35465938093a08398534253914390436352604275328571a541954153416490439063403240a3987395987571949754a35465938093975342539543914390436352435140519541
private theorem box22839_6_gram65_checked : box22839_6_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram65_run (by decide +kernel)

def box22839_6_gram61 : Tree 12 := .split 16 0x7532649043903240659342539143904395414390634032404253914343515310 4 5 (149544838485739) box22839_6_gram62 box22839_6_gram65
private theorem box22839_6_gram61_checked : box22839_6_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram61_run box22839_6_gram61_left_eq box22839_6_gram61_right_eq box22839_6_gram62_checked box22839_6_gram65_checked

def box22839_6_gram55 : Tree 12 := .split 2 0x43754051 0 5 (184919983632605) box22839_6_gram56 box22839_6_gram61
private theorem box22839_6_gram55_checked : box22839_6_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram55_run box22839_6_gram55_left_eq box22839_6_gram55_right_eq box22839_6_gram56_checked box22839_6_gram61_checked

def box22839_6_gram33 : Tree 12 := .split 0 0x0 4 5 (138179019285479) box22839_6_gram34 box22839_6_gram55
private theorem box22839_6_gram33_checked : box22839_6_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram33_run box22839_6_gram33_left_eq box22839_6_gram33_right_eq box22839_6_gram34_checked box22839_6_gram55_checked

def box22839_6_gram31 : Tree 12 := .split 0 0x0 0 5 (163466032778168) box22839_6_gram32 box22839_6_gram33
theorem box22839_6_gram31_checked : box22839_6_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram31_run box22839_6_gram31_left_eq box22839_6_gram31_right_eq box22839_6_gram32_checked box22839_6_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
