module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07.Bounds

/-! # Gram checks for row 22839 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_7_gram37_run : box22839_7_gram36_left.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram36_left :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram36_left

private def box22839_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram36_left 0 0 0 5 (163941665322826) false).map Grid.toRows)
private def box22839_7_gram37_left : Option (Grid 12) := box22839_7_gram37_leftRows.map Grid.ofRows
private theorem box22839_7_gram37_left_eq : splitChild? row22839Orientation.signs box22839_7_gram36_left 0 0 0 5 (163941665322826) false = box22839_7_gram37_left := by decide +kernel

private def box22839_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram36_left 0 0 0 5 (163941665322826) true).map Grid.toRows)
private def box22839_7_gram37_right : Option (Grid 12) := box22839_7_gram37_rightRows.map Grid.ofRows
private theorem box22839_7_gram37_right_eq : splitChild? row22839Orientation.signs box22839_7_gram36_left 0 0 0 5 (163941665322826) true = box22839_7_gram37_right := by decide +kernel

private def box22839_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram37_left.bind (run row22839Orientation.signs 19 0x3251213053203210215321305320531032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22839_7_gram38_run0 : Option (Grid 12) := box22839_7_gram38_run0Rows.map Grid.ofRows
private theorem box22839_7_gram38_run0_eq : (box22839_7_gram37_left.bind (run row22839Orientation.signs 19 0x3251213053203210215321305320531032105021215021303210502121502130321050212150)) = box22839_7_gram38_run0 := by decide +kernel

private theorem box22839_7_gram38_run : box22839_7_gram37_left.bind (run row22839Orientation.signs 19 0x3251213053203210215321305320531032105021215021303210502121502130321050212150) = box22839_7_gram38_run0 :=
  box22839_7_gram38_run0_eq

def box22839_7_gram38 : Tree 12 := .close 19 0x3251213053203210215321305320531032105021215021303210502121502130321050212150
private theorem box22839_7_gram38_checked : box22839_7_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram38_run (by decide +kernel)

private theorem box22839_7_gram39_run : box22839_7_gram37_right.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram37_right :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram37_right

private def box22839_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram37_right 0 0 4 5 (138790687257739) false).map Grid.toRows)
private def box22839_7_gram39_left : Option (Grid 12) := box22839_7_gram39_leftRows.map Grid.ofRows
private theorem box22839_7_gram39_left_eq : splitChild? row22839Orientation.signs box22839_7_gram37_right 0 0 4 5 (138790687257739) false = box22839_7_gram39_left := by decide +kernel

private def box22839_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram37_right 0 0 4 5 (138790687257739) true).map Grid.toRows)
private def box22839_7_gram39_right : Option (Grid 12) := box22839_7_gram39_rightRows.map Grid.ofRows
private theorem box22839_7_gram39_right_eq : splitChild? row22839Orientation.signs box22839_7_gram37_right 0 0 4 5 (138790687257739) true = box22839_7_gram39_right := by decide +kernel

private def box22839_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram39_left.bind (run row22839Orientation.signs 4 0xb396635295416540))).map Grid.toRows)
private def box22839_7_gram40_run0 : Option (Grid 12) := box22839_7_gram40_run0Rows.map Grid.ofRows
private theorem box22839_7_gram40_run0_eq : (box22839_7_gram39_left.bind (run row22839Orientation.signs 4 0xb396635295416540)) = box22839_7_gram40_run0 := by decide +kernel

private theorem box22839_7_gram40_run : box22839_7_gram39_left.bind (run row22839Orientation.signs 4 0xb396635295416540) = box22839_7_gram40_run0 :=
  box22839_7_gram40_run0_eq

private def box22839_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram40_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22839_7_gram40_left : Option (Grid 12) := box22839_7_gram40_leftRows.map Grid.ofRows
private theorem box22839_7_gram40_left_eq : splitChild? row22839Orientation.signs box22839_7_gram40_run0 0 0 0 5 (185342517858401) false = box22839_7_gram40_left := by decide +kernel

private def box22839_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram40_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22839_7_gram40_right : Option (Grid 12) := box22839_7_gram40_rightRows.map Grid.ofRows
private theorem box22839_7_gram40_right_eq : splitChild? row22839Orientation.signs box22839_7_gram40_run0 0 0 0 5 (185342517858401) true = box22839_7_gram40_right := by decide +kernel

private def box22839_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram40_left.bind (run row22839Orientation.signs 12 0xb460b062b052b9a6b2656540649060524051853165405310))).map Grid.toRows)
private def box22839_7_gram41_run0 : Option (Grid 12) := box22839_7_gram41_run0Rows.map Grid.ofRows
private theorem box22839_7_gram41_run0_eq : (box22839_7_gram40_left.bind (run row22839Orientation.signs 12 0xb460b062b052b9a6b2656540649060524051853165405310)) = box22839_7_gram41_run0 := by decide +kernel

private theorem box22839_7_gram41_run : box22839_7_gram40_left.bind (run row22839Orientation.signs 12 0xb460b062b052b9a6b2656540649060524051853165405310) = box22839_7_gram41_run0 :=
  box22839_7_gram41_run0_eq

private def box22839_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram41_run0 0 0 4 5 (127465240068366) false).map Grid.toRows)
private def box22839_7_gram41_left : Option (Grid 12) := box22839_7_gram41_leftRows.map Grid.ofRows
private theorem box22839_7_gram41_left_eq : splitChild? row22839Orientation.signs box22839_7_gram41_run0 0 0 4 5 (127465240068366) false = box22839_7_gram41_left := by decide +kernel

private def box22839_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram41_run0 0 0 4 5 (127465240068366) true).map Grid.toRows)
private def box22839_7_gram41_right : Option (Grid 12) := box22839_7_gram41_rightRows.map Grid.ofRows
private theorem box22839_7_gram41_right_eq : splitChild? row22839Orientation.signs box22839_7_gram41_run0 0 0 4 5 (127465240068366) true = box22839_7_gram41_right := by decide +kernel

private def box22839_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram41_left.bind (run row22839Orientation.signs 15 0x84ba8475b8548541b46084bab895b0549853b960b46095408475b0544051))).map Grid.toRows)
private def box22839_7_gram42_run0 : Option (Grid 12) := box22839_7_gram42_run0Rows.map Grid.ofRows
private theorem box22839_7_gram42_run0_eq : (box22839_7_gram41_left.bind (run row22839Orientation.signs 15 0x84ba8475b8548541b46084bab895b0549853b960b46095408475b0544051)) = box22839_7_gram42_run0 := by decide +kernel

private theorem box22839_7_gram42_run : box22839_7_gram41_left.bind (run row22839Orientation.signs 15 0x84ba8475b8548541b46084bab895b0549853b960b46095408475b0544051) = box22839_7_gram42_run0 :=
  box22839_7_gram42_run0_eq

def box22839_7_gram42 : Tree 12 := .close 15 0x84ba8475b8548541b46084bab895b0549853b960b46095408475b0544051
private theorem box22839_7_gram42_checked : box22839_7_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram42_run (by decide +kernel)

private def box22839_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram41_right.bind (run row22839Orientation.signs 15 0xb4858475b8a48574854184bab895b960b460b0549853b460954084754051))).map Grid.toRows)
private def box22839_7_gram43_run0 : Option (Grid 12) := box22839_7_gram43_run0Rows.map Grid.ofRows
private theorem box22839_7_gram43_run0_eq : (box22839_7_gram41_right.bind (run row22839Orientation.signs 15 0xb4858475b8a48574854184bab895b960b460b0549853b460954084754051)) = box22839_7_gram43_run0 := by decide +kernel

private theorem box22839_7_gram43_run : box22839_7_gram41_right.bind (run row22839Orientation.signs 15 0xb4858475b8a48574854184bab895b960b460b0549853b460954084754051) = box22839_7_gram43_run0 :=
  box22839_7_gram43_run0_eq

def box22839_7_gram43 : Tree 12 := .close 15 0xb4858475b8a48574854184bab895b960b460b0549853b460954084754051
private theorem box22839_7_gram43_checked : box22839_7_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram43_run (by decide +kernel)

def box22839_7_gram41 : Tree 12 := .split 12 0xb460b062b052b9a6b2656540649060524051853165405310 4 5 (127465240068366) box22839_7_gram42 box22839_7_gram43
private theorem box22839_7_gram41_checked : box22839_7_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram41_run box22839_7_gram41_left_eq box22839_7_gram41_right_eq box22839_7_gram42_checked box22839_7_gram43_checked

private theorem box22839_7_gram44_run : box22839_7_gram40_right.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram40_right :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram40_right

private def box22839_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram40_right 0 0 4 5 (127465240068366) false).map Grid.toRows)
private def box22839_7_gram44_left : Option (Grid 12) := box22839_7_gram44_leftRows.map Grid.ofRows
private theorem box22839_7_gram44_left_eq : splitChild? row22839Orientation.signs box22839_7_gram40_right 0 0 4 5 (127465240068366) false = box22839_7_gram44_left := by decide +kernel

private def box22839_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram40_right 0 0 4 5 (127465240068366) true).map Grid.toRows)
private def box22839_7_gram44_right : Option (Grid 12) := box22839_7_gram44_rightRows.map Grid.ofRows
private theorem box22839_7_gram44_right_eq : splitChild? row22839Orientation.signs box22839_7_gram40_right 0 0 4 5 (127465240068366) true = box22839_7_gram44_right := by decide +kernel

private theorem box22839_7_gram45_run : box22839_7_gram44_left.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram44_left :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram44_left

private def box22839_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram44_left 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22839_7_gram45_left : Option (Grid 12) := box22839_7_gram45_leftRows.map Grid.ofRows
private theorem box22839_7_gram45_left_eq : splitChild? row22839Orientation.signs box22839_7_gram44_left 0 0 0 5 (196042944126188) false = box22839_7_gram45_left := by decide +kernel

private def box22839_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram44_left 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22839_7_gram45_right : Option (Grid 12) := box22839_7_gram45_rightRows.map Grid.ofRows
private theorem box22839_7_gram45_right_eq : splitChild? row22839Orientation.signs box22839_7_gram44_left 0 0 0 5 (196042944126188) true = box22839_7_gram45_right := by decide +kernel

private def box22839_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram45_left.bind (run row22839Orientation.signs 13 0xb062b460b2656540649060527532405185313250215065405310))).map Grid.toRows)
private def box22839_7_gram46_run0 : Option (Grid 12) := box22839_7_gram46_run0Rows.map Grid.ofRows
private theorem box22839_7_gram46_run0_eq : (box22839_7_gram45_left.bind (run row22839Orientation.signs 13 0xb062b460b2656540649060527532405185313250215065405310)) = box22839_7_gram46_run0 := by decide +kernel

private theorem box22839_7_gram46_run : box22839_7_gram45_left.bind (run row22839Orientation.signs 13 0xb062b460b2656540649060527532405185313250215065405310) = box22839_7_gram46_run0 :=
  box22839_7_gram46_run0_eq

private def box22839_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram46_run0 0 0 4 5 (121802516473680) false).map Grid.toRows)
private def box22839_7_gram46_left : Option (Grid 12) := box22839_7_gram46_leftRows.map Grid.ofRows
private theorem box22839_7_gram46_left_eq : splitChild? row22839Orientation.signs box22839_7_gram46_run0 0 0 4 5 (121802516473680) false = box22839_7_gram46_left := by decide +kernel

private def box22839_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram46_run0 0 0 4 5 (121802516473680) true).map Grid.toRows)
private def box22839_7_gram46_right : Option (Grid 12) := box22839_7_gram46_rightRows.map Grid.ofRows
private theorem box22839_7_gram46_right_eq : splitChild? row22839Orientation.signs box22839_7_gram46_run0 0 0 4 5 (121802516473680) true = box22839_7_gram46_right := by decide +kernel

private def box22839_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram46_left.bind (run row22839Orientation.signs 24 0x80438042824084bab895b960b460b9a6b0549853b0626052803285718271b4609540b265715442534351405142506540))).map Grid.toRows)
private def box22839_7_gram47_run0 : Option (Grid 12) := box22839_7_gram47_run0Rows.map Grid.ofRows
private theorem box22839_7_gram47_run0_eq : (box22839_7_gram46_left.bind (run row22839Orientation.signs 24 0x80438042824084bab895b960b460b9a6b0549853b0626052803285718271b4609540b265715442534351405142506540)) = box22839_7_gram47_run0 := by decide +kernel

private theorem box22839_7_gram47_run : box22839_7_gram46_left.bind (run row22839Orientation.signs 24 0x80438042824084bab895b960b460b9a6b0549853b0626052803285718271b4609540b265715442534351405142506540) = box22839_7_gram47_run0 :=
  box22839_7_gram47_run0_eq

def box22839_7_gram47 : Tree 12 := .close 24 0x80438042824084bab895b960b460b9a6b0549853b0626052803285718271b4609540b265715442534351405142506540
private theorem box22839_7_gram47_checked : box22839_7_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram47_run (by decide +kernel)

private def box22839_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram46_right.bind (run row22839Orientation.signs 22 0x8043804284bab895b960b460b9a6b054b043b460b3549853b04382719541b460b35471544253914343514051))).map Grid.toRows)
private def box22839_7_gram48_run0 : Option (Grid 12) := box22839_7_gram48_run0Rows.map Grid.ofRows
private theorem box22839_7_gram48_run0_eq : (box22839_7_gram46_right.bind (run row22839Orientation.signs 22 0x8043804284bab895b960b460b9a6b054b043b460b3549853b04382719541b460b35471544253914343514051)) = box22839_7_gram48_run0 := by decide +kernel

private theorem box22839_7_gram48_run : box22839_7_gram46_right.bind (run row22839Orientation.signs 22 0x8043804284bab895b960b460b9a6b054b043b460b3549853b04382719541b460b35471544253914343514051) = box22839_7_gram48_run0 :=
  box22839_7_gram48_run0_eq

def box22839_7_gram48 : Tree 12 := .close 22 0x8043804284bab895b960b460b9a6b054b043b460b3549853b04382719541b460b35471544253914343514051
private theorem box22839_7_gram48_checked : box22839_7_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram48_run (by decide +kernel)

def box22839_7_gram46 : Tree 12 := .split 13 0xb062b460b2656540649060527532405185313250215065405310 4 5 (121802516473680) box22839_7_gram47 box22839_7_gram48
private theorem box22839_7_gram46_checked : box22839_7_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram46_run box22839_7_gram46_left_eq box22839_7_gram46_right_eq box22839_7_gram47_checked box22839_7_gram48_checked

private def box22839_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram45_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_7_gram49_run0 : Option (Grid 12) := box22839_7_gram49_run0Rows.map Grid.ofRows
private theorem box22839_7_gram49_run0_eq : (box22839_7_gram45_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_7_gram49_run0 := by decide +kernel

private theorem box22839_7_gram49_run : box22839_7_gram45_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_7_gram49_run0 :=
  box22839_7_gram49_run0_eq

private def box22839_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram49_run0 0 0 4 5 (121802516473680) false).map Grid.toRows)
private def box22839_7_gram49_left : Option (Grid 12) := box22839_7_gram49_leftRows.map Grid.ofRows
private theorem box22839_7_gram49_left_eq : splitChild? row22839Orientation.signs box22839_7_gram49_run0 0 0 4 5 (121802516473680) false = box22839_7_gram49_left := by decide +kernel

private def box22839_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram49_run0 0 0 4 5 (121802516473680) true).map Grid.toRows)
private def box22839_7_gram49_right : Option (Grid 12) := box22839_7_gram49_rightRows.map Grid.ofRows
private theorem box22839_7_gram49_right_eq : splitChild? row22839Orientation.signs box22839_7_gram49_run0 0 0 4 5 (121802516473680) true = box22839_7_gram49_right := by decide +kernel

private def box22839_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram49_left.bind (run row22839Orientation.signs 8 0xb9a6b354b49595416490914343514051))).map Grid.toRows)
private def box22839_7_gram50_run0 : Option (Grid 12) := box22839_7_gram50_run0Rows.map Grid.ofRows
private theorem box22839_7_gram50_run0_eq : (box22839_7_gram49_left.bind (run row22839Orientation.signs 8 0xb9a6b354b49595416490914343514051)) = box22839_7_gram50_run0 := by decide +kernel

private theorem box22839_7_gram50_run : box22839_7_gram49_left.bind (run row22839Orientation.signs 8 0xb9a6b354b49595416490914343514051) = box22839_7_gram50_run0 :=
  box22839_7_gram50_run0_eq

private def box22839_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram50_run0 0 0 0 5 (201393157260082) false).map Grid.toRows)
private def box22839_7_gram50_left : Option (Grid 12) := box22839_7_gram50_leftRows.map Grid.ofRows
private theorem box22839_7_gram50_left_eq : splitChild? row22839Orientation.signs box22839_7_gram50_run0 0 0 0 5 (201393157260082) false = box22839_7_gram50_left := by decide +kernel

private def box22839_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram50_run0 0 0 0 5 (201393157260082) true).map Grid.toRows)
private def box22839_7_gram50_right : Option (Grid 12) := box22839_7_gram50_rightRows.map Grid.ofRows
private theorem box22839_7_gram50_right_eq : splitChild? row22839Orientation.signs box22839_7_gram50_run0 0 0 0 5 (201393157260082) true = box22839_7_gram50_right := by decide +kernel

private def box22839_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram50_left.bind (run row22839Orientation.signs 30 0x84bab895b8a49853853284328271b960b4604250954084303210b0957154b05442539543b04390436052753273514351405132502150954065405310))).map Grid.toRows)
private def box22839_7_gram51_run0 : Option (Grid 12) := box22839_7_gram51_run0Rows.map Grid.ofRows
private theorem box22839_7_gram51_run0_eq : (box22839_7_gram50_left.bind (run row22839Orientation.signs 30 0x84bab895b8a49853853284328271b960b4604250954084303210b0957154b05442539543b04390436052753273514351405132502150954065405310)) = box22839_7_gram51_run0 := by decide +kernel

private theorem box22839_7_gram51_run : box22839_7_gram50_left.bind (run row22839Orientation.signs 30 0x84bab895b8a49853853284328271b960b4604250954084303210b0957154b05442539543b04390436052753273514351405132502150954065405310) = box22839_7_gram51_run0 :=
  box22839_7_gram51_run0_eq

def box22839_7_gram51 : Tree 12 := .close 30 0x84bab895b8a49853853284328271b960b4604250954084303210b0957154b05442539543b04390436052753273514351405132502150954065405310
private theorem box22839_7_gram51_checked : box22839_7_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram51_run (by decide +kernel)

private def box22839_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram50_right.bind (run row22839Orientation.signs 21 0x84bab895b8a49853853284328271b960b460b0957154b05442539543b043753243514051325021505310))).map Grid.toRows)
private def box22839_7_gram52_run0 : Option (Grid 12) := box22839_7_gram52_run0Rows.map Grid.ofRows
private theorem box22839_7_gram52_run0_eq : (box22839_7_gram50_right.bind (run row22839Orientation.signs 21 0x84bab895b8a49853853284328271b960b460b0957154b05442539543b043753243514051325021505310)) = box22839_7_gram52_run0 := by decide +kernel

private theorem box22839_7_gram52_run : box22839_7_gram50_right.bind (run row22839Orientation.signs 21 0x84bab895b8a49853853284328271b960b460b0957154b05442539543b043753243514051325021505310) = box22839_7_gram52_run0 :=
  box22839_7_gram52_run0_eq

def box22839_7_gram52 : Tree 12 := .close 21 0x84bab895b8a49853853284328271b960b460b0957154b05442539543b043753243514051325021505310
private theorem box22839_7_gram52_checked : box22839_7_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram52_run (by decide +kernel)

def box22839_7_gram50 : Tree 12 := .split 8 0xb9a6b354b49595416490914343514051 0 5 (201393157260082) box22839_7_gram51 box22839_7_gram52
private theorem box22839_7_gram50_checked : box22839_7_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram50_run box22839_7_gram50_left_eq box22839_7_gram50_right_eq box22839_7_gram51_checked box22839_7_gram52_checked

private def box22839_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram49_right.bind (run row22839Orientation.signs 24 0x80438042827184bab895b960b460b9a67154b054985342532153b043753264903240b495b35442539543435140519541))).map Grid.toRows)
private def box22839_7_gram53_run0 : Option (Grid 12) := box22839_7_gram53_run0Rows.map Grid.ofRows
private theorem box22839_7_gram53_run0_eq : (box22839_7_gram49_right.bind (run row22839Orientation.signs 24 0x80438042827184bab895b960b460b9a67154b054985342532153b043753264903240b495b35442539543435140519541)) = box22839_7_gram53_run0 := by decide +kernel

private theorem box22839_7_gram53_run : box22839_7_gram49_right.bind (run row22839Orientation.signs 24 0x80438042827184bab895b960b460b9a67154b054985342532153b043753264903240b495b35442539543435140519541) = box22839_7_gram53_run0 :=
  box22839_7_gram53_run0_eq

def box22839_7_gram53 : Tree 12 := .close 24 0x80438042827184bab895b960b460b9a67154b054985342532153b043753264903240b495b35442539543435140519541
private theorem box22839_7_gram53_checked : box22839_7_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram53_run (by decide +kernel)

def box22839_7_gram49 : Tree 12 := .split 3 0x914343515310 4 5 (121802516473680) box22839_7_gram50 box22839_7_gram53
private theorem box22839_7_gram49_checked : box22839_7_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram49_run box22839_7_gram49_left_eq box22839_7_gram49_right_eq box22839_7_gram50_checked box22839_7_gram53_checked

def box22839_7_gram45 : Tree 12 := .split 0 0x0 0 5 (196042944126188) box22839_7_gram46 box22839_7_gram49
private theorem box22839_7_gram45_checked : box22839_7_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram45_run box22839_7_gram45_left_eq box22839_7_gram45_right_eq box22839_7_gram46_checked box22839_7_gram49_checked

private theorem box22839_7_gram54_run : box22839_7_gram44_right.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram44_right :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram44_right

private def box22839_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram44_right 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22839_7_gram54_left : Option (Grid 12) := box22839_7_gram54_leftRows.map Grid.ofRows
private theorem box22839_7_gram54_left_eq : splitChild? row22839Orientation.signs box22839_7_gram44_right 0 0 0 5 (196042944126188) false = box22839_7_gram54_left := by decide +kernel

private def box22839_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram44_right 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22839_7_gram54_right : Option (Grid 12) := box22839_7_gram54_rightRows.map Grid.ofRows
private theorem box22839_7_gram54_right_eq : splitChild? row22839Orientation.signs box22839_7_gram44_right 0 0 0 5 (196042944126188) true = box22839_7_gram54_right := by decide +kernel

private def box22839_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram54_left.bind (run row22839Orientation.signs 6 0xb35460524351215065405310))).map Grid.toRows)
private def box22839_7_gram55_run0 : Option (Grid 12) := box22839_7_gram55_run0Rows.map Grid.ofRows
private theorem box22839_7_gram55_run0_eq : (box22839_7_gram54_left.bind (run row22839Orientation.signs 6 0xb35460524351215065405310)) = box22839_7_gram55_run0 := by decide +kernel

private theorem box22839_7_gram55_run : box22839_7_gram54_left.bind (run row22839Orientation.signs 6 0xb35460524351215065405310) = box22839_7_gram55_run0 :=
  box22839_7_gram55_run0_eq

private def box22839_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram55_run0 0 0 4 5 (133127963663052) false).map Grid.toRows)
private def box22839_7_gram55_left : Option (Grid 12) := box22839_7_gram55_leftRows.map Grid.ofRows
private theorem box22839_7_gram55_left_eq : splitChild? row22839Orientation.signs box22839_7_gram55_run0 0 0 4 5 (133127963663052) false = box22839_7_gram55_left := by decide +kernel

private def box22839_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram55_run0 0 0 4 5 (133127963663052) true).map Grid.toRows)
private def box22839_7_gram55_right : Option (Grid 12) := box22839_7_gram55_rightRows.map Grid.ofRows
private theorem box22839_7_gram55_right_eq : splitChild? row22839Orientation.signs box22839_7_gram55_run0 0 0 4 5 (133127963663052) true = box22839_7_gram55_right := by decide +kernel

private def box22839_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram55_left.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b4608430b9a68095b0549853b04382719541b460b35442539143b04343514051))).map Grid.toRows)
private def box22839_7_gram56_run0 : Option (Grid 12) := box22839_7_gram56_run0Rows.map Grid.ofRows
private theorem box22839_7_gram56_run0_eq : (box22839_7_gram55_left.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b4608430b9a68095b0549853b04382719541b460b35442539143b04343514051)) = box22839_7_gram56_run0 := by decide +kernel

private theorem box22839_7_gram56_run : box22839_7_gram55_left.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b4608430b9a68095b0549853b04382719541b460b35442539143b04343514051) = box22839_7_gram56_run0 :=
  box22839_7_gram56_run0_eq

def box22839_7_gram56 : Tree 12 := .close 22 0x80438042824084bab895b960b4608430b9a68095b0549853b04382719541b460b35442539143b04343514051
private theorem box22839_7_gram56_checked : box22839_7_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram56_run (by decide +kernel)

private def box22839_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram55_right.bind (run row22839Orientation.signs 25 0x84328241824084bab895985342538271b960b4603240b9a680958475b0544253b04395416490b460b3549143b04343514051))).map Grid.toRows)
private def box22839_7_gram57_run0 : Option (Grid 12) := box22839_7_gram57_run0Rows.map Grid.ofRows
private theorem box22839_7_gram57_run0_eq : (box22839_7_gram55_right.bind (run row22839Orientation.signs 25 0x84328241824084bab895985342538271b960b4603240b9a680958475b0544253b04395416490b460b3549143b04343514051)) = box22839_7_gram57_run0 := by decide +kernel

private theorem box22839_7_gram57_run : box22839_7_gram55_right.bind (run row22839Orientation.signs 25 0x84328241824084bab895985342538271b960b4603240b9a680958475b0544253b04395416490b460b3549143b04343514051) = box22839_7_gram57_run0 :=
  box22839_7_gram57_run0_eq

def box22839_7_gram57 : Tree 12 := .close 25 0x84328241824084bab895985342538271b960b4603240b9a680958475b0544253b04395416490b460b3549143b04343514051
private theorem box22839_7_gram57_checked : box22839_7_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram57_run (by decide +kernel)

def box22839_7_gram55 : Tree 12 := .split 6 0xb35460524351215065405310 4 5 (133127963663052) box22839_7_gram56 box22839_7_gram57
private theorem box22839_7_gram55_checked : box22839_7_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram55_run box22839_7_gram55_left_eq box22839_7_gram55_right_eq box22839_7_gram56_checked box22839_7_gram57_checked

private def box22839_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram54_right.bind (run row22839Orientation.signs 5 0xb9a69143435132505310))).map Grid.toRows)
private def box22839_7_gram58_run0 : Option (Grid 12) := box22839_7_gram58_run0Rows.map Grid.ofRows
private theorem box22839_7_gram58_run0_eq : (box22839_7_gram54_right.bind (run row22839Orientation.signs 5 0xb9a69143435132505310)) = box22839_7_gram58_run0 := by decide +kernel

private theorem box22839_7_gram58_run : box22839_7_gram54_right.bind (run row22839Orientation.signs 5 0xb9a69143435132505310) = box22839_7_gram58_run0 :=
  box22839_7_gram58_run0_eq

private def box22839_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram58_run0 0 0 4 5 (133127963663052) false).map Grid.toRows)
private def box22839_7_gram58_left : Option (Grid 12) := box22839_7_gram58_leftRows.map Grid.ofRows
private theorem box22839_7_gram58_left_eq : splitChild? row22839Orientation.signs box22839_7_gram58_run0 0 0 4 5 (133127963663052) false = box22839_7_gram58_left := by decide +kernel

private def box22839_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram58_run0 0 0 4 5 (133127963663052) true).map Grid.toRows)
private def box22839_7_gram58_right : Option (Grid 12) := box22839_7_gram58_rightRows.map Grid.ofRows
private theorem box22839_7_gram58_right_eq : splitChild? row22839Orientation.signs box22839_7_gram58_run0 0 0 4 5 (133127963663052) true = box22839_7_gram58_right := by decide +kernel

private def box22839_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram58_left.bind (run row22839Orientation.signs 32 0x84328240324084bab8a9b895847598534253853280328271b960b4603240b0957194b054975342532153b04364903240b4959754b354425395439043435140519541))).map Grid.toRows)
private def box22839_7_gram59_run0 : Option (Grid 12) := box22839_7_gram59_run0Rows.map Grid.ofRows
private theorem box22839_7_gram59_run0_eq : (box22839_7_gram58_left.bind (run row22839Orientation.signs 32 0x84328240324084bab8a9b895847598534253853280328271b960b4603240b0957194b054975342532153b04364903240b4959754b354425395439043435140519541)) = box22839_7_gram59_run0 := by decide +kernel

private def box22839_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram59_run0.bind (run row22839Orientation.signs 1 0x8432))).map Grid.toRows)
private def box22839_7_gram59_run32 : Option (Grid 12) := box22839_7_gram59_run32Rows.map Grid.ofRows
private theorem box22839_7_gram59_run32_eq : (box22839_7_gram59_run0.bind (run row22839Orientation.signs 1 0x8432)) = box22839_7_gram59_run32 := by decide +kernel

private theorem box22839_7_gram59_run : box22839_7_gram58_left.bind (run row22839Orientation.signs 33 0x84328240324084bab8a9b895847598534253853280328271b960b4603240b0957194b054975342532153b04364903240b4959754b354425395439043435140519541) = box22839_7_gram59_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x84328240324084bab8a9b895847598534253853280328271b960b4603240b0957194b054975342532153b04364903240b4959754b354425395439043435140519541 box22839_7_gram59_run0_eq (box22839_7_gram59_run32_eq)

def box22839_7_gram59 : Tree 12 := .close 33 0x84328240324084bab8a9b895847598534253853280328271b960b4603240b0957194b054975342532153b04364903240b4959754b354425395439043435140519541
private theorem box22839_7_gram59_checked : box22839_7_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram59_run (by decide +kernel)

private def box22839_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram58_right.bind (run row22839Orientation.signs 31 0x843084bab8a980a9a0b6b895b095b0a4b960b460a640b095b054a054a083b0436042a0416490a598a398b354a354a1548093985342539543435140519541))).map Grid.toRows)
private def box22839_7_gram60_run0 : Option (Grid 12) := box22839_7_gram60_run0Rows.map Grid.ofRows
private theorem box22839_7_gram60_run0_eq : (box22839_7_gram58_right.bind (run row22839Orientation.signs 31 0x843084bab8a980a9a0b6b895b095b0a4b960b460a640b095b054a054a083b0436042a0416490a598a398b354a354a1548093985342539543435140519541)) = box22839_7_gram60_run0 := by decide +kernel

private theorem box22839_7_gram60_run : box22839_7_gram58_right.bind (run row22839Orientation.signs 31 0x843084bab8a980a9a0b6b895b095b0a4b960b460a640b095b054a054a083b0436042a0416490a598a398b354a354a1548093985342539543435140519541) = box22839_7_gram60_run0 :=
  box22839_7_gram60_run0_eq

def box22839_7_gram60 : Tree 12 := .close 31 0x843084bab8a980a9a0b6b895b095b0a4b960b460a640b095b054a054a083b0436042a0416490a598a398b354a354a1548093985342539543435140519541
private theorem box22839_7_gram60_checked : box22839_7_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram60_run (by decide +kernel)

def box22839_7_gram58 : Tree 12 := .split 5 0xb9a69143435132505310 4 5 (133127963663052) box22839_7_gram59 box22839_7_gram60
private theorem box22839_7_gram58_checked : box22839_7_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram58_run box22839_7_gram58_left_eq box22839_7_gram58_right_eq box22839_7_gram59_checked box22839_7_gram60_checked

def box22839_7_gram54 : Tree 12 := .split 0 0x0 0 5 (196042944126188) box22839_7_gram55 box22839_7_gram58
private theorem box22839_7_gram54_checked : box22839_7_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram54_run box22839_7_gram54_left_eq box22839_7_gram54_right_eq box22839_7_gram55_checked box22839_7_gram58_checked

def box22839_7_gram44 : Tree 12 := .split 0 0x0 4 5 (127465240068366) box22839_7_gram45 box22839_7_gram54
private theorem box22839_7_gram44_checked : box22839_7_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram44_run box22839_7_gram44_left_eq box22839_7_gram44_right_eq box22839_7_gram45_checked box22839_7_gram54_checked

def box22839_7_gram40 : Tree 12 := .split 4 0xb396635295416540 0 5 (185342517858401) box22839_7_gram41 box22839_7_gram44
private theorem box22839_7_gram40_checked : box22839_7_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram40_run box22839_7_gram40_left_eq box22839_7_gram40_right_eq box22839_7_gram41_checked box22839_7_gram44_checked

private def box22839_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram39_right.bind (run row22839Orientation.signs 2 0x43754051))).map Grid.toRows)
private def box22839_7_gram61_run0 : Option (Grid 12) := box22839_7_gram61_run0Rows.map Grid.ofRows
private theorem box22839_7_gram61_run0_eq : (box22839_7_gram39_right.bind (run row22839Orientation.signs 2 0x43754051)) = box22839_7_gram61_run0 := by decide +kernel

private theorem box22839_7_gram61_run : box22839_7_gram39_right.bind (run row22839Orientation.signs 2 0x43754051) = box22839_7_gram61_run0 :=
  box22839_7_gram61_run0_eq

private def box22839_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram61_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22839_7_gram61_left : Option (Grid 12) := box22839_7_gram61_leftRows.map Grid.ofRows
private theorem box22839_7_gram61_left_eq : splitChild? row22839Orientation.signs box22839_7_gram61_run0 0 0 0 5 (185342517858401) false = box22839_7_gram61_left := by decide +kernel

private def box22839_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram61_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22839_7_gram61_right : Option (Grid 12) := box22839_7_gram61_rightRows.map Grid.ofRows
private theorem box22839_7_gram61_right_eq : splitChild? row22839Orientation.signs box22839_7_gram61_run0 0 0 0 5 (185342517858401) true = box22839_7_gram61_right := by decide +kernel

private def box22839_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram61_left.bind (run row22839Orientation.signs 5 0x64906052853165405310))).map Grid.toRows)
private def box22839_7_gram62_run0 : Option (Grid 12) := box22839_7_gram62_run0Rows.map Grid.ofRows
private theorem box22839_7_gram62_run0_eq : (box22839_7_gram61_left.bind (run row22839Orientation.signs 5 0x64906052853165405310)) = box22839_7_gram62_run0 := by decide +kernel

private theorem box22839_7_gram62_run : box22839_7_gram61_left.bind (run row22839Orientation.signs 5 0x64906052853165405310) = box22839_7_gram62_run0 :=
  box22839_7_gram62_run0_eq

private def box22839_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram62_run0 0 0 4 5 (150116134447112) false).map Grid.toRows)
private def box22839_7_gram62_left : Option (Grid 12) := box22839_7_gram62_leftRows.map Grid.ofRows
private theorem box22839_7_gram62_left_eq : splitChild? row22839Orientation.signs box22839_7_gram62_run0 0 0 4 5 (150116134447112) false = box22839_7_gram62_left := by decide +kernel

private def box22839_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram62_run0 0 0 4 5 (150116134447112) true).map Grid.toRows)
private def box22839_7_gram62_right : Option (Grid 12) := box22839_7_gram62_rightRows.map Grid.ofRows
private theorem box22839_7_gram62_right_eq : splitChild? row22839Orientation.signs box22839_7_gram62_run0 0 0 4 5 (150116134447112) true = box22839_7_gram62_right := by decide +kernel

private def box22839_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram62_left.bind (run row22839Orientation.signs 9 0xb154b054b460b054b051b154b460b9a64051))).map Grid.toRows)
private def box22839_7_gram63_run0 : Option (Grid 12) := box22839_7_gram63_run0Rows.map Grid.ofRows
private theorem box22839_7_gram63_run0_eq : (box22839_7_gram62_left.bind (run row22839Orientation.signs 9 0xb154b054b460b054b051b154b460b9a64051)) = box22839_7_gram63_run0 := by decide +kernel

private theorem box22839_7_gram63_run : box22839_7_gram62_left.bind (run row22839Orientation.signs 9 0xb154b054b460b054b051b154b460b9a64051) = box22839_7_gram63_run0 :=
  box22839_7_gram63_run0_eq

private def box22839_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram63_run0 0 0 0 5 (174642091590613) false).map Grid.toRows)
private def box22839_7_gram63_left : Option (Grid 12) := box22839_7_gram63_leftRows.map Grid.ofRows
private theorem box22839_7_gram63_left_eq : splitChild? row22839Orientation.signs box22839_7_gram63_run0 0 0 0 5 (174642091590613) false = box22839_7_gram63_left := by decide +kernel

private def box22839_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram63_run0 0 0 0 5 (174642091590613) true).map Grid.toRows)
private def box22839_7_gram63_right : Option (Grid 12) := box22839_7_gram63_rightRows.map Grid.ofRows
private theorem box22839_7_gram63_right_eq : splitChild? row22839Orientation.signs box22839_7_gram63_run0 0 0 0 5 (174642091590613) true = box22839_7_gram63_right := by decide +kernel

private def box22839_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram63_left.bind (run row22839Orientation.signs 25 0x40bab098a098b09698b5b985b8a4b854a08398538053b960b460954084308475a354b05460524351b0518051405185315310))).map Grid.toRows)
private def box22839_7_gram64_run0 : Option (Grid 12) := box22839_7_gram64_run0Rows.map Grid.ofRows
private theorem box22839_7_gram64_run0_eq : (box22839_7_gram63_left.bind (run row22839Orientation.signs 25 0x40bab098a098b09698b5b985b8a4b854a08398538053b960b460954084308475a354b05460524351b0518051405185315310)) = box22839_7_gram64_run0 := by decide +kernel

private theorem box22839_7_gram64_run : box22839_7_gram63_left.bind (run row22839Orientation.signs 25 0x40bab098a098b09698b5b985b8a4b854a08398538053b960b460954084308475a354b05460524351b0518051405185315310) = box22839_7_gram64_run0 :=
  box22839_7_gram64_run0_eq

def box22839_7_gram64 : Tree 12 := .close 25 0x40bab098a098b09698b5b985b8a4b854a08398538053b960b460954084308475a354b05460524351b0518051405185315310
private theorem box22839_7_gram64_checked : box22839_7_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram64_run (by decide +kernel)

private def box22839_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram63_right.bind (run row22839Orientation.signs 15 0x84bab895847598539541b960b460b05491434351b05140518531b4605310))).map Grid.toRows)
private def box22839_7_gram65_run0 : Option (Grid 12) := box22839_7_gram65_run0Rows.map Grid.ofRows
private theorem box22839_7_gram65_run0_eq : (box22839_7_gram63_right.bind (run row22839Orientation.signs 15 0x84bab895847598539541b960b460b05491434351b05140518531b4605310)) = box22839_7_gram65_run0 := by decide +kernel

private theorem box22839_7_gram65_run : box22839_7_gram63_right.bind (run row22839Orientation.signs 15 0x84bab895847598539541b960b460b05491434351b05140518531b4605310) = box22839_7_gram65_run0 :=
  box22839_7_gram65_run0_eq

def box22839_7_gram65 : Tree 12 := .close 15 0x84bab895847598539541b960b460b05491434351b05140518531b4605310
private theorem box22839_7_gram65_checked : box22839_7_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram65_run (by decide +kernel)

def box22839_7_gram63 : Tree 12 := .split 9 0xb154b054b460b054b051b154b460b9a64051 0 5 (174642091590613) box22839_7_gram64 box22839_7_gram65
private theorem box22839_7_gram63_checked : box22839_7_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram63_run box22839_7_gram63_left_eq box22839_7_gram63_right_eq box22839_7_gram64_checked box22839_7_gram65_checked

private def box22839_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram62_right.bind (run row22839Orientation.signs 26 0x8574854184bab895b890b960b460b054b052b460b9a6b2959875b0529240b2959754425395419540924032404253914343514051))).map Grid.toRows)
private def box22839_7_gram66_run0 : Option (Grid 12) := box22839_7_gram66_run0Rows.map Grid.ofRows
private theorem box22839_7_gram66_run0_eq : (box22839_7_gram62_right.bind (run row22839Orientation.signs 26 0x8574854184bab895b890b960b460b054b052b460b9a6b2959875b0529240b2959754425395419540924032404253914343514051)) = box22839_7_gram66_run0 := by decide +kernel

private theorem box22839_7_gram66_run : box22839_7_gram62_right.bind (run row22839Orientation.signs 26 0x8574854184bab895b890b960b460b054b052b460b9a6b2959875b0529240b2959754425395419540924032404253914343514051) = box22839_7_gram66_run0 :=
  box22839_7_gram66_run0_eq

def box22839_7_gram66 : Tree 12 := .close 26 0x8574854184bab895b890b960b460b054b052b460b9a6b2959875b0529240b2959754425395419540924032404253914343514051
private theorem box22839_7_gram66_checked : box22839_7_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram66_run (by decide +kernel)

def box22839_7_gram62 : Tree 12 := .split 5 0x64906052853165405310 4 5 (150116134447112) box22839_7_gram63 box22839_7_gram66
private theorem box22839_7_gram62_checked : box22839_7_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram62_run box22839_7_gram62_left_eq box22839_7_gram62_right_eq box22839_7_gram63_checked box22839_7_gram66_checked

private def box22839_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram61_right.bind (run row22839Orientation.signs 10 0x6593753295414390634032404253914343515310))).map Grid.toRows)
private def box22839_7_gram67_run0 : Option (Grid 12) := box22839_7_gram67_run0Rows.map Grid.ofRows
private theorem box22839_7_gram67_run0_eq : (box22839_7_gram61_right.bind (run row22839Orientation.signs 10 0x6593753295414390634032404253914343515310)) = box22839_7_gram67_run0 := by decide +kernel

private theorem box22839_7_gram67_run : box22839_7_gram61_right.bind (run row22839Orientation.signs 10 0x6593753295414390634032404253914343515310) = box22839_7_gram67_run0 :=
  box22839_7_gram67_run0_eq

private def box22839_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram67_run0 0 0 4 5 (150116134447112) false).map Grid.toRows)
private def box22839_7_gram67_left : Option (Grid 12) := box22839_7_gram67_leftRows.map Grid.ofRows
private theorem box22839_7_gram67_left_eq : splitChild? row22839Orientation.signs box22839_7_gram67_run0 0 0 4 5 (150116134447112) false = box22839_7_gram67_left := by decide +kernel

private def box22839_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram67_run0 0 0 4 5 (150116134447112) true).map Grid.toRows)
private def box22839_7_gram67_right : Option (Grid 12) := box22839_7_gram67_rightRows.map Grid.ofRows
private theorem box22839_7_gram67_right_eq : splitChild? row22839Orientation.signs box22839_7_gram67_run0 0 0 4 5 (150116134447112) true = box22839_7_gram67_right := by decide +kernel

private def box22839_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram67_left.bind (run row22839Orientation.signs 2 0x9541b9a6))).map Grid.toRows)
private def box22839_7_gram68_run0 : Option (Grid 12) := box22839_7_gram68_run0Rows.map Grid.ofRows
private theorem box22839_7_gram68_run0_eq : (box22839_7_gram67_left.bind (run row22839Orientation.signs 2 0x9541b9a6)) = box22839_7_gram68_run0 := by decide +kernel

private theorem box22839_7_gram68_run : box22839_7_gram67_left.bind (run row22839Orientation.signs 2 0x9541b9a6) = box22839_7_gram68_run0 :=
  box22839_7_gram68_run0_eq

private def box22839_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram68_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22839_7_gram68_left : Option (Grid 12) := box22839_7_gram68_leftRows.map Grid.ofRows
private theorem box22839_7_gram68_left_eq : splitChild? row22839Orientation.signs box22839_7_gram68_run0 0 0 0 5 (196042944126188) false = box22839_7_gram68_left := by decide +kernel

private def box22839_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram68_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22839_7_gram68_right : Option (Grid 12) := box22839_7_gram68_rightRows.map Grid.ofRows
private theorem box22839_7_gram68_right_eq : splitChild? row22839Orientation.signs box22839_7_gram68_run0 0 0 0 5 (196042944126188) true = box22839_7_gram68_right := by decide +kernel

private def box22839_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram68_left.bind (run row22839Orientation.signs 28 0x843242818241824084bab895b960b4608095b0549853b0526042b295b0959253425382719541649032109143904343514051853121505310))).map Grid.toRows)
private def box22839_7_gram69_run0 : Option (Grid 12) := box22839_7_gram69_run0Rows.map Grid.ofRows
private theorem box22839_7_gram69_run0_eq : (box22839_7_gram68_left.bind (run row22839Orientation.signs 28 0x843242818241824084bab895b960b4608095b0549853b0526042b295b0959253425382719541649032109143904343514051853121505310)) = box22839_7_gram69_run0 := by decide +kernel

private theorem box22839_7_gram69_run : box22839_7_gram68_left.bind (run row22839Orientation.signs 28 0x843242818241824084bab895b960b4608095b0549853b0526042b295b0959253425382719541649032109143904343514051853121505310) = box22839_7_gram69_run0 :=
  box22839_7_gram69_run0_eq

def box22839_7_gram69 : Tree 12 := .close 28 0x843242818241824084bab895b960b4608095b0549853b0526042b295b0959253425382719541649032109143904343514051853121505310
private theorem box22839_7_gram69_checked : box22839_7_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram69_run (by decide +kernel)

private def box22839_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram68_right.bind (run row22839Orientation.signs 28 0x84bab8a9b8959853954385328271b960b46032408430b095b054b0526042b4954395b2958093985392534253215395434351405121505310))).map Grid.toRows)
private def box22839_7_gram70_run0 : Option (Grid 12) := box22839_7_gram70_run0Rows.map Grid.ofRows
private theorem box22839_7_gram70_run0_eq : (box22839_7_gram68_right.bind (run row22839Orientation.signs 28 0x84bab8a9b8959853954385328271b960b46032408430b095b054b0526042b4954395b2958093985392534253215395434351405121505310)) = box22839_7_gram70_run0 := by decide +kernel

private theorem box22839_7_gram70_run : box22839_7_gram68_right.bind (run row22839Orientation.signs 28 0x84bab8a9b8959853954385328271b960b46032408430b095b054b0526042b4954395b2958093985392534253215395434351405121505310) = box22839_7_gram70_run0 :=
  box22839_7_gram70_run0_eq

def box22839_7_gram70 : Tree 12 := .close 28 0x84bab8a9b8959853954385328271b960b46032408430b095b054b0526042b4954395b2958093985392534253215395434351405121505310
private theorem box22839_7_gram70_checked : box22839_7_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram70_run (by decide +kernel)

def box22839_7_gram68 : Tree 12 := .split 2 0x9541b9a6 0 5 (196042944126188) box22839_7_gram69 box22839_7_gram70
private theorem box22839_7_gram68_checked : box22839_7_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram68_run box22839_7_gram68_left_eq box22839_7_gram68_right_eq box22839_7_gram69_checked box22839_7_gram70_checked

private def box22839_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram67_right.bind (run row22839Orientation.signs 32 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a974975465938093a0839753425391439043635263426042753295415341649043903240a798a398739598759754a3546593809342539543914390436352435140519541))).map Grid.toRows)
private def box22839_7_gram71_run0 : Option (Grid 12) := box22839_7_gram71_run0Rows.map Grid.ofRows
private theorem box22839_7_gram71_run0_eq : (box22839_7_gram67_right.bind (run row22839Orientation.signs 32 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a974975465938093a0839753425391439043635263426042753295415341649043903240a798a398739598759754a3546593809342539543914390436352435140519541)) = box22839_7_gram71_run0 := by decide +kernel

private def box22839_7_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram71_run0.bind (run row22839Orientation.signs 32 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a9749754))).map Grid.toRows)
private def box22839_7_gram71_run32 : Option (Grid 12) := box22839_7_gram71_run32Rows.map Grid.ofRows
private theorem box22839_7_gram71_run32_eq : (box22839_7_gram71_run0.bind (run row22839Orientation.signs 32 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a9749754)) = box22839_7_gram71_run32 := by decide +kernel

private def box22839_7_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram71_run32.bind (run row22839Orientation.signs 15 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9))).map Grid.toRows)
private def box22839_7_gram71_run64 : Option (Grid 12) := box22839_7_gram71_run64Rows.map Grid.ofRows
private theorem box22839_7_gram71_run64_eq : (box22839_7_gram71_run32.bind (run row22839Orientation.signs 15 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9)) = box22839_7_gram71_run64 := by decide +kernel

private theorem box22839_7_gram71_run : box22839_7_gram67_right.bind (run row22839Orientation.signs 79 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a974975465938093a0839753425391439043635263426042753295415341649043903240a798a398739598759754a3546593809342539543914390436352435140519541) = box22839_7_gram71_run64 :=
  run_from_eq row22839Orientation.signs 32 47 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a974975465938093a0839753425391439043635263426042753295415341649043903240a798a398739598759754a3546593809342539543914390436352435140519541 box22839_7_gram71_run0_eq (run_from_eq row22839Orientation.signs 32 15 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a9749754 box22839_7_gram71_run32_eq (box22839_7_gram71_run64_eq))

def box22839_7_gram71 : Tree 12 := .close 79 0xa5b995a8a5b6b9a6a6b5a974659398536352a54195418531a64065ba85a9a798a198a098a5b6a6b59875a974975465938093975391439043635260427532a54195415341853164904390a64063403240a798a198a09873959875a974975465938093a0839753425391439043635263426042753295415341649043903240a798a398739598759754a3546593809342539543914390436352435140519541
private theorem box22839_7_gram71_checked : box22839_7_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram67_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram71_run (by decide +kernel)

def box22839_7_gram67 : Tree 12 := .split 10 0x6593753295414390634032404253914343515310 4 5 (150116134447112) box22839_7_gram68 box22839_7_gram71
private theorem box22839_7_gram67_checked : box22839_7_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram67_run box22839_7_gram67_left_eq box22839_7_gram67_right_eq box22839_7_gram68_checked box22839_7_gram71_checked

def box22839_7_gram61 : Tree 12 := .split 2 0x43754051 0 5 (185342517858401) box22839_7_gram62 box22839_7_gram67
private theorem box22839_7_gram61_checked : box22839_7_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram61_run box22839_7_gram61_left_eq box22839_7_gram61_right_eq box22839_7_gram62_checked box22839_7_gram67_checked

def box22839_7_gram39 : Tree 12 := .split 0 0x0 4 5 (138790687257739) box22839_7_gram40 box22839_7_gram61
private theorem box22839_7_gram39_checked : box22839_7_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram39_run box22839_7_gram39_left_eq box22839_7_gram39_right_eq box22839_7_gram40_checked box22839_7_gram61_checked

def box22839_7_gram37 : Tree 12 := .split 0 0x0 0 5 (163941665322826) box22839_7_gram38 box22839_7_gram39
theorem box22839_7_gram37_checked : box22839_7_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram37_run box22839_7_gram37_left_eq box22839_7_gram37_right_eq box22839_7_gram38_checked box22839_7_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
