module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds

/-! # Gram checks for row 22839 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_8_gram37_run : box22839_8_gram36_left.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram36_left :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram36_left

private def box22839_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram36_left 0 0 0 5 (164432082183782) false).map Grid.toRows)
private def box22839_8_gram37_left : Option (Grid 12) := box22839_8_gram37_leftRows.map Grid.ofRows
private theorem box22839_8_gram37_left_eq : splitChild? row22839Orientation.signs box22839_8_gram36_left 0 0 0 5 (164432082183782) false = box22839_8_gram37_left := by decide +kernel

private def box22839_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram36_left 0 0 0 5 (164432082183782) true).map Grid.toRows)
private def box22839_8_gram37_right : Option (Grid 12) := box22839_8_gram37_rightRows.map Grid.ofRows
private theorem box22839_8_gram37_right_eq : splitChild? row22839Orientation.signs box22839_8_gram36_left 0 0 0 5 (164432082183782) true = box22839_8_gram37_right := by decide +kernel

private def box22839_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram37_left.bind (run row22839Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22839_8_gram38_run0 : Option (Grid 12) := box22839_8_gram38_run0Rows.map Grid.ofRows
private theorem box22839_8_gram38_run0_eq : (box22839_8_gram37_left.bind (run row22839Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150)) = box22839_8_gram38_run0 := by decide +kernel

private theorem box22839_8_gram38_run : box22839_8_gram37_left.bind (run row22839Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150) = box22839_8_gram38_run0 :=
  box22839_8_gram38_run0_eq

def box22839_8_gram38 : Tree 12 := .close 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150
private theorem box22839_8_gram38_checked : box22839_8_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram38_run (by decide +kernel)

private theorem box22839_8_gram39_run : box22839_8_gram37_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram37_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram37_right

private def box22839_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram37_right 0 0 4 5 (139403343787288) false).map Grid.toRows)
private def box22839_8_gram39_left : Option (Grid 12) := box22839_8_gram39_leftRows.map Grid.ofRows
private theorem box22839_8_gram39_left_eq : splitChild? row22839Orientation.signs box22839_8_gram37_right 0 0 4 5 (139403343787288) false = box22839_8_gram39_left := by decide +kernel

private def box22839_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram37_right 0 0 4 5 (139403343787288) true).map Grid.toRows)
private def box22839_8_gram39_right : Option (Grid 12) := box22839_8_gram39_rightRows.map Grid.ofRows
private theorem box22839_8_gram39_right_eq : splitChild? row22839Orientation.signs box22839_8_gram37_right 0 0 4 5 (139403343787288) true = box22839_8_gram39_right := by decide +kernel

private def box22839_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram39_left.bind (run row22839Orientation.signs 1 0x9541))).map Grid.toRows)
private def box22839_8_gram40_run0 : Option (Grid 12) := box22839_8_gram40_run0Rows.map Grid.ofRows
private theorem box22839_8_gram40_run0_eq : (box22839_8_gram39_left.bind (run row22839Orientation.signs 1 0x9541)) = box22839_8_gram40_run0 := by decide +kernel

private theorem box22839_8_gram40_run : box22839_8_gram39_left.bind (run row22839Orientation.signs 1 0x9541) = box22839_8_gram40_run0 :=
  box22839_8_gram40_run0_eq

private def box22839_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram40_run0 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22839_8_gram40_left : Option (Grid 12) := box22839_8_gram40_leftRows.map Grid.ofRows
private theorem box22839_8_gram40_left_eq : splitChild? row22839Orientation.signs box22839_8_gram40_run0 0 0 0 5 (185772444242345) false = box22839_8_gram40_left := by decide +kernel

private def box22839_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram40_run0 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22839_8_gram40_right : Option (Grid 12) := box22839_8_gram40_rightRows.map Grid.ofRows
private theorem box22839_8_gram40_right_eq : splitChild? row22839Orientation.signs box22839_8_gram40_run0 0 0 0 5 (185772444242345) true = box22839_8_gram40_right := by decide +kernel

private def box22839_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram40_left.bind (run row22839Orientation.signs 11 0xb062b265654064906052753273514051853165405310))).map Grid.toRows)
private def box22839_8_gram41_run0 : Option (Grid 12) := box22839_8_gram41_run0Rows.map Grid.ofRows
private theorem box22839_8_gram41_run0_eq : (box22839_8_gram40_left.bind (run row22839Orientation.signs 11 0xb062b265654064906052753273514051853165405310)) = box22839_8_gram41_run0 := by decide +kernel

private theorem box22839_8_gram41_run : box22839_8_gram40_left.bind (run row22839Orientation.signs 11 0xb062b265654064906052753273514051853165405310) = box22839_8_gram41_run0 :=
  box22839_8_gram41_run0_eq

private def box22839_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram41_run0 0 0 4 5 (128118433368351) false).map Grid.toRows)
private def box22839_8_gram41_left : Option (Grid 12) := box22839_8_gram41_leftRows.map Grid.ofRows
private theorem box22839_8_gram41_left_eq : splitChild? row22839Orientation.signs box22839_8_gram41_run0 0 0 4 5 (128118433368351) false = box22839_8_gram41_left := by decide +kernel

private def box22839_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram41_run0 0 0 4 5 (128118433368351) true).map Grid.toRows)
private def box22839_8_gram41_right : Option (Grid 12) := box22839_8_gram41_rightRows.map Grid.ofRows
private theorem box22839_8_gram41_right_eq : splitChild? row22839Orientation.signs box22839_8_gram41_run0 0 0 4 5 (128118433368351) true = box22839_8_gram41_right := by decide +kernel

private def box22839_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram41_left.bind (run row22839Orientation.signs 27 0xb8a4b854854184bab4a88475b8a4b8548541b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540))).map Grid.toRows)
private def box22839_8_gram42_run0 : Option (Grid 12) := box22839_8_gram42_run0Rows.map Grid.ofRows
private theorem box22839_8_gram42_run0_eq : (box22839_8_gram41_left.bind (run row22839Orientation.signs 27 0xb8a4b854854184bab4a88475b8a4b8548541b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540)) = box22839_8_gram42_run0 := by decide +kernel

private theorem box22839_8_gram42_run : box22839_8_gram41_left.bind (run row22839Orientation.signs 27 0xb8a4b854854184bab4a88475b8a4b8548541b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540) = box22839_8_gram42_run0 :=
  box22839_8_gram42_run0_eq

def box22839_8_gram42 : Tree 12 := .close 27 0xb8a4b854854184bab4a88475b8a4b8548541b46084bab895b054b960b460b9a6b0549853b0628571b46095408475b265715440516540
private theorem box22839_8_gram42_checked : box22839_8_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram42_run (by decide +kernel)

private def box22839_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram41_right.bind (run row22839Orientation.signs 6 0xb460b9a6b062b26565404051))).map Grid.toRows)
private def box22839_8_gram43_run0 : Option (Grid 12) := box22839_8_gram43_run0Rows.map Grid.ofRows
private theorem box22839_8_gram43_run0_eq : (box22839_8_gram41_right.bind (run row22839Orientation.signs 6 0xb460b9a6b062b26565404051)) = box22839_8_gram43_run0 := by decide +kernel

private theorem box22839_8_gram43_run : box22839_8_gram41_right.bind (run row22839Orientation.signs 6 0xb460b9a6b062b26565404051) = box22839_8_gram43_run0 :=
  box22839_8_gram43_run0_eq

private def box22839_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram43_run0 0 0 0 5 (175102263213063) false).map Grid.toRows)
private def box22839_8_gram43_left : Option (Grid 12) := box22839_8_gram43_leftRows.map Grid.ofRows
private theorem box22839_8_gram43_left_eq : splitChild? row22839Orientation.signs box22839_8_gram43_run0 0 0 0 5 (175102263213063) false = box22839_8_gram43_left := by decide +kernel

private def box22839_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram43_run0 0 0 0 5 (175102263213063) true).map Grid.toRows)
private def box22839_8_gram43_right : Option (Grid 12) := box22839_8_gram43_rightRows.map Grid.ofRows
private theorem box22839_8_gram43_right_eq : splitChild? row22839Orientation.signs box22839_8_gram43_run0 0 0 0 5 (175102263213063) true = box22839_8_gram43_right := by decide +kernel

private def box22839_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram43_left.bind (run row22839Orientation.signs 11 0x84bab8959853b960b4608475b0546052853195405310))).map Grid.toRows)
private def box22839_8_gram44_run0 : Option (Grid 12) := box22839_8_gram44_run0Rows.map Grid.ofRows
private theorem box22839_8_gram44_run0_eq : (box22839_8_gram43_left.bind (run row22839Orientation.signs 11 0x84bab8959853b960b4608475b0546052853195405310)) = box22839_8_gram44_run0 := by decide +kernel

private theorem box22839_8_gram44_run : box22839_8_gram43_left.bind (run row22839Orientation.signs 11 0x84bab8959853b960b4608475b0546052853195405310) = box22839_8_gram44_run0 :=
  box22839_8_gram44_run0_eq

def box22839_8_gram44 : Tree 12 := .close 11 0x84bab8959853b960b4608475b0546052853195405310
private theorem box22839_8_gram44_checked : box22839_8_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram44_run (by decide +kernel)

private def box22839_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram43_right.bind (run row22839Orientation.signs 21 0x8043804284bab895b8a482534253b960b460843032108475b05498538271435140518531215095405310))).map Grid.toRows)
private def box22839_8_gram45_run0 : Option (Grid 12) := box22839_8_gram45_run0Rows.map Grid.ofRows
private theorem box22839_8_gram45_run0_eq : (box22839_8_gram43_right.bind (run row22839Orientation.signs 21 0x8043804284bab895b8a482534253b960b460843032108475b05498538271435140518531215095405310)) = box22839_8_gram45_run0 := by decide +kernel

private theorem box22839_8_gram45_run : box22839_8_gram43_right.bind (run row22839Orientation.signs 21 0x8043804284bab895b8a482534253b960b460843032108475b05498538271435140518531215095405310) = box22839_8_gram45_run0 :=
  box22839_8_gram45_run0_eq

def box22839_8_gram45 : Tree 12 := .close 21 0x8043804284bab895b8a482534253b960b460843032108475b05498538271435140518531215095405310
private theorem box22839_8_gram45_checked : box22839_8_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram45_run (by decide +kernel)

def box22839_8_gram43 : Tree 12 := .split 6 0xb460b9a6b062b26565404051 0 5 (175102263213063) box22839_8_gram44 box22839_8_gram45
private theorem box22839_8_gram43_checked : box22839_8_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram43_run box22839_8_gram43_left_eq box22839_8_gram43_right_eq box22839_8_gram44_checked box22839_8_gram45_checked

def box22839_8_gram41 : Tree 12 := .split 11 0xb062b265654064906052753273514051853165405310 4 5 (128118433368351) box22839_8_gram42 box22839_8_gram43
private theorem box22839_8_gram41_checked : box22839_8_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram41_run box22839_8_gram41_left_eq box22839_8_gram41_right_eq box22839_8_gram42_checked box22839_8_gram43_checked

private theorem box22839_8_gram46_run : box22839_8_gram40_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram40_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram40_right

private def box22839_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram40_right 0 0 4 5 (128118433368351) false).map Grid.toRows)
private def box22839_8_gram46_left : Option (Grid 12) := box22839_8_gram46_leftRows.map Grid.ofRows
private theorem box22839_8_gram46_left_eq : splitChild? row22839Orientation.signs box22839_8_gram40_right 0 0 4 5 (128118433368351) false = box22839_8_gram46_left := by decide +kernel

private def box22839_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram40_right 0 0 4 5 (128118433368351) true).map Grid.toRows)
private def box22839_8_gram46_right : Option (Grid 12) := box22839_8_gram46_rightRows.map Grid.ofRows
private theorem box22839_8_gram46_right_eq : splitChild? row22839Orientation.signs box22839_8_gram40_right 0 0 4 5 (128118433368351) true = box22839_8_gram46_right := by decide +kernel

private theorem box22839_8_gram47_run : box22839_8_gram46_left.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram46_left :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram46_left

private def box22839_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram46_left 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22839_8_gram47_left : Option (Grid 12) := box22839_8_gram47_leftRows.map Grid.ofRows
private theorem box22839_8_gram47_left_eq : splitChild? row22839Orientation.signs box22839_8_gram46_left 0 0 0 5 (196442625271626) false = box22839_8_gram47_left := by decide +kernel

private def box22839_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram46_left 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22839_8_gram47_right : Option (Grid 12) := box22839_8_gram47_rightRows.map Grid.ofRows
private theorem box22839_8_gram47_right_eq : splitChild? row22839Orientation.signs box22839_8_gram46_left 0 0 0 5 (196442625271626) true = box22839_8_gram47_right := by decide +kernel

private def box22839_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram47_left.bind (run row22839Orientation.signs 8 0x64903210605240518531215065405310))).map Grid.toRows)
private def box22839_8_gram48_run0 : Option (Grid 12) := box22839_8_gram48_run0Rows.map Grid.ofRows
private theorem box22839_8_gram48_run0_eq : (box22839_8_gram47_left.bind (run row22839Orientation.signs 8 0x64903210605240518531215065405310)) = box22839_8_gram48_run0 := by decide +kernel

private theorem box22839_8_gram48_run : box22839_8_gram47_left.bind (run row22839Orientation.signs 8 0x64903210605240518531215065405310) = box22839_8_gram48_run0 :=
  box22839_8_gram48_run0_eq

private def box22839_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram48_run0 0 0 4 5 (122475978158883) false).map Grid.toRows)
private def box22839_8_gram48_left : Option (Grid 12) := box22839_8_gram48_leftRows.map Grid.ofRows
private theorem box22839_8_gram48_left_eq : splitChild? row22839Orientation.signs box22839_8_gram48_run0 0 0 4 5 (122475978158883) false = box22839_8_gram48_left := by decide +kernel

private def box22839_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram48_run0 0 0 4 5 (122475978158883) true).map Grid.toRows)
private def box22839_8_gram48_right : Option (Grid 12) := box22839_8_gram48_rightRows.map Grid.ofRows
private theorem box22839_8_gram48_right_eq : splitChild? row22839Orientation.signs box22839_8_gram48_run0 0 0 4 5 (122475978158883) true = box22839_8_gram48_right := by decide +kernel

private def box22839_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram48_left.bind (run row22839Orientation.signs 25 0x82538543824384bab895b960b460b9a6b0546490b4609853b062605285718271954065408475b26571544253435140516540))).map Grid.toRows)
private def box22839_8_gram49_run0 : Option (Grid 12) := box22839_8_gram49_run0Rows.map Grid.ofRows
private theorem box22839_8_gram49_run0_eq : (box22839_8_gram48_left.bind (run row22839Orientation.signs 25 0x82538543824384bab895b960b460b9a6b0546490b4609853b062605285718271954065408475b26571544253435140516540)) = box22839_8_gram49_run0 := by decide +kernel

private theorem box22839_8_gram49_run : box22839_8_gram48_left.bind (run row22839Orientation.signs 25 0x82538543824384bab895b960b460b9a6b0546490b4609853b062605285718271954065408475b26571544253435140516540) = box22839_8_gram49_run0 :=
  box22839_8_gram49_run0_eq

def box22839_8_gram49 : Tree 12 := .close 25 0x82538543824384bab895b960b460b9a6b0546490b4609853b062605285718271954065408475b26571544253435140516540
private theorem box22839_8_gram49_checked : box22839_8_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram49_run (by decide +kernel)

private def box22839_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram48_right.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b460b054b043b9a6b354b4609853b043803282718475b3544253435140519540))).map Grid.toRows)
private def box22839_8_gram50_run0 : Option (Grid 12) := box22839_8_gram50_run0Rows.map Grid.ofRows
private theorem box22839_8_gram50_run0_eq : (box22839_8_gram48_right.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b460b054b043b9a6b354b4609853b043803282718475b3544253435140519540)) = box22839_8_gram50_run0 := by decide +kernel

private theorem box22839_8_gram50_run : box22839_8_gram48_right.bind (run row22839Orientation.signs 22 0x80438042824084bab895b960b460b054b043b9a6b354b4609853b043803282718475b3544253435140519540) = box22839_8_gram50_run0 :=
  box22839_8_gram50_run0_eq

def box22839_8_gram50 : Tree 12 := .close 22 0x80438042824084bab895b960b460b054b043b9a6b354b4609853b043803282718475b3544253435140519540
private theorem box22839_8_gram50_checked : box22839_8_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram50_run (by decide +kernel)

def box22839_8_gram48 : Tree 12 := .split 8 0x64903210605240518531215065405310 4 5 (122475978158883) box22839_8_gram49 box22839_8_gram50
private theorem box22839_8_gram48_checked : box22839_8_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram48_run box22839_8_gram48_left_eq box22839_8_gram48_right_eq box22839_8_gram49_checked box22839_8_gram50_checked

private def box22839_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram47_right.bind (run row22839Orientation.signs 4 0x9143435121505310))).map Grid.toRows)
private def box22839_8_gram51_run0 : Option (Grid 12) := box22839_8_gram51_run0Rows.map Grid.ofRows
private theorem box22839_8_gram51_run0_eq : (box22839_8_gram47_right.bind (run row22839Orientation.signs 4 0x9143435121505310)) = box22839_8_gram51_run0 := by decide +kernel

private theorem box22839_8_gram51_run : box22839_8_gram47_right.bind (run row22839Orientation.signs 4 0x9143435121505310) = box22839_8_gram51_run0 :=
  box22839_8_gram51_run0_eq

private def box22839_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram51_run0 0 0 4 5 (122475978158883) false).map Grid.toRows)
private def box22839_8_gram51_left : Option (Grid 12) := box22839_8_gram51_leftRows.map Grid.ofRows
private theorem box22839_8_gram51_left_eq : splitChild? row22839Orientation.signs box22839_8_gram51_run0 0 0 4 5 (122475978158883) false = box22839_8_gram51_left := by decide +kernel

private def box22839_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram51_run0 0 0 4 5 (122475978158883) true).map Grid.toRows)
private def box22839_8_gram51_right : Option (Grid 12) := box22839_8_gram51_rightRows.map Grid.ofRows
private theorem box22839_8_gram51_right_eq : splitChild? row22839Orientation.signs box22839_8_gram51_run0 0 0 4 5 (122475978158883) true = box22839_8_gram51_right := by decide +kernel

private def box22839_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram51_left.bind (run row22839Orientation.signs 7 0xb9a6b495b3549541649090434351))).map Grid.toRows)
private def box22839_8_gram52_run0 : Option (Grid 12) := box22839_8_gram52_run0Rows.map Grid.ofRows
private theorem box22839_8_gram52_run0_eq : (box22839_8_gram51_left.bind (run row22839Orientation.signs 7 0xb9a6b495b3549541649090434351)) = box22839_8_gram52_run0 := by decide +kernel

private theorem box22839_8_gram52_run : box22839_8_gram51_left.bind (run row22839Orientation.signs 7 0xb9a6b495b3549541649090434351) = box22839_8_gram52_run0 :=
  box22839_8_gram52_run0_eq

private def box22839_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram52_run0 0 0 0 5 (201777715786267) false).map Grid.toRows)
private def box22839_8_gram52_left : Option (Grid 12) := box22839_8_gram52_leftRows.map Grid.ofRows
private theorem box22839_8_gram52_left_eq : splitChild? row22839Orientation.signs box22839_8_gram52_run0 0 0 0 5 (201777715786267) false = box22839_8_gram52_left := by decide +kernel

private def box22839_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram52_run0 0 0 0 5 (201777715786267) true).map Grid.toRows)
private def box22839_8_gram52_right : Option (Grid 12) := box22839_8_gram52_rightRows.map Grid.ofRows
private theorem box22839_8_gram52_right_eq : splitChild? row22839Orientation.signs box22839_8_gram52_run0 0 0 0 5 (201777715786267) true = box22839_8_gram52_right := by decide +kernel

private def box22839_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram52_left.bind (run row22839Orientation.signs 26 0x8432824184bab8959853425385328271b960b460954032107154b0549543b0436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_8_gram53_run0 : Option (Grid 12) := box22839_8_gram53_run0Rows.map Grid.ofRows
private theorem box22839_8_gram53_run0_eq : (box22839_8_gram52_left.bind (run row22839Orientation.signs 26 0x8432824184bab8959853425385328271b960b460954032107154b0549543b0436052753273514351405185313250215065405310)) = box22839_8_gram53_run0 := by decide +kernel

private theorem box22839_8_gram53_run : box22839_8_gram52_left.bind (run row22839Orientation.signs 26 0x8432824184bab8959853425385328271b960b460954032107154b0549543b0436052753273514351405185313250215065405310) = box22839_8_gram53_run0 :=
  box22839_8_gram53_run0_eq

def box22839_8_gram53 : Tree 12 := .close 26 0x8432824184bab8959853425385328271b960b460954032107154b0549543b0436052753273514351405185313250215065405310
private theorem box22839_8_gram53_checked : box22839_8_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram53_run (by decide +kernel)

private def box22839_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram52_right.bind (run row22839Orientation.signs 20 0x8432824184bab8958271b960b460b0957154b054985342539543b043753243514051325021505310))).map Grid.toRows)
private def box22839_8_gram54_run0 : Option (Grid 12) := box22839_8_gram54_run0Rows.map Grid.ofRows
private theorem box22839_8_gram54_run0_eq : (box22839_8_gram52_right.bind (run row22839Orientation.signs 20 0x8432824184bab8958271b960b460b0957154b054985342539543b043753243514051325021505310)) = box22839_8_gram54_run0 := by decide +kernel

private theorem box22839_8_gram54_run : box22839_8_gram52_right.bind (run row22839Orientation.signs 20 0x8432824184bab8958271b960b460b0957154b054985342539543b043753243514051325021505310) = box22839_8_gram54_run0 :=
  box22839_8_gram54_run0_eq

def box22839_8_gram54 : Tree 12 := .close 20 0x8432824184bab8958271b960b460b0957154b054985342539543b043753243514051325021505310
private theorem box22839_8_gram54_checked : box22839_8_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram54_run (by decide +kernel)

def box22839_8_gram52 : Tree 12 := .split 7 0xb9a6b495b3549541649090434351 0 5 (201777715786267) box22839_8_gram53 box22839_8_gram54
private theorem box22839_8_gram52_checked : box22839_8_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram52_run box22839_8_gram52_left_eq box22839_8_gram52_right_eq box22839_8_gram53_checked box22839_8_gram54_checked

private def box22839_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram51_right.bind (run row22839Orientation.signs 27 0x80438042824084bab895847575328032b960b4603240b9a6b05498534253b043827164903240b495b354425395439043435140519541))).map Grid.toRows)
private def box22839_8_gram55_run0 : Option (Grid 12) := box22839_8_gram55_run0Rows.map Grid.ofRows
private theorem box22839_8_gram55_run0_eq : (box22839_8_gram51_right.bind (run row22839Orientation.signs 27 0x80438042824084bab895847575328032b960b4603240b9a6b05498534253b043827164903240b495b354425395439043435140519541)) = box22839_8_gram55_run0 := by decide +kernel

private theorem box22839_8_gram55_run : box22839_8_gram51_right.bind (run row22839Orientation.signs 27 0x80438042824084bab895847575328032b960b4603240b9a6b05498534253b043827164903240b495b354425395439043435140519541) = box22839_8_gram55_run0 :=
  box22839_8_gram55_run0_eq

def box22839_8_gram55 : Tree 12 := .close 27 0x80438042824084bab895847575328032b960b4603240b9a6b05498534253b043827164903240b495b354425395439043435140519541
private theorem box22839_8_gram55_checked : box22839_8_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram55_run (by decide +kernel)

def box22839_8_gram51 : Tree 12 := .split 4 0x9143435121505310 4 5 (122475978158883) box22839_8_gram52 box22839_8_gram55
private theorem box22839_8_gram51_checked : box22839_8_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram51_run box22839_8_gram51_left_eq box22839_8_gram51_right_eq box22839_8_gram52_checked box22839_8_gram55_checked

def box22839_8_gram47 : Tree 12 := .split 0 0x0 0 5 (196442625271626) box22839_8_gram48 box22839_8_gram51
private theorem box22839_8_gram47_checked : box22839_8_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram47_run box22839_8_gram47_left_eq box22839_8_gram47_right_eq box22839_8_gram48_checked box22839_8_gram51_checked

private theorem box22839_8_gram56_run : box22839_8_gram46_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram46_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram46_right

private def box22839_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram46_right 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22839_8_gram56_left : Option (Grid 12) := box22839_8_gram56_leftRows.map Grid.ofRows
private theorem box22839_8_gram56_left_eq : splitChild? row22839Orientation.signs box22839_8_gram46_right 0 0 0 5 (196442625271626) false = box22839_8_gram56_left := by decide +kernel

private def box22839_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram46_right 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22839_8_gram56_right : Option (Grid 12) := box22839_8_gram56_rightRows.map Grid.ofRows
private theorem box22839_8_gram56_right_eq : splitChild? row22839Orientation.signs box22839_8_gram46_right 0 0 0 5 (196442625271626) true = box22839_8_gram56_right := by decide +kernel

private def box22839_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram56_left.bind (run row22839Orientation.signs 8 0xb354b460605243514051215065405310))).map Grid.toRows)
private def box22839_8_gram57_run0 : Option (Grid 12) := box22839_8_gram57_run0Rows.map Grid.ofRows
private theorem box22839_8_gram57_run0_eq : (box22839_8_gram56_left.bind (run row22839Orientation.signs 8 0xb354b460605243514051215065405310)) = box22839_8_gram57_run0 := by decide +kernel

private theorem box22839_8_gram57_run : box22839_8_gram56_left.bind (run row22839Orientation.signs 8 0xb354b460605243514051215065405310) = box22839_8_gram57_run0 :=
  box22839_8_gram57_run0_eq

private def box22839_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram57_run0 0 0 4 5 (133760888577819) false).map Grid.toRows)
private def box22839_8_gram57_left : Option (Grid 12) := box22839_8_gram57_leftRows.map Grid.ofRows
private theorem box22839_8_gram57_left_eq : splitChild? row22839Orientation.signs box22839_8_gram57_run0 0 0 4 5 (133760888577819) false = box22839_8_gram57_left := by decide +kernel

private def box22839_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram57_run0 0 0 4 5 (133760888577819) true).map Grid.toRows)
private def box22839_8_gram57_right : Option (Grid 12) := box22839_8_gram57_rightRows.map Grid.ofRows
private theorem box22839_8_gram57_right_eq : splitChild? row22839Orientation.signs box22839_8_gram57_run0 0 0 4 5 (133760888577819) true = box22839_8_gram57_right := by decide +kernel

private def box22839_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram57_left.bind (run row22839Orientation.signs 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051))).map Grid.toRows)
private def box22839_8_gram58_run0 : Option (Grid 12) := box22839_8_gram58_run0Rows.map Grid.ofRows
private theorem box22839_8_gram58_run0_eq : (box22839_8_gram57_left.bind (run row22839Orientation.signs 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051)) = box22839_8_gram58_run0 := by decide +kernel

private theorem box22839_8_gram58_run : box22839_8_gram57_left.bind (run row22839Orientation.signs 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051) = box22839_8_gram58_run0 :=
  box22839_8_gram58_run0_eq

def box22839_8_gram58 : Tree 12 := .close 23 0x80438042824084bab895b960b460b9a68095b0549853b043827195416490b4608475b35442539143b04343514051
private theorem box22839_8_gram58_checked : box22839_8_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram58_run (by decide +kernel)

private def box22839_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram57_right.bind (run row22839Orientation.signs 21 0x8043804284bab89542538271b960b4603240b9a6b05498534253b04395416490b3549143904343514051))).map Grid.toRows)
private def box22839_8_gram59_run0 : Option (Grid 12) := box22839_8_gram59_run0Rows.map Grid.ofRows
private theorem box22839_8_gram59_run0_eq : (box22839_8_gram57_right.bind (run row22839Orientation.signs 21 0x8043804284bab89542538271b960b4603240b9a6b05498534253b04395416490b3549143904343514051)) = box22839_8_gram59_run0 := by decide +kernel

private theorem box22839_8_gram59_run : box22839_8_gram57_right.bind (run row22839Orientation.signs 21 0x8043804284bab89542538271b960b4603240b9a6b05498534253b04395416490b3549143904343514051) = box22839_8_gram59_run0 :=
  box22839_8_gram59_run0_eq

def box22839_8_gram59 : Tree 12 := .close 21 0x8043804284bab89542538271b960b4603240b9a6b05498534253b04395416490b3549143904343514051
private theorem box22839_8_gram59_checked : box22839_8_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram59_run (by decide +kernel)

def box22839_8_gram57 : Tree 12 := .split 8 0xb354b460605243514051215065405310 4 5 (133760888577819) box22839_8_gram58 box22839_8_gram59
private theorem box22839_8_gram57_checked : box22839_8_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram57_run box22839_8_gram57_left_eq box22839_8_gram57_right_eq box22839_8_gram58_checked box22839_8_gram59_checked

private def box22839_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram56_right.bind (run row22839Orientation.signs 14 0x3210b9a62153a6403210a09521539543914343514051325021505310))).map Grid.toRows)
private def box22839_8_gram60_run0 : Option (Grid 12) := box22839_8_gram60_run0Rows.map Grid.ofRows
private theorem box22839_8_gram60_run0_eq : (box22839_8_gram56_right.bind (run row22839Orientation.signs 14 0x3210b9a62153a6403210a09521539543914343514051325021505310)) = box22839_8_gram60_run0 := by decide +kernel

private theorem box22839_8_gram60_run : box22839_8_gram56_right.bind (run row22839Orientation.signs 14 0x3210b9a62153a6403210a09521539543914343514051325021505310) = box22839_8_gram60_run0 :=
  box22839_8_gram60_run0_eq

private def box22839_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram60_run0 0 0 4 5 (133760888577819) false).map Grid.toRows)
private def box22839_8_gram60_left : Option (Grid 12) := box22839_8_gram60_leftRows.map Grid.ofRows
private theorem box22839_8_gram60_left_eq : splitChild? row22839Orientation.signs box22839_8_gram60_run0 0 0 4 5 (133760888577819) false = box22839_8_gram60_left := by decide +kernel

private def box22839_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram60_run0 0 0 4 5 (133760888577819) true).map Grid.toRows)
private def box22839_8_gram60_right : Option (Grid 12) := box22839_8_gram60_rightRows.map Grid.ofRows
private theorem box22839_8_gram60_right_eq : splitChild? row22839Orientation.signs box22839_8_gram60_run0 0 0 4 5 (133760888577819) true = box22839_8_gram60_right := by decide +kernel

private def box22839_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram60_left.bind (run row22839Orientation.signs 18 0x80438042824084bab8958271b960b4608430b054809398534253b043b495b35440519541))).map Grid.toRows)
private def box22839_8_gram61_run0 : Option (Grid 12) := box22839_8_gram61_run0Rows.map Grid.ofRows
private theorem box22839_8_gram61_run0_eq : (box22839_8_gram60_left.bind (run row22839Orientation.signs 18 0x80438042824084bab8958271b960b4608430b054809398534253b043b495b35440519541)) = box22839_8_gram61_run0 := by decide +kernel

private theorem box22839_8_gram61_run : box22839_8_gram60_left.bind (run row22839Orientation.signs 18 0x80438042824084bab8958271b960b4608430b054809398534253b043b495b35440519541) = box22839_8_gram61_run0 :=
  box22839_8_gram61_run0_eq

def box22839_8_gram61 : Tree 12 := .close 18 0x80438042824084bab8958271b960b4608430b054809398534253b043b495b35440519541
private theorem box22839_8_gram61_checked : box22839_8_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram61_run (by decide +kernel)

private def box22839_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram60_right.bind (run row22839Orientation.signs 30 0x854185ba84baa5b9b8a9b895b960b460a540a598b095b054a083b0526042a0416490a398b295a354a154809398539253425395439043435140519541))).map Grid.toRows)
private def box22839_8_gram62_run0 : Option (Grid 12) := box22839_8_gram62_run0Rows.map Grid.ofRows
private theorem box22839_8_gram62_run0_eq : (box22839_8_gram60_right.bind (run row22839Orientation.signs 30 0x854185ba84baa5b9b8a9b895b960b460a540a598b095b054a083b0526042a0416490a398b295a354a154809398539253425395439043435140519541)) = box22839_8_gram62_run0 := by decide +kernel

private theorem box22839_8_gram62_run : box22839_8_gram60_right.bind (run row22839Orientation.signs 30 0x854185ba84baa5b9b8a9b895b960b460a540a598b095b054a083b0526042a0416490a398b295a354a154809398539253425395439043435140519541) = box22839_8_gram62_run0 :=
  box22839_8_gram62_run0_eq

def box22839_8_gram62 : Tree 12 := .close 30 0x854185ba84baa5b9b8a9b895b960b460a540a598b095b054a083b0526042a0416490a398b295a354a154809398539253425395439043435140519541
private theorem box22839_8_gram62_checked : box22839_8_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram62_run (by decide +kernel)

def box22839_8_gram60 : Tree 12 := .split 14 0x3210b9a62153a6403210a09521539543914343514051325021505310 4 5 (133760888577819) box22839_8_gram61 box22839_8_gram62
private theorem box22839_8_gram60_checked : box22839_8_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram60_run box22839_8_gram60_left_eq box22839_8_gram60_right_eq box22839_8_gram61_checked box22839_8_gram62_checked

def box22839_8_gram56 : Tree 12 := .split 0 0x0 0 5 (196442625271626) box22839_8_gram57 box22839_8_gram60
private theorem box22839_8_gram56_checked : box22839_8_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram56_run box22839_8_gram56_left_eq box22839_8_gram56_right_eq box22839_8_gram57_checked box22839_8_gram60_checked

def box22839_8_gram46 : Tree 12 := .split 0 0x0 4 5 (128118433368351) box22839_8_gram47 box22839_8_gram56
private theorem box22839_8_gram46_checked : box22839_8_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram46_run box22839_8_gram46_left_eq box22839_8_gram46_right_eq box22839_8_gram47_checked box22839_8_gram56_checked

def box22839_8_gram40 : Tree 12 := .split 1 0x9541 0 5 (185772444242345) box22839_8_gram41 box22839_8_gram46
private theorem box22839_8_gram40_checked : box22839_8_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram40_run box22839_8_gram40_left_eq box22839_8_gram40_right_eq box22839_8_gram41_checked box22839_8_gram46_checked

private def box22839_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram39_right.bind (run row22839Orientation.signs 2 0x43754051))).map Grid.toRows)
private def box22839_8_gram63_run0 : Option (Grid 12) := box22839_8_gram63_run0Rows.map Grid.ofRows
private theorem box22839_8_gram63_run0_eq : (box22839_8_gram39_right.bind (run row22839Orientation.signs 2 0x43754051)) = box22839_8_gram63_run0 := by decide +kernel

private theorem box22839_8_gram63_run : box22839_8_gram39_right.bind (run row22839Orientation.signs 2 0x43754051) = box22839_8_gram63_run0 :=
  box22839_8_gram63_run0_eq

private def box22839_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram63_run0 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22839_8_gram63_left : Option (Grid 12) := box22839_8_gram63_leftRows.map Grid.ofRows
private theorem box22839_8_gram63_left_eq : splitChild? row22839Orientation.signs box22839_8_gram63_run0 0 0 0 5 (185772444242345) false = box22839_8_gram63_left := by decide +kernel

private def box22839_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram63_run0 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22839_8_gram63_right : Option (Grid 12) := box22839_8_gram63_rightRows.map Grid.ofRows
private theorem box22839_8_gram63_right_eq : splitChild? row22839Orientation.signs box22839_8_gram63_run0 0 0 0 5 (185772444242345) true = box22839_8_gram63_right := by decide +kernel

private def box22839_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram63_left.bind (run row22839Orientation.signs 10 0x6490914360527532735143514051853165405310))).map Grid.toRows)
private def box22839_8_gram64_run0 : Option (Grid 12) := box22839_8_gram64_run0Rows.map Grid.ofRows
private theorem box22839_8_gram64_run0_eq : (box22839_8_gram63_left.bind (run row22839Orientation.signs 10 0x6490914360527532735143514051853165405310)) = box22839_8_gram64_run0 := by decide +kernel

private theorem box22839_8_gram64_run : box22839_8_gram63_left.bind (run row22839Orientation.signs 10 0x6490914360527532735143514051853165405310) = box22839_8_gram64_run0 :=
  box22839_8_gram64_run0_eq

private def box22839_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram64_run0 0 0 4 5 (150688254206224) false).map Grid.toRows)
private def box22839_8_gram64_left : Option (Grid 12) := box22839_8_gram64_leftRows.map Grid.ofRows
private theorem box22839_8_gram64_left_eq : splitChild? row22839Orientation.signs box22839_8_gram64_run0 0 0 4 5 (150688254206224) false = box22839_8_gram64_left := by decide +kernel

private def box22839_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram64_run0 0 0 4 5 (150688254206224) true).map Grid.toRows)
private def box22839_8_gram64_right : Option (Grid 12) := box22839_8_gram64_rightRows.map Grid.ofRows
private theorem box22839_8_gram64_right_eq : splitChild? row22839Orientation.signs box22839_8_gram64_run0 0 0 4 5 (150688254206224) true = box22839_8_gram64_right := by decide +kernel

private def box22839_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram64_left.bind (run row22839Orientation.signs 13 0xb154b051b460b154b054b051b460b154b051b460b154b9a64051))).map Grid.toRows)
private def box22839_8_gram65_run0 : Option (Grid 12) := box22839_8_gram65_run0Rows.map Grid.ofRows
private theorem box22839_8_gram65_run0_eq : (box22839_8_gram64_left.bind (run row22839Orientation.signs 13 0xb154b051b460b154b054b051b460b154b051b460b154b9a64051)) = box22839_8_gram65_run0 := by decide +kernel

private theorem box22839_8_gram65_run : box22839_8_gram64_left.bind (run row22839Orientation.signs 13 0xb154b051b460b154b054b051b460b154b051b460b154b9a64051) = box22839_8_gram65_run0 :=
  box22839_8_gram65_run0_eq

private def box22839_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram65_run0 0 0 0 5 (175102263213063) false).map Grid.toRows)
private def box22839_8_gram65_left : Option (Grid 12) := box22839_8_gram65_leftRows.map Grid.ofRows
private theorem box22839_8_gram65_left_eq : splitChild? row22839Orientation.signs box22839_8_gram65_run0 0 0 0 5 (175102263213063) false = box22839_8_gram65_left := by decide +kernel

private def box22839_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram65_run0 0 0 0 5 (175102263213063) true).map Grid.toRows)
private def box22839_8_gram65_right : Option (Grid 12) := box22839_8_gram65_rightRows.map Grid.ofRows
private theorem box22839_8_gram65_right_eq : splitChild? row22839Orientation.signs box22839_8_gram65_run0 0 0 0 5 (175102263213063) true = box22839_8_gram65_right := by decide +kernel

private def box22839_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram65_left.bind (run row22839Orientation.signs 11 0x84bab895b960b4608475b05498534051853195405310))).map Grid.toRows)
private def box22839_8_gram66_run0 : Option (Grid 12) := box22839_8_gram66_run0Rows.map Grid.ofRows
private theorem box22839_8_gram66_run0_eq : (box22839_8_gram65_left.bind (run row22839Orientation.signs 11 0x84bab895b960b4608475b05498534051853195405310)) = box22839_8_gram66_run0 := by decide +kernel

private theorem box22839_8_gram66_run : box22839_8_gram65_left.bind (run row22839Orientation.signs 11 0x84bab895b960b4608475b05498534051853195405310) = box22839_8_gram66_run0 :=
  box22839_8_gram66_run0_eq

def box22839_8_gram66 : Tree 12 := .close 11 0x84bab895b960b4608475b05498534051853195405310
private theorem box22839_8_gram66_checked : box22839_8_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram65_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram66_run (by decide +kernel)

private def box22839_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram65_right.bind (run row22839Orientation.signs 15 0x84bab895b8a498539541b960b460954084308475b054b0518531b4605310))).map Grid.toRows)
private def box22839_8_gram67_run0 : Option (Grid 12) := box22839_8_gram67_run0Rows.map Grid.ofRows
private theorem box22839_8_gram67_run0_eq : (box22839_8_gram65_right.bind (run row22839Orientation.signs 15 0x84bab895b8a498539541b960b460954084308475b054b0518531b4605310)) = box22839_8_gram67_run0 := by decide +kernel

private theorem box22839_8_gram67_run : box22839_8_gram65_right.bind (run row22839Orientation.signs 15 0x84bab895b8a498539541b960b460954084308475b054b0518531b4605310) = box22839_8_gram67_run0 :=
  box22839_8_gram67_run0_eq

def box22839_8_gram67 : Tree 12 := .close 15 0x84bab895b8a498539541b960b460954084308475b054b0518531b4605310
private theorem box22839_8_gram67_checked : box22839_8_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram67_run (by decide +kernel)

def box22839_8_gram65 : Tree 12 := .split 13 0xb154b051b460b154b054b051b460b154b051b460b154b9a64051 0 5 (175102263213063) box22839_8_gram66 box22839_8_gram67
private theorem box22839_8_gram65_checked : box22839_8_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram65_run box22839_8_gram65_left_eq box22839_8_gram65_right_eq box22839_8_gram66_checked box22839_8_gram67_checked

private def box22839_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram64_right.bind (run row22839Orientation.signs 32 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798a0989875a9749754a054a0839753805391437532857195414390954065403240a798a598a398a0958095987571949754a3549753425391434351405195419540))).map Grid.toRows)
private def box22839_8_gram68_run0 : Option (Grid 12) := box22839_8_gram68_run0Rows.map Grid.ofRows
private theorem box22839_8_gram68_run0_eq : (box22839_8_gram64_right.bind (run row22839Orientation.signs 32 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798a0989875a9749754a054a0839753805391437532857195414390954065403240a798a598a398a0958095987571949754a3549753425391434351405195419540)) = box22839_8_gram68_run0 := by decide +kernel

private def box22839_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram68_run0.bind (run row22839Orientation.signs 20 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798))).map Grid.toRows)
private def box22839_8_gram68_run32 : Option (Grid 12) := box22839_8_gram68_run32Rows.map Grid.ofRows
private theorem box22839_8_gram68_run32_eq : (box22839_8_gram68_run0.bind (run row22839Orientation.signs 20 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798)) = box22839_8_gram68_run32 := by decide +kernel

private theorem box22839_8_gram68_run : box22839_8_gram64_right.bind (run row22839Orientation.signs 52 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798a0989875a9749754a054a0839753805391437532857195414390954065403240a798a598a398a0958095987571949754a3549753425391434351405195419540) = box22839_8_gram68_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798a0989875a9749754a054a0839753805391437532857195414390954065403240a798a598a398a0958095987571949754a3549753425391434351405195419540 box22839_8_gram68_run0_eq (box22839_8_gram68_run32_eq)

def box22839_8_gram68 : Tree 12 := .close 52 0x60546490645065baa5b6a6b56052a640a54065baa098a5b6a6b59875a97497549541a640a540a798a0989875a9749754a054a0839753805391437532857195414390954065403240a798a598a398a0958095987571949754a3549753425391434351405195419540
private theorem box22839_8_gram68_checked : box22839_8_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram68_run (by decide +kernel)

def box22839_8_gram64 : Tree 12 := .split 10 0x6490914360527532735143514051853165405310 4 5 (150688254206224) box22839_8_gram65 box22839_8_gram68
private theorem box22839_8_gram64_checked : box22839_8_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram64_run box22839_8_gram64_left_eq box22839_8_gram64_right_eq box22839_8_gram65_checked box22839_8_gram68_checked

private def box22839_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram63_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_8_gram69_run0 : Option (Grid 12) := box22839_8_gram69_run0Rows.map Grid.ofRows
private theorem box22839_8_gram69_run0_eq : (box22839_8_gram63_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_8_gram69_run0 := by decide +kernel

private theorem box22839_8_gram69_run : box22839_8_gram63_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_8_gram69_run0 :=
  box22839_8_gram69_run0_eq

private def box22839_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram69_run0 0 0 4 5 (150688254206224) false).map Grid.toRows)
private def box22839_8_gram69_left : Option (Grid 12) := box22839_8_gram69_leftRows.map Grid.ofRows
private theorem box22839_8_gram69_left_eq : splitChild? row22839Orientation.signs box22839_8_gram69_run0 0 0 4 5 (150688254206224) false = box22839_8_gram69_left := by decide +kernel

private def box22839_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram69_run0 0 0 4 5 (150688254206224) true).map Grid.toRows)
private def box22839_8_gram69_right : Option (Grid 12) := box22839_8_gram69_rightRows.map Grid.ofRows
private theorem box22839_8_gram69_right_eq : splitChild? row22839Orientation.signs box22839_8_gram69_run0 0 0 4 5 (150688254206224) true = box22839_8_gram69_right := by decide +kernel

private def box22839_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram69_left.bind (run row22839Orientation.signs 4 0x95413240b9a64253))).map Grid.toRows)
private def box22839_8_gram70_run0 : Option (Grid 12) := box22839_8_gram70_run0Rows.map Grid.ofRows
private theorem box22839_8_gram70_run0_eq : (box22839_8_gram69_left.bind (run row22839Orientation.signs 4 0x95413240b9a64253)) = box22839_8_gram70_run0 := by decide +kernel

private theorem box22839_8_gram70_run : box22839_8_gram69_left.bind (run row22839Orientation.signs 4 0x95413240b9a64253) = box22839_8_gram70_run0 :=
  box22839_8_gram70_run0_eq

private def box22839_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram70_run0 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22839_8_gram70_left : Option (Grid 12) := box22839_8_gram70_leftRows.map Grid.ofRows
private theorem box22839_8_gram70_left_eq : splitChild? row22839Orientation.signs box22839_8_gram70_run0 0 0 0 5 (196442625271626) false = box22839_8_gram70_left := by decide +kernel

private def box22839_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram70_run0 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22839_8_gram70_right : Option (Grid 12) := box22839_8_gram70_rightRows.map Grid.ofRows
private theorem box22839_8_gram70_right_eq : splitChild? row22839Orientation.signs box22839_8_gram70_run0 0 0 0 5 (196442625271626) true = box22839_8_gram70_right := by decide +kernel

private def box22839_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram70_left.bind (run row22839Orientation.signs 29 0x80438042824084bab895b960b460b095b054b0526042b29580959853925342538271954164908430321091439043435180514051853121505310))).map Grid.toRows)
private def box22839_8_gram71_run0 : Option (Grid 12) := box22839_8_gram71_run0Rows.map Grid.ofRows
private theorem box22839_8_gram71_run0_eq : (box22839_8_gram70_left.bind (run row22839Orientation.signs 29 0x80438042824084bab895b960b460b095b054b0526042b29580959853925342538271954164908430321091439043435180514051853121505310)) = box22839_8_gram71_run0 := by decide +kernel

private theorem box22839_8_gram71_run : box22839_8_gram70_left.bind (run row22839Orientation.signs 29 0x80438042824084bab895b960b460b095b054b0526042b29580959853925342538271954164908430321091439043435180514051853121505310) = box22839_8_gram71_run0 :=
  box22839_8_gram71_run0_eq

def box22839_8_gram71 : Tree 12 := .close 29 0x80438042824084bab895b960b460b095b054b0526042b29580959853925342538271954164908430321091439043435180514051853121505310
private theorem box22839_8_gram71_checked : box22839_8_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram71_run (by decide +kernel)

private def box22839_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram70_right.bind (run row22839Orientation.signs 32 0x84bab895b8a498539543853282714390b960b46032408430b095b054809398534253215395439043b052604264904390b495b29542539543904343514051923121505310))).map Grid.toRows)
private def box22839_8_gram72_run0 : Option (Grid 12) := box22839_8_gram72_run0Rows.map Grid.ofRows
private theorem box22839_8_gram72_run0_eq : (box22839_8_gram70_right.bind (run row22839Orientation.signs 32 0x84bab895b8a498539543853282714390b960b46032408430b095b054809398534253215395439043b052604264904390b495b29542539543904343514051923121505310)) = box22839_8_gram72_run0 := by decide +kernel

private def box22839_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram72_run0.bind (run row22839Orientation.signs 2 0x84bab895))).map Grid.toRows)
private def box22839_8_gram72_run32 : Option (Grid 12) := box22839_8_gram72_run32Rows.map Grid.ofRows
private theorem box22839_8_gram72_run32_eq : (box22839_8_gram72_run0.bind (run row22839Orientation.signs 2 0x84bab895)) = box22839_8_gram72_run32 := by decide +kernel

private theorem box22839_8_gram72_run : box22839_8_gram70_right.bind (run row22839Orientation.signs 34 0x84bab895b8a498539543853282714390b960b46032408430b095b054809398534253215395439043b052604264904390b495b29542539543904343514051923121505310) = box22839_8_gram72_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x84bab895b8a498539543853282714390b960b46032408430b095b054809398534253215395439043b052604264904390b495b29542539543904343514051923121505310 box22839_8_gram72_run0_eq (box22839_8_gram72_run32_eq)

def box22839_8_gram72 : Tree 12 := .close 34 0x84bab895b8a498539543853282714390b960b46032408430b095b054809398534253215395439043b052604264904390b495b29542539543904343514051923121505310
private theorem box22839_8_gram72_checked : box22839_8_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram72_run (by decide +kernel)

def box22839_8_gram70 : Tree 12 := .split 4 0x95413240b9a64253 0 5 (196442625271626) box22839_8_gram71 box22839_8_gram72
private theorem box22839_8_gram70_checked : box22839_8_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram69_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram70_run box22839_8_gram70_left_eq box22839_8_gram70_right_eq box22839_8_gram71_checked box22839_8_gram72_checked

private def box22839_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram69_right.bind (run row22839Orientation.signs 32 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240a798a198a09873959875a974975465938093a08397534253914360427532954153416490439063403240a79898759754a3548093425391439043435140519541))).map Grid.toRows)
private def box22839_8_gram73_run0 : Option (Grid 12) := box22839_8_gram73_run0Rows.map Grid.ofRows
private theorem box22839_8_gram73_run0_eq : (box22839_8_gram69_right.bind (run row22839Orientation.signs 32 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240a798a198a09873959875a974975465938093a08397534253914360427532954153416490439063403240a79898759754a3548093425391439043435140519541)) = box22839_8_gram73_run0 := by decide +kernel

private def box22839_8_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram73_run0.bind (run row22839Orientation.signs 29 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240))).map Grid.toRows)
private def box22839_8_gram73_run32 : Option (Grid 12) := box22839_8_gram73_run32Rows.map Grid.ofRows
private theorem box22839_8_gram73_run32_eq : (box22839_8_gram73_run0.bind (run row22839Orientation.signs 29 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240)) = box22839_8_gram73_run32 := by decide +kernel

private theorem box22839_8_gram73_run : box22839_8_gram69_right.bind (run row22839Orientation.signs 61 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240a798a198a09873959875a974975465938093a08397534253914360427532954153416490439063403240a79898759754a3548093425391439043435140519541) = box22839_8_gram73_run32 :=
  run_from_eq row22839Orientation.signs 32 29 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240a798a198a09873959875a974975465938093a08397534253914360427532954153416490439063403240a79898759754a3548093425391439043435140519541 box22839_8_gram73_run0_eq (box22839_8_gram73_run32_eq)

def box22839_8_gram73 : Tree 12 := .close 61 0xa5b6a6b565936352a54153414390a64065baa198a098a5b6a6b59875a9749754659397539043635260427532a541954185316490a64063403240a798a198a09873959875a974975465938093a08397534253914360427532954153416490439063403240a79898759754a3548093425391439043435140519541
private theorem box22839_8_gram73_checked : box22839_8_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram73_run (by decide +kernel)

def box22839_8_gram69 : Tree 12 := .split 3 0x914343515310 4 5 (150688254206224) box22839_8_gram70 box22839_8_gram73
private theorem box22839_8_gram69_checked : box22839_8_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram69_run box22839_8_gram69_left_eq box22839_8_gram69_right_eq box22839_8_gram70_checked box22839_8_gram73_checked

def box22839_8_gram63 : Tree 12 := .split 2 0x43754051 0 5 (185772444242345) box22839_8_gram64 box22839_8_gram69
private theorem box22839_8_gram63_checked : box22839_8_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram63_run box22839_8_gram63_left_eq box22839_8_gram63_right_eq box22839_8_gram64_checked box22839_8_gram69_checked

def box22839_8_gram39 : Tree 12 := .split 0 0x0 4 5 (139403343787288) box22839_8_gram40 box22839_8_gram63
private theorem box22839_8_gram39_checked : box22839_8_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram39_run box22839_8_gram39_left_eq box22839_8_gram39_right_eq box22839_8_gram40_checked box22839_8_gram63_checked

def box22839_8_gram37 : Tree 12 := .split 0 0x0 0 5 (164432082183782) box22839_8_gram38 box22839_8_gram39
theorem box22839_8_gram37_checked : box22839_8_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram37_run box22839_8_gram37_left_eq box22839_8_gram37_right_eq box22839_8_gram38_checked box22839_8_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
