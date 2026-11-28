module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.Bounds

/-! # Gram checks for row 11156 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram0_right.bind (run row11156Orientation.signs 4 0x4365849684638631))).map Grid.toRows)
private def box11156_8_gram44_run0 : Option (Grid 12) := box11156_8_gram44_run0Rows.map Grid.ofRows
private theorem box11156_8_gram44_run0_eq : (box11156_8_gram0_right.bind (run row11156Orientation.signs 4 0x4365849684638631)) = box11156_8_gram44_run0 := by decide +kernel

private theorem box11156_8_gram44_run : box11156_8_gram0_right.bind (run row11156Orientation.signs 4 0x4365849684638631) = box11156_8_gram44_run0 :=
  box11156_8_gram44_run0_eq

private def box11156_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram44_run0 0 0 3 4 (62810066169764) false).map Grid.toRows)
private def box11156_8_gram44_left : Option (Grid 12) := box11156_8_gram44_leftRows.map Grid.ofRows
private theorem box11156_8_gram44_left_eq : splitChild? row11156Orientation.signs box11156_8_gram44_run0 0 0 3 4 (62810066169764) false = box11156_8_gram44_left := by decide +kernel

private def box11156_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram44_run0 0 0 3 4 (62810066169764) true).map Grid.toRows)
private def box11156_8_gram44_right : Option (Grid 12) := box11156_8_gram44_rightRows.map Grid.ofRows
private theorem box11156_8_gram44_right_eq : splitChild? row11156Orientation.signs box11156_8_gram44_run0 0 0 3 4 (62810066169764) true = box11156_8_gram44_right := by decide +kernel

private def box11156_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram44_left.bind (run row11156Orientation.signs 10 0x3210213032102130321021303210213063943264))).map Grid.toRows)
private def box11156_8_gram45_run0 : Option (Grid 12) := box11156_8_gram45_run0Rows.map Grid.ofRows
private theorem box11156_8_gram45_run0_eq : (box11156_8_gram44_left.bind (run row11156Orientation.signs 10 0x3210213032102130321021303210213063943264)) = box11156_8_gram45_run0 := by decide +kernel

private theorem box11156_8_gram45_run : box11156_8_gram44_left.bind (run row11156Orientation.signs 10 0x3210213032102130321021303210213063943264) = box11156_8_gram45_run0 :=
  box11156_8_gram45_run0_eq

private def box11156_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram45_run0 0 0 3 6 (140686022407438) false).map Grid.toRows)
private def box11156_8_gram45_left : Option (Grid 12) := box11156_8_gram45_leftRows.map Grid.ofRows
private theorem box11156_8_gram45_left_eq : splitChild? row11156Orientation.signs box11156_8_gram45_run0 0 0 3 6 (140686022407438) false = box11156_8_gram45_left := by decide +kernel

private def box11156_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram45_run0 0 0 3 6 (140686022407438) true).map Grid.toRows)
private def box11156_8_gram45_right : Option (Grid 12) := box11156_8_gram45_rightRows.map Grid.ofRows
private theorem box11156_8_gram45_right_eq : splitChild? row11156Orientation.signs box11156_8_gram45_run0 0 0 3 6 (140686022407438) true = box11156_8_gram45_right := by decide +kernel

private theorem box11156_8_gram46_run : box11156_8_gram45_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram45_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram45_left

private def box11156_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram45_left 0 0 3 4 (42520550283928) false).map Grid.toRows)
private def box11156_8_gram46_left : Option (Grid 12) := box11156_8_gram46_leftRows.map Grid.ofRows
private theorem box11156_8_gram46_left_eq : splitChild? row11156Orientation.signs box11156_8_gram45_left 0 0 3 4 (42520550283928) false = box11156_8_gram46_left := by decide +kernel

private def box11156_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram45_left 0 0 3 4 (42520550283928) true).map Grid.toRows)
private def box11156_8_gram46_right : Option (Grid 12) := box11156_8_gram46_rightRows.map Grid.ofRows
private theorem box11156_8_gram46_right_eq : splitChild? row11156Orientation.signs box11156_8_gram45_left 0 0 3 4 (42520550283928) true = box11156_8_gram46_right := by decide +kernel

private def box11156_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram46_left.bind (run row11156Orientation.signs 2 0x74327263))).map Grid.toRows)
private def box11156_8_gram47_run0 : Option (Grid 12) := box11156_8_gram47_run0Rows.map Grid.ofRows
private theorem box11156_8_gram47_run0_eq : (box11156_8_gram46_left.bind (run row11156Orientation.signs 2 0x74327263)) = box11156_8_gram47_run0 := by decide +kernel

private theorem box11156_8_gram47_run : box11156_8_gram46_left.bind (run row11156Orientation.signs 2 0x74327263) = box11156_8_gram47_run0 :=
  box11156_8_gram47_run0_eq

private def box11156_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram47_run0 0 0 3 6 (127260574330114) false).map Grid.toRows)
private def box11156_8_gram47_left : Option (Grid 12) := box11156_8_gram47_leftRows.map Grid.ofRows
private theorem box11156_8_gram47_left_eq : splitChild? row11156Orientation.signs box11156_8_gram47_run0 0 0 3 6 (127260574330114) false = box11156_8_gram47_left := by decide +kernel

private def box11156_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram47_run0 0 0 3 6 (127260574330114) true).map Grid.toRows)
private def box11156_8_gram47_right : Option (Grid 12) := box11156_8_gram47_rightRows.map Grid.ofRows
private theorem box11156_8_gram47_right_eq : splitChild? row11156Orientation.signs box11156_8_gram47_run0 0 0 3 6 (127260574330114) true = box11156_8_gram47_right := by decide +kernel

private theorem box11156_8_gram48_run : box11156_8_gram47_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram47_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram47_left

private def box11156_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram47_left 0 0 3 4 (32375792341010) false).map Grid.toRows)
private def box11156_8_gram48_left : Option (Grid 12) := box11156_8_gram48_leftRows.map Grid.ofRows
private theorem box11156_8_gram48_left_eq : splitChild? row11156Orientation.signs box11156_8_gram47_left 0 0 3 4 (32375792341010) false = box11156_8_gram48_left := by decide +kernel

private def box11156_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram47_left 0 0 3 4 (32375792341010) true).map Grid.toRows)
private def box11156_8_gram48_right : Option (Grid 12) := box11156_8_gram48_rightRows.map Grid.ofRows
private theorem box11156_8_gram48_right_eq : splitChild? row11156Orientation.signs box11156_8_gram47_left 0 0 3 4 (32375792341010) true = box11156_8_gram48_right := by decide +kernel

private def box11156_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram48_left.bind (run row11156Orientation.signs 8 0x84939243324093643264654380434031))).map Grid.toRows)
private def box11156_8_gram49_run0 : Option (Grid 12) := box11156_8_gram49_run0Rows.map Grid.ofRows
private theorem box11156_8_gram49_run0_eq : (box11156_8_gram48_left.bind (run row11156Orientation.signs 8 0x84939243324093643264654380434031)) = box11156_8_gram49_run0 := by decide +kernel

private theorem box11156_8_gram49_run : box11156_8_gram48_left.bind (run row11156Orientation.signs 8 0x84939243324093643264654380434031) = box11156_8_gram49_run0 :=
  box11156_8_gram49_run0_eq

private def box11156_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram49_run0 0 0 3 6 (120547850291452) false).map Grid.toRows)
private def box11156_8_gram49_left : Option (Grid 12) := box11156_8_gram49_leftRows.map Grid.ofRows
private theorem box11156_8_gram49_left_eq : splitChild? row11156Orientation.signs box11156_8_gram49_run0 0 0 3 6 (120547850291452) false = box11156_8_gram49_left := by decide +kernel

private def box11156_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram49_run0 0 0 3 6 (120547850291452) true).map Grid.toRows)
private def box11156_8_gram49_right : Option (Grid 12) := box11156_8_gram49_rightRows.map Grid.ofRows
private theorem box11156_8_gram49_right_eq : splitChild? row11156Orientation.signs box11156_8_gram49_run0 0 0 3 6 (120547850291452) true = box11156_8_gram49_right := by decide +kernel

private def box11156_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram49_left.bind (run row11156Orientation.signs 23 0x74b2b47242b7b476b685b8738763864372618790849390439062b342b4a597649364746354637263706361436043))).map Grid.toRows)
private def box11156_8_gram50_run0 : Option (Grid 12) := box11156_8_gram50_run0Rows.map Grid.ofRows
private theorem box11156_8_gram50_run0_eq : (box11156_8_gram49_left.bind (run row11156Orientation.signs 23 0x74b2b47242b7b476b685b8738763864372618790849390439062b342b4a597649364746354637263706361436043)) = box11156_8_gram50_run0 := by decide +kernel

private theorem box11156_8_gram50_run : box11156_8_gram49_left.bind (run row11156Orientation.signs 23 0x74b2b47242b7b476b685b8738763864372618790849390439062b342b4a597649364746354637263706361436043) = box11156_8_gram50_run0 :=
  box11156_8_gram50_run0_eq

def box11156_8_gram50 : Tree 12 := .close 23 0x74b2b47242b7b476b685b8738763864372618790849390439062b342b4a597649364746354637263706361436043
private theorem box11156_8_gram50_checked : box11156_8_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram50_run (by decide +kernel)

private def box11156_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram49_right.bind (run row11156Orientation.signs 20 0x32b7b376b6853210b8a6a6848493b67372638643b3422130b4a5a674936432648463746354634263))).map Grid.toRows)
private def box11156_8_gram51_run0 : Option (Grid 12) := box11156_8_gram51_run0Rows.map Grid.ofRows
private theorem box11156_8_gram51_run0_eq : (box11156_8_gram49_right.bind (run row11156Orientation.signs 20 0x32b7b376b6853210b8a6a6848493b67372638643b3422130b4a5a674936432648463746354634263)) = box11156_8_gram51_run0 := by decide +kernel

private theorem box11156_8_gram51_run : box11156_8_gram49_right.bind (run row11156Orientation.signs 20 0x32b7b376b6853210b8a6a6848493b67372638643b3422130b4a5a674936432648463746354634263) = box11156_8_gram51_run0 :=
  box11156_8_gram51_run0_eq

def box11156_8_gram51 : Tree 12 := .close 20 0x32b7b376b6853210b8a6a6848493b67372638643b3422130b4a5a674936432648463746354634263
private theorem box11156_8_gram51_checked : box11156_8_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram51_run (by decide +kernel)

def box11156_8_gram49 : Tree 12 := .split 8 0x84939243324093643264654380434031 3 6 (120547850291452) box11156_8_gram50 box11156_8_gram51
private theorem box11156_8_gram49_checked : box11156_8_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram49_run box11156_8_gram49_left_eq box11156_8_gram49_right_eq box11156_8_gram50_checked box11156_8_gram51_checked

private def box11156_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram48_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240423032644031))).map Grid.toRows)
private def box11156_8_gram52_run0 : Option (Grid 12) := box11156_8_gram52_run0Rows.map Grid.ofRows
private theorem box11156_8_gram52_run0_eq : (box11156_8_gram48_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240423032644031)) = box11156_8_gram52_run0 := by decide +kernel

private theorem box11156_8_gram52_run : box11156_8_gram48_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240423032644031) = box11156_8_gram52_run0 :=
  box11156_8_gram52_run0_eq

def box11156_8_gram52 : Tree 12 := .close 7 0xb2737263b3423240423032644031
private theorem box11156_8_gram52_checked : box11156_8_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram52_run (by decide +kernel)

def box11156_8_gram48 : Tree 12 := .split 0 0x0 3 4 (32375792341010) box11156_8_gram49 box11156_8_gram52
private theorem box11156_8_gram48_checked : box11156_8_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram48_run box11156_8_gram48_left_eq box11156_8_gram48_right_eq box11156_8_gram49_checked box11156_8_gram52_checked

private def box11156_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram47_right.bind (run row11156Orientation.signs 20 0x71b2b132b32132107263b172b142b1322130321032b772634263b342213032102130b4a532645463))).map Grid.toRows)
private def box11156_8_gram53_run0 : Option (Grid 12) := box11156_8_gram53_run0Rows.map Grid.ofRows
private theorem box11156_8_gram53_run0_eq : (box11156_8_gram47_right.bind (run row11156Orientation.signs 20 0x71b2b132b32132107263b172b142b1322130321032b772634263b342213032102130b4a532645463)) = box11156_8_gram53_run0 := by decide +kernel

private theorem box11156_8_gram53_run : box11156_8_gram47_right.bind (run row11156Orientation.signs 20 0x71b2b132b32132107263b172b142b1322130321032b772634263b342213032102130b4a532645463) = box11156_8_gram53_run0 :=
  box11156_8_gram53_run0_eq

def box11156_8_gram53 : Tree 12 := .close 20 0x71b2b132b32132107263b172b142b1322130321032b772634263b342213032102130b4a532645463
private theorem box11156_8_gram53_checked : box11156_8_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram53_run (by decide +kernel)

def box11156_8_gram47 : Tree 12 := .split 2 0x74327263 3 6 (127260574330114) box11156_8_gram48 box11156_8_gram53
private theorem box11156_8_gram47_checked : box11156_8_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram47_run box11156_8_gram47_left_eq box11156_8_gram47_right_eq box11156_8_gram48_checked box11156_8_gram53_checked

private def box11156_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram46_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_8_gram54_run0 : Option (Grid 12) := box11156_8_gram54_run0Rows.map Grid.ofRows
private theorem box11156_8_gram54_run0_eq : (box11156_8_gram46_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_8_gram54_run0 := by decide +kernel

private theorem box11156_8_gram54_run : box11156_8_gram46_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_8_gram54_run0 :=
  box11156_8_gram54_run0_eq

def box11156_8_gram54 : Tree 12 := .close 3 0x432032644031
private theorem box11156_8_gram54_checked : box11156_8_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram54_run (by decide +kernel)

def box11156_8_gram46 : Tree 12 := .split 0 0x0 3 4 (42520550283928) box11156_8_gram47 box11156_8_gram54
private theorem box11156_8_gram46_checked : box11156_8_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram46_run box11156_8_gram46_left_eq box11156_8_gram46_right_eq box11156_8_gram47_checked box11156_8_gram54_checked

private def box11156_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram45_right.bind (run row11156Orientation.signs 32 0xb2737263b372b342725143212130321075ba5186a7b58694639461943264a7937263914391629241752121308496a3865186b4a5a38543658694936453643264518384635463726391638163654353423261))).map Grid.toRows)
private def box11156_8_gram55_run0 : Option (Grid 12) := box11156_8_gram55_run0Rows.map Grid.ofRows
private theorem box11156_8_gram55_run0_eq : (box11156_8_gram45_right.bind (run row11156Orientation.signs 32 0xb2737263b372b342725143212130321075ba5186a7b58694639461943264a7937263914391629241752121308496a3865186b4a5a38543658694936453643264518384635463726391638163654353423261)) = box11156_8_gram55_run0 := by decide +kernel

private def box11156_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram55_run0.bind (run row11156Orientation.signs 9 0xb2737263b372b342725143212130321075ba))).map Grid.toRows)
private def box11156_8_gram55_run32 : Option (Grid 12) := box11156_8_gram55_run32Rows.map Grid.ofRows
private theorem box11156_8_gram55_run32_eq : (box11156_8_gram55_run0.bind (run row11156Orientation.signs 9 0xb2737263b372b342725143212130321075ba)) = box11156_8_gram55_run32 := by decide +kernel

private theorem box11156_8_gram55_run : box11156_8_gram45_right.bind (run row11156Orientation.signs 41 0xb2737263b372b342725143212130321075ba5186a7b58694639461943264a7937263914391629241752121308496a3865186b4a5a38543658694936453643264518384635463726391638163654353423261) = box11156_8_gram55_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0xb2737263b372b342725143212130321075ba5186a7b58694639461943264a7937263914391629241752121308496a3865186b4a5a38543658694936453643264518384635463726391638163654353423261 box11156_8_gram55_run0_eq (box11156_8_gram55_run32_eq)

def box11156_8_gram55 : Tree 12 := .close 41 0xb2737263b372b342725143212130321075ba5186a7b58694639461943264a7937263914391629241752121308496a3865186b4a5a38543658694936453643264518384635463726391638163654353423261
private theorem box11156_8_gram55_checked : box11156_8_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram55_run (by decide +kernel)

def box11156_8_gram45 : Tree 12 := .split 10 0x3210213032102130321021303210213063943264 3 6 (140686022407438) box11156_8_gram46 box11156_8_gram55
private theorem box11156_8_gram45_checked : box11156_8_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram45_run box11156_8_gram45_left_eq box11156_8_gram45_right_eq box11156_8_gram46_checked box11156_8_gram55_checked

private def box11156_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram44_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_8_gram56_run0 : Option (Grid 12) := box11156_8_gram56_run0Rows.map Grid.ofRows
private theorem box11156_8_gram56_run0_eq : (box11156_8_gram44_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_8_gram56_run0 := by decide +kernel

private theorem box11156_8_gram56_run : box11156_8_gram44_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_8_gram56_run0 :=
  box11156_8_gram56_run0_eq

def box11156_8_gram56 : Tree 12 := .close 3 0x432032644031
private theorem box11156_8_gram56_checked : box11156_8_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram56_run (by decide +kernel)

def box11156_8_gram44 : Tree 12 := .split 4 0x4365849684638631 3 4 (62810066169764) box11156_8_gram45 box11156_8_gram56
theorem box11156_8_gram44_checked : box11156_8_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram44_run box11156_8_gram44_left_eq box11156_8_gram44_right_eq box11156_8_gram45_checked box11156_8_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
