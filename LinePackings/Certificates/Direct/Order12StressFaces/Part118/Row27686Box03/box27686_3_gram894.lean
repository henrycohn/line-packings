module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram840_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_3_gram894_run0 : Option (Grid 12) := box27686_3_gram894_run0Rows.map Grid.ofRows
private theorem box27686_3_gram894_run0_eq : (box27686_3_gram840_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_3_gram894_run0 := by decide +kernel

private theorem box27686_3_gram894_run : box27686_3_gram840_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_3_gram894_run0 :=
  box27686_3_gram894_run0_eq

private def box27686_3_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram894_run0 0 0 1 7 (-90045034628119) false).map Grid.toRows)
private def box27686_3_gram894_left : Option (Grid 12) := box27686_3_gram894_leftRows.map Grid.ofRows
private theorem box27686_3_gram894_left_eq : splitChild? row27686Orientation.signs box27686_3_gram894_run0 0 0 1 7 (-90045034628119) false = box27686_3_gram894_left := by decide +kernel

private def box27686_3_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram894_run0 0 0 1 7 (-90045034628119) true).map Grid.toRows)
private def box27686_3_gram894_right : Option (Grid 12) := box27686_3_gram894_rightRows.map Grid.ofRows
private theorem box27686_3_gram894_right_eq : splitChild? row27686Orientation.signs box27686_3_gram894_run0 0 0 1 7 (-90045034628119) true = box27686_3_gram894_right := by decide +kernel

private def box27686_3_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram894_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_3_gram895_run0 : Option (Grid 12) := box27686_3_gram895_run0Rows.map Grid.ofRows
private theorem box27686_3_gram895_run0_eq : (box27686_3_gram894_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_3_gram895_run0 := by decide +kernel

private theorem box27686_3_gram895_run : box27686_3_gram894_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_3_gram895_run0 :=
  box27686_3_gram895_run0_eq

def box27686_3_gram895 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_3_gram895_checked : box27686_3_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram895_run (by decide +kernel)

private theorem box27686_3_gram896_run : box27686_3_gram894_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram894_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram894_right

private def box27686_3_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram894_right 0 0 3 7 (156059126821663) false).map Grid.toRows)
private def box27686_3_gram896_left : Option (Grid 12) := box27686_3_gram896_leftRows.map Grid.ofRows
private theorem box27686_3_gram896_left_eq : splitChild? row27686Orientation.signs box27686_3_gram894_right 0 0 3 7 (156059126821663) false = box27686_3_gram896_left := by decide +kernel

private def box27686_3_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram894_right 0 0 3 7 (156059126821663) true).map Grid.toRows)
private def box27686_3_gram896_right : Option (Grid 12) := box27686_3_gram896_rightRows.map Grid.ofRows
private theorem box27686_3_gram896_right_eq : splitChild? row27686Orientation.signs box27686_3_gram894_right 0 0 3 7 (156059126821663) true = box27686_3_gram896_right := by decide +kernel

private theorem box27686_3_gram897_run : box27686_3_gram896_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram896_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram896_left

private def box27686_3_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram896_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
private def box27686_3_gram897_left : Option (Grid 12) := box27686_3_gram897_leftRows.map Grid.ofRows
private theorem box27686_3_gram897_left_eq : splitChild? row27686Orientation.signs box27686_3_gram896_left 0 0 1 10 (157199288622896) false = box27686_3_gram897_left := by decide +kernel

private def box27686_3_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram896_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
private def box27686_3_gram897_right : Option (Grid 12) := box27686_3_gram897_rightRows.map Grid.ofRows
private theorem box27686_3_gram897_right_eq : splitChild? row27686Orientation.signs box27686_3_gram896_left 0 0 1 10 (157199288622896) true = box27686_3_gram897_right := by decide +kernel

private def box27686_3_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram897_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_3_gram898_run0 : Option (Grid 12) := box27686_3_gram898_run0Rows.map Grid.ofRows
private theorem box27686_3_gram898_run0_eq : (box27686_3_gram897_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_3_gram898_run0 := by decide +kernel

private theorem box27686_3_gram898_run : box27686_3_gram897_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_3_gram898_run0 :=
  box27686_3_gram898_run0_eq

private def box27686_3_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram898_run0 0 0 1 7 (-52630962131284) false).map Grid.toRows)
private def box27686_3_gram898_left : Option (Grid 12) := box27686_3_gram898_leftRows.map Grid.ofRows
private theorem box27686_3_gram898_left_eq : splitChild? row27686Orientation.signs box27686_3_gram898_run0 0 0 1 7 (-52630962131284) false = box27686_3_gram898_left := by decide +kernel

private def box27686_3_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram898_run0 0 0 1 7 (-52630962131284) true).map Grid.toRows)
private def box27686_3_gram898_right : Option (Grid 12) := box27686_3_gram898_rightRows.map Grid.ofRows
private theorem box27686_3_gram898_right_eq : splitChild? row27686Orientation.signs box27686_3_gram898_run0 0 0 1 7 (-52630962131284) true = box27686_3_gram898_right := by decide +kernel

private def box27686_3_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram898_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531))).map Grid.toRows)
private def box27686_3_gram899_run0 : Option (Grid 12) := box27686_3_gram899_run0Rows.map Grid.ofRows
private theorem box27686_3_gram899_run0_eq : (box27686_3_gram898_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531)) = box27686_3_gram899_run0 := by decide +kernel

private theorem box27686_3_gram899_run : box27686_3_gram898_left.bind (run row27686Orientation.signs 5 0x3210213075a132717531) = box27686_3_gram899_run0 :=
  box27686_3_gram899_run0_eq

private def box27686_3_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram899_run0 0 0 3 7 (131825312756305) false).map Grid.toRows)
private def box27686_3_gram899_left : Option (Grid 12) := box27686_3_gram899_leftRows.map Grid.ofRows
private theorem box27686_3_gram899_left_eq : splitChild? row27686Orientation.signs box27686_3_gram899_run0 0 0 3 7 (131825312756305) false = box27686_3_gram899_left := by decide +kernel

private def box27686_3_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram899_run0 0 0 3 7 (131825312756305) true).map Grid.toRows)
private def box27686_3_gram899_right : Option (Grid 12) := box27686_3_gram899_rightRows.map Grid.ofRows
private theorem box27686_3_gram899_right_eq : splitChild? row27686Orientation.signs box27686_3_gram899_run0 0 0 3 7 (131825312756305) true = box27686_3_gram899_right := by decide +kernel

private def box27686_3_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram899_left.bind (run row27686Orientation.signs 5 0x9830a273807350737031))).map Grid.toRows)
private def box27686_3_gram900_run0 : Option (Grid 12) := box27686_3_gram900_run0Rows.map Grid.ofRows
private theorem box27686_3_gram900_run0_eq : (box27686_3_gram899_left.bind (run row27686Orientation.signs 5 0x9830a273807350737031)) = box27686_3_gram900_run0 := by decide +kernel

private theorem box27686_3_gram900_run : box27686_3_gram899_left.bind (run row27686Orientation.signs 5 0x9830a273807350737031) = box27686_3_gram900_run0 :=
  box27686_3_gram900_run0_eq

private def box27686_3_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram900_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram900_left : Option (Grid 12) := box27686_3_gram900_leftRows.map Grid.ofRows
private theorem box27686_3_gram900_left_eq : splitChild? row27686Orientation.signs box27686_3_gram900_run0 0 0 1 10 (133535555458154) false = box27686_3_gram900_left := by decide +kernel

private def box27686_3_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram900_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram900_right : Option (Grid 12) := box27686_3_gram900_rightRows.map Grid.ofRows
private theorem box27686_3_gram900_right_eq : splitChild? row27686Orientation.signs box27686_3_gram900_run0 0 0 1 10 (133535555458154) true = box27686_3_gram900_right := by decide +kernel

private def box27686_3_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram900_left.bind (run row27686Orientation.signs 18 0x43a7a451543143a7a451543143a7a451543143a7a35143515471537175a1a471a051a941))).map Grid.toRows)
private def box27686_3_gram901_run0 : Option (Grid 12) := box27686_3_gram901_run0Rows.map Grid.ofRows
private theorem box27686_3_gram901_run0_eq : (box27686_3_gram900_left.bind (run row27686Orientation.signs 18 0x43a7a451543143a7a451543143a7a451543143a7a35143515471537175a1a471a051a941)) = box27686_3_gram901_run0 := by decide +kernel

private theorem box27686_3_gram901_run : box27686_3_gram900_left.bind (run row27686Orientation.signs 18 0x43a7a451543143a7a451543143a7a451543143a7a35143515471537175a1a471a051a941) = box27686_3_gram901_run0 :=
  box27686_3_gram901_run0_eq

private def box27686_3_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram901_run0 0 0 1 7 (-71337998379702) false).map Grid.toRows)
private def box27686_3_gram901_left : Option (Grid 12) := box27686_3_gram901_leftRows.map Grid.ofRows
private theorem box27686_3_gram901_left_eq : splitChild? row27686Orientation.signs box27686_3_gram901_run0 0 0 1 7 (-71337998379702) false = box27686_3_gram901_left := by decide +kernel

private def box27686_3_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram901_run0 0 0 1 7 (-71337998379702) true).map Grid.toRows)
private def box27686_3_gram901_right : Option (Grid 12) := box27686_3_gram901_rightRows.map Grid.ofRows
private theorem box27686_3_gram901_right_eq : splitChild? row27686Orientation.signs box27686_3_gram901_run0 0 0 1 7 (-71337998379702) true = box27686_3_gram901_right := by decide +kernel

private def box27686_3_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram901_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_3_gram902_run0 : Option (Grid 12) := box27686_3_gram902_run0Rows.map Grid.ofRows
private theorem box27686_3_gram902_run0_eq : (box27686_3_gram901_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_3_gram902_run0 := by decide +kernel

private theorem box27686_3_gram902_run : box27686_3_gram901_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_3_gram902_run0 :=
  box27686_3_gram902_run0_eq

def box27686_3_gram902 : Tree 12 := .close 2 0xa7517531
private theorem box27686_3_gram902_checked : box27686_3_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram901_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram902_run (by decide +kernel)

private def box27686_3_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram901_right.bind (run row27686Orientation.signs 32 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a490a37587a3a983a073547153714351403198a0a940a375a073a37275a154a1a471a37153714371a27170314031))).map Grid.toRows)
private def box27686_3_gram903_run0 : Option (Grid 12) := box27686_3_gram903_run0Rows.map Grid.ofRows
private theorem box27686_3_gram903_run0_eq : (box27686_3_gram901_right.bind (run row27686Orientation.signs 32 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a490a37587a3a983a073547153714351403198a0a940a375a073a37275a154a1a471a37153714371a27170314031)) = box27686_3_gram903_run0 := by decide +kernel

private def box27686_3_gram903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram903_run0.bind (run row27686Orientation.signs 32 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a7))).map Grid.toRows)
private def box27686_3_gram903_run32 : Option (Grid 12) := box27686_3_gram903_run32Rows.map Grid.ofRows
private theorem box27686_3_gram903_run32_eq : (box27686_3_gram903_run0.bind (run row27686Orientation.signs 32 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a7)) = box27686_3_gram903_run32 := by decide +kernel

private def box27686_3_gram903_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram903_run32.bind (run row27686Orientation.signs 19 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a0))).map Grid.toRows)
private def box27686_3_gram903_run64 : Option (Grid 12) := box27686_3_gram903_run64Rows.map Grid.ofRows
private theorem box27686_3_gram903_run64_eq : (box27686_3_gram903_run32.bind (run row27686Orientation.signs 19 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a0)) = box27686_3_gram903_run64 := by decide +kernel

private theorem box27686_3_gram903_run : box27686_3_gram901_right.bind (run row27686Orientation.signs 83 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a490a37587a3a983a073547153714351403198a0a940a375a073a37275a154a1a471a37153714371a27170314031) = box27686_3_gram903_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a490a37587a3a983a073547153714351403198a0a940a375a073a37275a154a1a471a37153714371a27170314031 box27686_3_gram903_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a7 box27686_3_gram903_run32_eq (box27686_3_gram903_run64_eq))

def box27686_3_gram903 : Tree 12 := .close 83 0x438585a48543a471534184a08490a480984085a754a743a771a580a4a084a1748043403184a08490a48043a78043403184a08490a480984043a780438741403184a08490a480984043a78043403184a0a4908490a980984043a7807387a1403184a0a49043a787a38493a9838073a3514351a05150314031a490a37587a3a983a073547153714351403198a0a940a375a073a37275a154a1a471a37153714371a27170314031
private theorem box27686_3_gram903_checked : box27686_3_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram901_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram903_run (by decide +kernel)

def box27686_3_gram901 : Tree 12 := .split 18 0x43a7a451543143a7a451543143a7a451543143a7a35143515471537175a1a471a051a941 1 7 (-71337998379702) box27686_3_gram902 box27686_3_gram903
private theorem box27686_3_gram901_checked : box27686_3_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram900_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram901_run box27686_3_gram901_left_eq box27686_3_gram901_right_eq box27686_3_gram902_checked box27686_3_gram903_checked

private def box27686_3_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram900_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_3_gram904_run0 : Option (Grid 12) := box27686_3_gram904_run0Rows.map Grid.ofRows
private theorem box27686_3_gram904_run0_eq : (box27686_3_gram900_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_3_gram904_run0 := by decide +kernel

private theorem box27686_3_gram904_run : box27686_3_gram900_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_3_gram904_run0 :=
  box27686_3_gram904_run0_eq

def box27686_3_gram904 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_3_gram904_checked : box27686_3_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram904_run (by decide +kernel)

def box27686_3_gram900 : Tree 12 := .split 5 0x9830a273807350737031 1 10 (133535555458154) box27686_3_gram901 box27686_3_gram904
private theorem box27686_3_gram900_checked : box27686_3_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram899_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram900_run box27686_3_gram900_left_eq box27686_3_gram900_right_eq box27686_3_gram901_checked box27686_3_gram904_checked

private def box27686_3_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram899_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_3_gram905_run0 : Option (Grid 12) := box27686_3_gram905_run0Rows.map Grid.ofRows
private theorem box27686_3_gram905_run0_eq : (box27686_3_gram899_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_3_gram905_run0 := by decide +kernel

private theorem box27686_3_gram905_run : box27686_3_gram899_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_3_gram905_run0 :=
  box27686_3_gram905_run0_eq

def box27686_3_gram905 : Tree 12 := .close 2 0xa1757531
private theorem box27686_3_gram905_checked : box27686_3_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram905_run (by decide +kernel)

def box27686_3_gram899 : Tree 12 := .split 5 0x3210213075a132717531 3 7 (131825312756305) box27686_3_gram900 box27686_3_gram905
private theorem box27686_3_gram899_checked : box27686_3_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram898_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram899_run box27686_3_gram899_left_eq box27686_3_gram899_right_eq box27686_3_gram900_checked box27686_3_gram905_checked

private theorem box27686_3_gram906_run : box27686_3_gram898_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram898_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram898_right

private def box27686_3_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram898_right 0 0 3 7 (131825312756305) false).map Grid.toRows)
private def box27686_3_gram906_left : Option (Grid 12) := box27686_3_gram906_leftRows.map Grid.ofRows
private theorem box27686_3_gram906_left_eq : splitChild? row27686Orientation.signs box27686_3_gram898_right 0 0 3 7 (131825312756305) false = box27686_3_gram906_left := by decide +kernel

private def box27686_3_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram898_right 0 0 3 7 (131825312756305) true).map Grid.toRows)
private def box27686_3_gram906_right : Option (Grid 12) := box27686_3_gram906_rightRows.map Grid.ofRows
private theorem box27686_3_gram906_right_eq : splitChild? row27686Orientation.signs box27686_3_gram898_right 0 0 3 7 (131825312756305) true = box27686_3_gram906_right := by decide +kernel

private theorem box27686_3_gram907_run : box27686_3_gram906_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram906_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram906_left

private def box27686_3_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram906_left 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram907_left : Option (Grid 12) := box27686_3_gram907_leftRows.map Grid.ofRows
private theorem box27686_3_gram907_left_eq : splitChild? row27686Orientation.signs box27686_3_gram906_left 0 0 1 10 (133535555458154) false = box27686_3_gram907_left := by decide +kernel

private def box27686_3_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram906_left 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram907_right : Option (Grid 12) := box27686_3_gram907_rightRows.map Grid.ofRows
private theorem box27686_3_gram907_right_eq : splitChild? row27686Orientation.signs box27686_3_gram906_left 0 0 1 10 (133535555458154) true = box27686_3_gram907_right := by decide +kernel

private theorem box27686_3_gram908_run : box27686_3_gram907_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram907_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram907_left

private def box27686_3_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram907_left 0 0 1 7 (-33923925882866) false).map Grid.toRows)
private def box27686_3_gram908_left : Option (Grid 12) := box27686_3_gram908_leftRows.map Grid.ofRows
private theorem box27686_3_gram908_left_eq : splitChild? row27686Orientation.signs box27686_3_gram907_left 0 0 1 7 (-33923925882866) false = box27686_3_gram908_left := by decide +kernel

private def box27686_3_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram907_left 0 0 1 7 (-33923925882866) true).map Grid.toRows)
private def box27686_3_gram908_right : Option (Grid 12) := box27686_3_gram908_rightRows.map Grid.ofRows
private theorem box27686_3_gram908_right_eq : splitChild? row27686Orientation.signs box27686_3_gram907_left 0 0 1 7 (-33923925882866) true = box27686_3_gram908_right := by decide +kernel

private def box27686_3_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram908_left.bind (run row27686Orientation.signs 18 0xa2714351a051327092302130321054717051213032a7a273507375a1a471a37187317031))).map Grid.toRows)
private def box27686_3_gram909_run0 : Option (Grid 12) := box27686_3_gram909_run0Rows.map Grid.ofRows
private theorem box27686_3_gram909_run0_eq : (box27686_3_gram908_left.bind (run row27686Orientation.signs 18 0xa2714351a051327092302130321054717051213032a7a273507375a1a471a37187317031)) = box27686_3_gram909_run0 := by decide +kernel

private theorem box27686_3_gram909_run : box27686_3_gram908_left.bind (run row27686Orientation.signs 18 0xa2714351a051327092302130321054717051213032a7a273507375a1a471a37187317031) = box27686_3_gram909_run0 :=
  box27686_3_gram909_run0_eq

private def box27686_3_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram909_run0 0 0 3 7 (119708405723626) false).map Grid.toRows)
private def box27686_3_gram909_left : Option (Grid 12) := box27686_3_gram909_leftRows.map Grid.ofRows
private theorem box27686_3_gram909_left_eq : splitChild? row27686Orientation.signs box27686_3_gram909_run0 0 0 3 7 (119708405723626) false = box27686_3_gram909_left := by decide +kernel

private def box27686_3_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram909_run0 0 0 3 7 (119708405723626) true).map Grid.toRows)
private def box27686_3_gram909_right : Option (Grid 12) := box27686_3_gram909_rightRows.map Grid.ofRows
private theorem box27686_3_gram909_right_eq : splitChild? row27686Orientation.signs box27686_3_gram909_run0 0 0 3 7 (119708405723626) true = box27686_3_gram909_right := by decide +kernel

private def box27686_3_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram909_left.bind (run row27686Orientation.signs 16 0x9840849384a0984021308073403184a743a732a787a3a073a371437170313270))).map Grid.toRows)
private def box27686_3_gram910_run0 : Option (Grid 12) := box27686_3_gram910_run0Rows.map Grid.ofRows
private theorem box27686_3_gram910_run0_eq : (box27686_3_gram909_left.bind (run row27686Orientation.signs 16 0x9840849384a0984021308073403184a743a732a787a3a073a371437170313270)) = box27686_3_gram910_run0 := by decide +kernel

private theorem box27686_3_gram910_run : box27686_3_gram909_left.bind (run row27686Orientation.signs 16 0x9840849384a0984021308073403184a743a732a787a3a073a371437170313270) = box27686_3_gram910_run0 :=
  box27686_3_gram910_run0_eq

private def box27686_3_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram910_run0 0 0 1 10 (121703688875783) false).map Grid.toRows)
private def box27686_3_gram910_left : Option (Grid 12) := box27686_3_gram910_leftRows.map Grid.ofRows
private theorem box27686_3_gram910_left_eq : splitChild? row27686Orientation.signs box27686_3_gram910_run0 0 0 1 10 (121703688875783) false = box27686_3_gram910_left := by decide +kernel

private def box27686_3_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram910_run0 0 0 1 10 (121703688875783) true).map Grid.toRows)
private def box27686_3_gram910_right : Option (Grid 12) := box27686_3_gram910_rightRows.map Grid.ofRows
private theorem box27686_3_gram910_right_eq : splitChild? row27686Orientation.signs box27686_3_gram910_run0 0 0 1 10 (121703688875783) true = box27686_3_gram910_right := by decide +kernel

private def box27686_3_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram910_left.bind (run row27686Orientation.signs 32 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a2719840213091749783807387a1a0518731503184a08490327098408193527391435471537170515431403184a043a791749783a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_3_gram911_run0 : Option (Grid 12) := box27686_3_gram911_run0Rows.map Grid.ofRows
private theorem box27686_3_gram911_run0_eq : (box27686_3_gram910_left.bind (run row27686Orientation.signs 32 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a2719840213091749783807387a1a0518731503184a08490327098408193527391435471537170515431403184a043a791749783a073807387a175a1a471a371a051)) = box27686_3_gram911_run0 := by decide +kernel

private def box27686_3_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram911_run0.bind (run row27686Orientation.signs 32 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a271))).map Grid.toRows)
private def box27686_3_gram911_run32 : Option (Grid 12) := box27686_3_gram911_run32Rows.map Grid.ofRows
private theorem box27686_3_gram911_run32_eq : (box27686_3_gram911_run0.bind (run row27686Orientation.signs 32 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a271)) = box27686_3_gram911_run32 := by decide +kernel

private def box27686_3_gram911_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram911_run32.bind (run row27686Orientation.signs 1 0x2165))).map Grid.toRows)
private def box27686_3_gram911_run64 : Option (Grid 12) := box27686_3_gram911_run64Rows.map Grid.ofRows
private theorem box27686_3_gram911_run64_eq : (box27686_3_gram911_run32.bind (run row27686Orientation.signs 1 0x2165)) = box27686_3_gram911_run64 := by decide +kernel

private theorem box27686_3_gram911_run : box27686_3_gram910_left.bind (run row27686Orientation.signs 65 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a2719840213091749783807387a1a0518731503184a08490327098408193527391435471537170515431403184a043a791749783a073807387a175a1a471a371a051) = box27686_3_gram911_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a2719840213091749783807387a1a0518731503184a08490327098408193527391435471537170515431403184a043a791749783a073807387a175a1a471a371a051 box27686_3_gram911_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a271 box27686_3_gram911_run32_eq (box27686_3_gram911_run64_eq))

def box27686_3_gram911 : Tree 12 := .close 65 0x216561828271213086b982a7967287a152a187319840324042a78193975376924081954184a092a042a08490a980a480a940917497838173807387a140818193a2719840213091749783807387a1a0518731503184a08490327098408193527391435471537170515431403184a043a791749783a073807387a175a1a471a371a051
private theorem box27686_3_gram911_checked : box27686_3_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram911_run (by decide +kernel)

private def box27686_3_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram910_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_3_gram912_run0 : Option (Grid 12) := box27686_3_gram912_run0Rows.map Grid.ofRows
private theorem box27686_3_gram912_run0_eq : (box27686_3_gram910_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271)) = box27686_3_gram912_run0 := by decide +kernel

private theorem box27686_3_gram912_run : box27686_3_gram910_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271) = box27686_3_gram912_run0 :=
  box27686_3_gram912_run0_eq

def box27686_3_gram912 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_3_gram912_checked : box27686_3_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram912_run (by decide +kernel)

def box27686_3_gram910 : Tree 12 := .split 16 0x9840849384a0984021308073403184a743a732a787a3a073a371437170313270 1 10 (121703688875783) box27686_3_gram911 box27686_3_gram912
private theorem box27686_3_gram910_checked : box27686_3_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram910_run box27686_3_gram910_left_eq box27686_3_gram910_right_eq box27686_3_gram911_checked box27686_3_gram912_checked

private def box27686_3_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram909_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a021306320914387a2615282a1a27152719541543152314031602182a08490327098408230213084a743a732a7a07380739143a371537143719731873175317031))).map Grid.toRows)
private def box27686_3_gram913_run0 : Option (Grid 12) := box27686_3_gram913_run0Rows.map Grid.ofRows
private theorem box27686_3_gram913_run0_eq : (box27686_3_gram909_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a021306320914387a2615282a1a27152719541543152314031602182a08490327098408230213084a743a732a7a07380739143a371537143719731873175317031)) = box27686_3_gram913_run0 := by decide +kernel

private def box27686_3_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram913_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a0))).map Grid.toRows)
private def box27686_3_gram913_run32 : Option (Grid 12) := box27686_3_gram913_run32Rows.map Grid.ofRows
private theorem box27686_3_gram913_run32_eq : (box27686_3_gram913_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a0)) = box27686_3_gram913_run32 := by decide +kernel

private theorem box27686_3_gram913_run : box27686_3_gram909_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a021306320914387a2615282a1a27152719541543152314031602182a08490327098408230213084a743a732a7a07380739143a371537143719731873175317031) = box27686_3_gram913_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a021306320914387a2615282a1a27152719541543152314031602182a08490327098408230213084a743a732a7a07380739143a371537143719731873175317031 box27686_3_gram913_run0_eq (box27686_3_gram913_run32_eq)

def box27686_3_gram913 : Tree 12 := .close 53 0x63b996b8b39898b69675637597538621762182a098402130321061a58073765387a19571a271a62184a021306320914387a2615282a1a27152719541543152314031602182a08490327098408230213084a743a732a7a07380739143a371537143719731873175317031
private theorem box27686_3_gram913_checked : box27686_3_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram909_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram913_run (by decide +kernel)

def box27686_3_gram909 : Tree 12 := .split 18 0xa2714351a051327092302130321054717051213032a7a273507375a1a471a37187317031 3 7 (119708405723626) box27686_3_gram910 box27686_3_gram913
private theorem box27686_3_gram909_checked : box27686_3_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram908_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram909_run box27686_3_gram909_left_eq box27686_3_gram909_right_eq box27686_3_gram910_checked box27686_3_gram913_checked

private def box27686_3_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram908_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_3_gram914_run0 : Option (Grid 12) := box27686_3_gram914_run0Rows.map Grid.ofRows
private theorem box27686_3_gram914_run0_eq : (box27686_3_gram908_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_3_gram914_run0 := by decide +kernel

private theorem box27686_3_gram914_run : box27686_3_gram908_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_3_gram914_run0 :=
  box27686_3_gram914_run0_eq

def box27686_3_gram914 : Tree 12 := .close 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_3_gram914_checked : box27686_3_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram908_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram914_run (by decide +kernel)

def box27686_3_gram908 : Tree 12 := .split 0 0x0 1 7 (-33923925882866) box27686_3_gram909 box27686_3_gram914
private theorem box27686_3_gram908_checked : box27686_3_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram907_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram908_run box27686_3_gram908_left_eq box27686_3_gram908_right_eq box27686_3_gram909_checked box27686_3_gram914_checked

private def box27686_3_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram907_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351))).map Grid.toRows)
private def box27686_3_gram915_run0 : Option (Grid 12) := box27686_3_gram915_run0Rows.map Grid.ofRows
private theorem box27686_3_gram915_run0_eq : (box27686_3_gram907_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351)) = box27686_3_gram915_run0 := by decide +kernel

private theorem box27686_3_gram915_run : box27686_3_gram907_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351) = box27686_3_gram915_run0 :=
  box27686_3_gram915_run0_eq

private def box27686_3_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram915_run0 0 0 1 7 (-33923925882866) false).map Grid.toRows)
private def box27686_3_gram915_left : Option (Grid 12) := box27686_3_gram915_leftRows.map Grid.ofRows
private theorem box27686_3_gram915_left_eq : splitChild? row27686Orientation.signs box27686_3_gram915_run0 0 0 1 7 (-33923925882866) false = box27686_3_gram915_left := by decide +kernel

private def box27686_3_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram915_run0 0 0 1 7 (-33923925882866) true).map Grid.toRows)
private def box27686_3_gram915_right : Option (Grid 12) := box27686_3_gram915_rightRows.map Grid.ofRows
private theorem box27686_3_gram915_right_eq : splitChild? row27686Orientation.signs box27686_3_gram915_run0 0 0 1 7 (-33923925882866) true = box27686_3_gram915_right := by decide +kernel

private def box27686_3_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram915_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_3_gram916_run0 : Option (Grid 12) := box27686_3_gram916_run0Rows.map Grid.ofRows
private theorem box27686_3_gram916_run0_eq : (box27686_3_gram915_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210)) = box27686_3_gram916_run0 := by decide +kernel

private theorem box27686_3_gram916_run : box27686_3_gram915_left.bind (run row27686Orientation.signs 11 0x10a3a372a2712130321032a721a7a371a27121303210) = box27686_3_gram916_run0 :=
  box27686_3_gram916_run0_eq

def box27686_3_gram916 : Tree 12 := .close 11 0x10a3a372a2712130321032a721a7a371a27121303210
private theorem box27686_3_gram916_checked : box27686_3_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram916_run (by decide +kernel)

private def box27686_3_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram915_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_3_gram917_run0 : Option (Grid 12) := box27686_3_gram917_run0Rows.map Grid.ofRows
private theorem box27686_3_gram917_run0_eq : (box27686_3_gram915_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_3_gram917_run0 := by decide +kernel

private theorem box27686_3_gram917_run : box27686_3_gram915_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_3_gram917_run0 :=
  box27686_3_gram917_run0_eq

def box27686_3_gram917 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_3_gram917_checked : box27686_3_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram917_run (by decide +kernel)

def box27686_3_gram915 : Tree 12 := .split 6 0x21303210213032a7a273a351 1 7 (-33923925882866) box27686_3_gram916 box27686_3_gram917
private theorem box27686_3_gram915_checked : box27686_3_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram907_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram915_run box27686_3_gram915_left_eq box27686_3_gram915_right_eq box27686_3_gram916_checked box27686_3_gram917_checked

def box27686_3_gram907 : Tree 12 := .split 0 0x0 1 10 (133535555458154) box27686_3_gram908 box27686_3_gram915
private theorem box27686_3_gram907_checked : box27686_3_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram906_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram907_run box27686_3_gram907_left_eq box27686_3_gram907_right_eq box27686_3_gram908_checked box27686_3_gram915_checked

private def box27686_3_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram906_right.bind (run row27686Orientation.signs 18 0x213032105043a271213043a7a372a271a45154313210a273213032108273213032a74371))).map Grid.toRows)
private def box27686_3_gram918_run0 : Option (Grid 12) := box27686_3_gram918_run0Rows.map Grid.ofRows
private theorem box27686_3_gram918_run0_eq : (box27686_3_gram906_right.bind (run row27686Orientation.signs 18 0x213032105043a271213043a7a372a271a45154313210a273213032108273213032a74371)) = box27686_3_gram918_run0 := by decide +kernel

private theorem box27686_3_gram918_run : box27686_3_gram906_right.bind (run row27686Orientation.signs 18 0x213032105043a271213043a7a372a271a45154313210a273213032108273213032a74371) = box27686_3_gram918_run0 :=
  box27686_3_gram918_run0_eq

private def box27686_3_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram918_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram918_left : Option (Grid 12) := box27686_3_gram918_leftRows.map Grid.ofRows
private theorem box27686_3_gram918_left_eq : splitChild? row27686Orientation.signs box27686_3_gram918_run0 0 0 1 10 (133535555458154) false = box27686_3_gram918_left := by decide +kernel

private def box27686_3_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram918_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram918_right : Option (Grid 12) := box27686_3_gram918_rightRows.map Grid.ofRows
private theorem box27686_3_gram918_right_eq : splitChild? row27686Orientation.signs box27686_3_gram918_run0 0 0 1 10 (133535555458154) true = box27686_3_gram918_right := by decide +kernel

private def box27686_3_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram918_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a2718271523140318721a321439082302130321043a732a787a3a372a271a9414031a3212130321032a7a271a321a0212130321032a7914375a154a1a271a051a32121303210))).map Grid.toRows)
private def box27686_3_gram919_run0 : Option (Grid 12) := box27686_3_gram919_run0Rows.map Grid.ofRows
private theorem box27686_3_gram919_run0_eq : (box27686_3_gram918_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a2718271523140318721a321439082302130321043a732a787a3a372a271a9414031a3212130321032a7a271a321a0212130321032a7914375a154a1a271a051a32121303210)) = box27686_3_gram919_run0 := by decide +kernel

private def box27686_3_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram919_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a27182715231))).map Grid.toRows)
private def box27686_3_gram919_run32 : Option (Grid 12) := box27686_3_gram919_run32Rows.map Grid.ofRows
private theorem box27686_3_gram919_run32_eq : (box27686_3_gram919_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a27182715231)) = box27686_3_gram919_run32 := by decide +kernel

private def box27686_3_gram919_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram919_run32.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a2))).map Grid.toRows)
private def box27686_3_gram919_run64 : Option (Grid 12) := box27686_3_gram919_run64Rows.map Grid.ofRows
private theorem box27686_3_gram919_run64_eq : (box27686_3_gram919_run32.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a2)) = box27686_3_gram919_run64 := by decide +kernel

private theorem box27686_3_gram919_run : box27686_3_gram918_left.bind (run row27686Orientation.signs 88 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a2718271523140318721a321439082302130321043a732a787a3a372a271a9414031a3212130321032a7a271a321a0212130321032a7914375a154a1a271a051a32121303210) = box27686_3_gram919_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a2718271523140318721a321439082302130321043a732a787a3a372a271a9414031a3212130321032a7a271a321a0212130321032a7914375a154a1a271a051a32121303210 box27686_3_gram919_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a27182715231 box27686_3_gram919_run32_eq (box27686_3_gram919_run64_eq))

def box27686_3_gram919 : Tree 12 := .close 88 0x63b996b8b39898b69675637597539541543186217621532198a0a94082302130321043a732a761a5a9838073914387a270a2a372a03282a152a1a271405154315031a621a321532198a0a940823021306320321043a732a7807387a270a2a3726152a032703282a152a1a2718271523140318721a321439082302130321043a732a787a3a372a271a9414031a3212130321032a7a271a321a0212130321032a7914375a154a1a271a051a32121303210
private theorem box27686_3_gram919_checked : box27686_3_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram918_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram919_run (by decide +kernel)

private def box27686_3_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram918_right.bind (run row27686Orientation.signs 9 0xa251a2415231213042a732a7a451a3515431))).map Grid.toRows)
private def box27686_3_gram920_run0 : Option (Grid 12) := box27686_3_gram920_run0Rows.map Grid.ofRows
private theorem box27686_3_gram920_run0_eq : (box27686_3_gram918_right.bind (run row27686Orientation.signs 9 0xa251a2415231213042a732a7a451a3515431)) = box27686_3_gram920_run0 := by decide +kernel

private theorem box27686_3_gram920_run : box27686_3_gram918_right.bind (run row27686Orientation.signs 9 0xa251a2415231213042a732a7a451a3515431) = box27686_3_gram920_run0 :=
  box27686_3_gram920_run0_eq

def box27686_3_gram920 : Tree 12 := .close 9 0xa251a2415231213042a732a7a451a3515431
private theorem box27686_3_gram920_checked : box27686_3_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram918_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram920_run (by decide +kernel)

def box27686_3_gram918 : Tree 12 := .split 18 0x213032105043a271213043a7a372a271a45154313210a273213032108273213032a74371 1 10 (133535555458154) box27686_3_gram919 box27686_3_gram920
private theorem box27686_3_gram918_checked : box27686_3_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram918_run box27686_3_gram918_left_eq box27686_3_gram918_right_eq box27686_3_gram919_checked box27686_3_gram920_checked

def box27686_3_gram906 : Tree 12 := .split 0 0x0 3 7 (131825312756305) box27686_3_gram907 box27686_3_gram918
private theorem box27686_3_gram906_checked : box27686_3_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram898_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram906_run box27686_3_gram906_left_eq box27686_3_gram906_right_eq box27686_3_gram907_checked box27686_3_gram918_checked

def box27686_3_gram898 : Tree 12 := .split 1 0x54a1 1 7 (-52630962131284) box27686_3_gram899 box27686_3_gram906
private theorem box27686_3_gram898_checked : box27686_3_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram897_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram898_run box27686_3_gram898_left_eq box27686_3_gram898_right_eq box27686_3_gram899_checked box27686_3_gram906_checked

private def box27686_3_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram897_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_3_gram921_run0 : Option (Grid 12) := box27686_3_gram921_run0Rows.map Grid.ofRows
private theorem box27686_3_gram921_run0_eq : (box27686_3_gram897_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_3_gram921_run0 := by decide +kernel

private theorem box27686_3_gram921_run : box27686_3_gram897_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_3_gram921_run0 :=
  box27686_3_gram921_run0_eq

def box27686_3_gram921 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_3_gram921_checked : box27686_3_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram897_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram921_run (by decide +kernel)

def box27686_3_gram897 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram898 box27686_3_gram921
private theorem box27686_3_gram897_checked : box27686_3_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram896_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram897_run box27686_3_gram897_left_eq box27686_3_gram897_right_eq box27686_3_gram898_checked box27686_3_gram921_checked

private def box27686_3_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram896_right.bind (run row27686Orientation.signs 4 0x713071a570937531))).map Grid.toRows)
private def box27686_3_gram922_run0 : Option (Grid 12) := box27686_3_gram922_run0Rows.map Grid.ofRows
private theorem box27686_3_gram922_run0_eq : (box27686_3_gram896_right.bind (run row27686Orientation.signs 4 0x713071a570937531)) = box27686_3_gram922_run0 := by decide +kernel

private theorem box27686_3_gram922_run : box27686_3_gram896_right.bind (run row27686Orientation.signs 4 0x713071a570937531) = box27686_3_gram922_run0 :=
  box27686_3_gram922_run0_eq

def box27686_3_gram922 : Tree 12 := .close 4 0x713071a570937531
private theorem box27686_3_gram922_checked : box27686_3_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram922_run (by decide +kernel)

def box27686_3_gram896 : Tree 12 := .split 0 0x0 3 7 (156059126821663) box27686_3_gram897 box27686_3_gram922
private theorem box27686_3_gram896_checked : box27686_3_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram894_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram896_run box27686_3_gram896_left_eq box27686_3_gram896_right_eq box27686_3_gram897_checked box27686_3_gram922_checked

def box27686_3_gram894 : Tree 12 := .split 1 0xa351 1 7 (-90045034628119) box27686_3_gram895 box27686_3_gram896
theorem box27686_3_gram894_checked : box27686_3_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram840_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram894_run box27686_3_gram894_left_eq box27686_3_gram894_right_eq box27686_3_gram895_checked box27686_3_gram896_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
