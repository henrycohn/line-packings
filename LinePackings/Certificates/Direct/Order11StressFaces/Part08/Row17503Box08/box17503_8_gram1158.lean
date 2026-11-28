module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1158_run : box17503_8_gram1157_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1157_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1157_left

private def box17503_8_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1157_left 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram1158_left : Option (Grid 11) := box17503_8_gram1158_leftRows.map Grid.ofRows
private theorem box17503_8_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1157_left 0 0 1 10 (122349429750258) false = box17503_8_gram1158_left := by decide +kernel

private def box17503_8_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1157_left 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram1158_right : Option (Grid 11) := box17503_8_gram1158_rightRows.map Grid.ofRows
private theorem box17503_8_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1157_left 0 0 1 10 (122349429750258) true = box17503_8_gram1158_right := by decide +kernel

private theorem box17503_8_gram1159_run : box17503_8_gram1158_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1158_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1158_left

private def box17503_8_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1158_left 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram1159_left : Option (Grid 11) := box17503_8_gram1159_leftRows.map Grid.ofRows
private theorem box17503_8_gram1159_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1158_left 0 0 8 10 (-21366643384857) false = box17503_8_gram1159_left := by decide +kernel

private def box17503_8_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1158_left 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram1159_right : Option (Grid 11) := box17503_8_gram1159_rightRows.map Grid.ofRows
private theorem box17503_8_gram1159_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1158_left 0 0 8 10 (-21366643384857) true = box17503_8_gram1159_right := by decide +kernel

private def box17503_8_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1159_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_8_gram1160_run0 : Option (Grid 11) := box17503_8_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1160_run0_eq : (box17503_8_gram1159_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_8_gram1160_run0 := by decide +kernel

private theorem box17503_8_gram1160_run : box17503_8_gram1159_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_8_gram1160_run0 :=
  box17503_8_gram1160_run0_eq

private def box17503_8_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1160_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1160_left : Option (Grid 11) := box17503_8_gram1160_leftRows.map Grid.ofRows
private theorem box17503_8_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1160_run0 0 0 1 8 (124662301298082) false = box17503_8_gram1160_left := by decide +kernel

private def box17503_8_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1160_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1160_right : Option (Grid 11) := box17503_8_gram1160_rightRows.map Grid.ofRows
private theorem box17503_8_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1160_run0 0 0 1 8 (124662301298082) true = box17503_8_gram1160_right := by decide +kernel

private def box17503_8_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1160_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_8_gram1161_run0 : Option (Grid 11) := box17503_8_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1161_run0_eq : (box17503_8_gram1160_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_8_gram1161_run0 := by decide +kernel

private theorem box17503_8_gram1161_run : box17503_8_gram1160_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_8_gram1161_run0 :=
  box17503_8_gram1161_run0_eq

def box17503_8_gram1161 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_8_gram1161_checked : box17503_8_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1160_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1161_run (by decide +kernel)

private def box17503_8_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1160_right.bind (run row17503Orientation.signs 7 0x5183408153a887a384a1a3818031))).map Grid.toRows)
private def box17503_8_gram1162_run0 : Option (Grid 11) := box17503_8_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1162_run0_eq : (box17503_8_gram1160_right.bind (run row17503Orientation.signs 7 0x5183408153a887a384a1a3818031)) = box17503_8_gram1162_run0 := by decide +kernel

private theorem box17503_8_gram1162_run : box17503_8_gram1160_right.bind (run row17503Orientation.signs 7 0x5183408153a887a384a1a3818031) = box17503_8_gram1162_run0 :=
  box17503_8_gram1162_run0_eq

private def box17503_8_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1162_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1162_left : Option (Grid 11) := box17503_8_gram1162_leftRows.map Grid.ofRows
private theorem box17503_8_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1162_run0 0 0 1 10 (109726581454583) false = box17503_8_gram1162_left := by decide +kernel

private def box17503_8_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1162_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1162_right : Option (Grid 11) := box17503_8_gram1162_rightRows.map Grid.ofRows
private theorem box17503_8_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1162_run0 0 0 1 10 (109726581454583) true = box17503_8_gram1162_right := by decide +kernel

private def box17503_8_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1162_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_8_gram1163_run0 : Option (Grid 11) := box17503_8_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1163_run0_eq : (box17503_8_gram1162_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_8_gram1163_run0 := by decide +kernel

private theorem box17503_8_gram1163_run : box17503_8_gram1162_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_8_gram1163_run0 :=
  box17503_8_gram1163_run0_eq

def box17503_8_gram1163 : Tree 11 := .close 2 0x817387a1
private theorem box17503_8_gram1163_checked : box17503_8_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1162_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1163_run (by decide +kernel)

private def box17503_8_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1162_right.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381))).map Grid.toRows)
private def box17503_8_gram1164_run0 : Option (Grid 11) := box17503_8_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1164_run0_eq : (box17503_8_gram1162_right.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381)) = box17503_8_gram1164_run0 := by decide +kernel

private def box17503_8_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1164_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a1))).map Grid.toRows)
private def box17503_8_gram1164_run8 : Option (Grid 11) := box17503_8_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1164_run8_eq : (box17503_8_gram1164_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a1)) = box17503_8_gram1164_run8 := by decide +kernel

private def box17503_8_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1164_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a0))).map Grid.toRows)
private def box17503_8_gram1164_run16 : Option (Grid 11) := box17503_8_gram1164_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1164_run16_eq : (box17503_8_gram1164_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a19781938143815371873184a082a0)) = box17503_8_gram1164_run16 := by decide +kernel

private def box17503_8_gram1164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1164_run16.bind (run row17503Orientation.signs 5 0x927692857285954375a1))).map Grid.toRows)
private def box17503_8_gram1164_run24 : Option (Grid 11) := box17503_8_gram1164_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1164_run24_eq : (box17503_8_gram1164_run16.bind (run row17503Orientation.signs 5 0x927692857285954375a1)) = box17503_8_gram1164_run24 := by decide +kernel

private theorem box17503_8_gram1164_run : box17503_8_gram1162_right.bind (run row17503Orientation.signs 29 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381) = box17503_8_gram1164_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381 box17503_8_gram1164_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a1 box17503_8_gram1164_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927692857285954375a154a19781938143815371873184a082a0 box17503_8_gram1164_run16_eq (box17503_8_gram1164_run24_eq)))

def box17503_8_gram1164 : Tree 11 := .close 29 0x927692857285954375a154a19781938143815371873184a082a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381
private theorem box17503_8_gram1164_checked : box17503_8_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1162_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1164_run (by decide +kernel)

def box17503_8_gram1162 : Tree 11 := .split 7 0x5183408153a887a384a1a3818031 1 10 (109726581454583) box17503_8_gram1163 box17503_8_gram1164
private theorem box17503_8_gram1162_checked : box17503_8_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1160_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1162_run box17503_8_gram1162_left_eq box17503_8_gram1162_right_eq box17503_8_gram1163_checked box17503_8_gram1164_checked

def box17503_8_gram1160 : Tree 11 := .split 1 0x40a1 1 8 (124662301298082) box17503_8_gram1161 box17503_8_gram1162
private theorem box17503_8_gram1160_checked : box17503_8_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1159_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1160_run box17503_8_gram1160_left_eq box17503_8_gram1160_right_eq box17503_8_gram1161_checked box17503_8_gram1162_checked

private theorem box17503_8_gram1165_run : box17503_8_gram1159_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1159_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1159_right

private def box17503_8_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1159_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1165_left : Option (Grid 11) := box17503_8_gram1165_leftRows.map Grid.ofRows
private theorem box17503_8_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1159_right 0 0 1 8 (124662301298082) false = box17503_8_gram1165_left := by decide +kernel

private def box17503_8_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1159_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1165_right : Option (Grid 11) := box17503_8_gram1165_rightRows.map Grid.ofRows
private theorem box17503_8_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1159_right 0 0 1 8 (124662301298082) true = box17503_8_gram1165_right := by decide +kernel

private def box17503_8_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1165_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram1166_run0 : Option (Grid 11) := box17503_8_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1166_run0_eq : (box17503_8_gram1165_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram1166_run0 := by decide +kernel

private theorem box17503_8_gram1166_run : box17503_8_gram1165_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram1166_run0 :=
  box17503_8_gram1166_run0_eq

def box17503_8_gram1166 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram1166_checked : box17503_8_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1165_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1166_run (by decide +kernel)

private def box17503_8_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1165_right.bind (run row17503Orientation.signs 7 0x807387a1873171a887a3a3818031))).map Grid.toRows)
private def box17503_8_gram1167_run0 : Option (Grid 11) := box17503_8_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1167_run0_eq : (box17503_8_gram1165_right.bind (run row17503Orientation.signs 7 0x807387a1873171a887a3a3818031)) = box17503_8_gram1167_run0 := by decide +kernel

private theorem box17503_8_gram1167_run : box17503_8_gram1165_right.bind (run row17503Orientation.signs 7 0x807387a1873171a887a3a3818031) = box17503_8_gram1167_run0 :=
  box17503_8_gram1167_run0_eq

def box17503_8_gram1167 : Tree 11 := .close 7 0x807387a1873171a887a3a3818031
private theorem box17503_8_gram1167_checked : box17503_8_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1165_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1167_run (by decide +kernel)

def box17503_8_gram1165 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1166 box17503_8_gram1167
private theorem box17503_8_gram1165_checked : box17503_8_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1159_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1165_run box17503_8_gram1165_left_eq box17503_8_gram1165_right_eq box17503_8_gram1166_checked box17503_8_gram1167_checked

def box17503_8_gram1159 : Tree 11 := .split 0 0x0 8 10 (-21366643384857) box17503_8_gram1160 box17503_8_gram1165
private theorem box17503_8_gram1159_checked : box17503_8_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1158_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1159_run box17503_8_gram1159_left_eq box17503_8_gram1159_right_eq box17503_8_gram1160_checked box17503_8_gram1165_checked

private def box17503_8_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1158_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_8_gram1168_run0 : Option (Grid 11) := box17503_8_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1168_run0_eq : (box17503_8_gram1158_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_8_gram1168_run0 := by decide +kernel

private theorem box17503_8_gram1168_run : box17503_8_gram1158_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_8_gram1168_run0 :=
  box17503_8_gram1168_run0_eq

private def box17503_8_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1168_run0 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram1168_left : Option (Grid 11) := box17503_8_gram1168_leftRows.map Grid.ofRows
private theorem box17503_8_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1168_run0 0 0 8 10 (-21366643384857) false = box17503_8_gram1168_left := by decide +kernel

private def box17503_8_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1168_run0 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram1168_right : Option (Grid 11) := box17503_8_gram1168_rightRows.map Grid.ofRows
private theorem box17503_8_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1168_run0 0 0 8 10 (-21366643384857) true = box17503_8_gram1168_right := by decide +kernel

private theorem box17503_8_gram1169_run : box17503_8_gram1168_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1168_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1168_left

private def box17503_8_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1168_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1169_left : Option (Grid 11) := box17503_8_gram1169_leftRows.map Grid.ofRows
private theorem box17503_8_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1168_left 0 0 1 8 (124662301298082) false = box17503_8_gram1169_left := by decide +kernel

private def box17503_8_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1168_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1169_right : Option (Grid 11) := box17503_8_gram1169_rightRows.map Grid.ofRows
private theorem box17503_8_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1168_left 0 0 1 8 (124662301298082) true = box17503_8_gram1169_right := by decide +kernel

private def box17503_8_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1169_left.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a2854381408184a082a021a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_8_gram1170_run0 : Option (Grid 11) := box17503_8_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run0_eq : (box17503_8_gram1169_left.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a2854381408184a082a021a0a25050a840a1a0818031)) = box17503_8_gram1170_run0 := by decide +kernel

private def box17503_8_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1170_run0.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a28543814081))).map Grid.toRows)
private def box17503_8_gram1170_run8 : Option (Grid 11) := box17503_8_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run8_eq : (box17503_8_gram1170_run0.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a28543814081)) = box17503_8_gram1170_run8 := by decide +kernel

private def box17503_8_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1170_run8.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a2859184))).map Grid.toRows)
private def box17503_8_gram1170_run16 : Option (Grid 11) := box17503_8_gram1170_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run16_eq : (box17503_8_gram1170_run8.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a2859184)) = box17503_8_gram1170_run16 := by decide +kernel

private def box17503_8_gram1170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1170_run16.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341))).map Grid.toRows)
private def box17503_8_gram1170_run24 : Option (Grid 11) := box17503_8_gram1170_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run24_eq : (box17503_8_gram1170_run16.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341)) = box17503_8_gram1170_run24 := by decide +kernel

private def box17503_8_gram1170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1170_run24.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130))).map Grid.toRows)
private def box17503_8_gram1170_run32 : Option (Grid 11) := box17503_8_gram1170_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run32_eq : (box17503_8_gram1170_run24.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130)) = box17503_8_gram1170_run32 := by decide +kernel

private def box17503_8_gram1170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1170_run32.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692))).map Grid.toRows)
private def box17503_8_gram1170_run40 : Option (Grid 11) := box17503_8_gram1170_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run40_eq : (box17503_8_gram1170_run32.bind (run row17503Orientation.signs 8 0x92719761726121306120321061989184219360738692)) = box17503_8_gram1170_run40 := by decide +kernel

private def box17503_8_gram1170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1170_run40.bind (run row17503Orientation.signs 3 0x927197617261))).map Grid.toRows)
private def box17503_8_gram1170_run48 : Option (Grid 11) := box17503_8_gram1170_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1170_run48_eq : (box17503_8_gram1170_run40.bind (run row17503Orientation.signs 3 0x927197617261)) = box17503_8_gram1170_run48 := by decide +kernel

private theorem box17503_8_gram1170_run : box17503_8_gram1169_left.bind (run row17503Orientation.signs 51 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a2854381408184a082a021a0a25050a840a1a0818031) = box17503_8_gram1170_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a2854381408184a082a021a0a25050a840a1a0818031 box17503_8_gram1170_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a28543814081 box17503_8_gram1170_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a2859184 box17503_8_gram1170_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341 box17503_8_gram1170_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130 box17503_8_gram1170_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x92719761726121306120321061989184219360738692 box17503_8_gram1170_run40_eq (box17503_8_gram1170_run48_eq))))))

def box17503_8_gram1170 : Tree 11 := .close 51 0x92719761726121306120321061989184219360738692639286529381923184a082a032a02130321021a870a8a285918487a39381a341403184a082a0213043103210a28591844381403184a082a04310a2854381408184a082a021a0a25050a840a1a0818031
private theorem box17503_8_gram1170_checked : box17503_8_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1169_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1170_run (by decide +kernel)

private def box17503_8_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1169_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_8_gram1171_run0 : Option (Grid 11) := box17503_8_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1171_run0_eq : (box17503_8_gram1169_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_8_gram1171_run0 := by decide +kernel

private theorem box17503_8_gram1171_run : box17503_8_gram1169_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_8_gram1171_run0 :=
  box17503_8_gram1171_run0_eq

private def box17503_8_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1171_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1171_left : Option (Grid 11) := box17503_8_gram1171_leftRows.map Grid.ofRows
private theorem box17503_8_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1171_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1171_left := by decide +kernel

private def box17503_8_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1171_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1171_right : Option (Grid 11) := box17503_8_gram1171_rightRows.map Grid.ofRows
private theorem box17503_8_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1171_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1171_right := by decide +kernel

private def box17503_8_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1171_left.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a891844381a25184a051a850a840a1a381a081))).map Grid.toRows)
private def box17503_8_gram1172_run0 : Option (Grid 11) := box17503_8_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run0_eq : (box17503_8_gram1171_left.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a891844381a25184a051a850a840a1a381a081)) = box17503_8_gram1172_run0 := by decide +kernel

private def box17503_8_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run0.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a89184))).map Grid.toRows)
private def box17503_8_gram1172_run8 : Option (Grid 11) := box17503_8_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run8_eq : (box17503_8_gram1172_run0.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a89184)) = box17503_8_gram1172_run8 := by decide +kernel

private def box17503_8_gram1172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run8.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a2853285))).map Grid.toRows)
private def box17503_8_gram1172_run16 : Option (Grid 11) := box17503_8_gram1172_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run16_eq : (box17503_8_gram1172_run8.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a2853285)) = box17503_8_gram1172_run16 := by decide +kernel

private def box17503_8_gram1172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run16.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a03240))).map Grid.toRows)
private def box17503_8_gram1172_run24 : Option (Grid 11) := box17503_8_gram1172_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run24_eq : (box17503_8_gram1172_run16.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a03240)) = box17503_8_gram1172_run24 := by decide +kernel

private def box17503_8_gram1172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run24.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298))).map Grid.toRows)
private def box17503_8_gram1172_run32 : Option (Grid 11) := box17503_8_gram1172_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run32_eq : (box17503_8_gram1172_run24.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298)) = box17503_8_gram1172_run32 := by decide +kernel

private def box17503_8_gram1172_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run32.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652))).map Grid.toRows)
private def box17503_8_gram1172_run40 : Option (Grid 11) := box17503_8_gram1172_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run40_eq : (box17503_8_gram1172_run32.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652)) = box17503_8_gram1172_run40 := by decide +kernel

private def box17503_8_gram1172_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run40.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a0958021306120321042986198))).map Grid.toRows)
private def box17503_8_gram1172_run48 : Option (Grid 11) := box17503_8_gram1172_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run48_eq : (box17503_8_gram1172_run40.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231a92182a0958021306120321042986198)) = box17503_8_gram1172_run48 := by decide +kernel

private def box17503_8_gram1172_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run48.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231))).map Grid.toRows)
private def box17503_8_gram1172_run56 : Option (Grid 11) := box17503_8_gram1172_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run56_eq : (box17503_8_gram1172_run48.bind (run row17503Orientation.signs 8 0x2176619591a421a465929582913272a193819231)) = box17503_8_gram1172_run56 := by decide +kernel

private def box17503_8_gram1172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1172_run56.bind (run row17503Orientation.signs 2 0x21766195))).map Grid.toRows)
private def box17503_8_gram1172_run64 : Option (Grid 11) := box17503_8_gram1172_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1172_run64_eq : (box17503_8_gram1172_run56.bind (run row17503Orientation.signs 2 0x21766195)) = box17503_8_gram1172_run64 := by decide +kernel

private theorem box17503_8_gram1172_run : box17503_8_gram1171_left.bind (run row17503Orientation.signs 66 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a891844381a25184a051a850a840a1a381a081) = box17503_8_gram1172_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a891844381a25184a051a850a840a1a381a081 box17503_8_gram1172_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a89184 box17503_8_gram1172_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a2853285 box17503_8_gram1172_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a03240 box17503_8_gram1172_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298 box17503_8_gram1172_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652 box17503_8_gram1172_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x2176619591a421a465929582913272a193819231a92182a0958021306120321042986198 box17503_8_gram1172_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619591a421a465929582913272a193819231 box17503_8_gram1172_run56_eq (box17503_8_gram1172_run64_eq))))))))

def box17503_8_gram1172 : Tree 11 := .close 66 0x2176619591a421a465929582913272a193819231a92182a095802130612032104298619851987296a28591a421a4a98295828652938190819231903182a021a032404298a28591a421a4a982923182a021a032404298a285923182a042a021a0a285328582a0a28582a0a285938182a053a891844381a25184a051a850a840a1a381a081
private theorem box17503_8_gram1172_checked : box17503_8_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1171_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1172_run (by decide +kernel)

private def box17503_8_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1171_right.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041))).map Grid.toRows)
private def box17503_8_gram1173_run0 : Option (Grid 11) := box17503_8_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1173_run0_eq : (box17503_8_gram1171_right.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041)) = box17503_8_gram1173_run0 := by decide +kernel

private def box17503_8_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1173_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a09184))).map Grid.toRows)
private def box17503_8_gram1173_run8 : Option (Grid 11) := box17503_8_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1173_run8_eq : (box17503_8_gram1173_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a09184)) = box17503_8_gram1173_run8 := by decide +kernel

private def box17503_8_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1173_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8))).map Grid.toRows)
private def box17503_8_gram1173_run16 : Option (Grid 11) := box17503_8_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1173_run16_eq : (box17503_8_gram1173_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8)) = box17503_8_gram1173_run16 := by decide +kernel

private def box17503_8_gram1173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1173_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a0))).map Grid.toRows)
private def box17503_8_gram1173_run24 : Option (Grid 11) := box17503_8_gram1173_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1173_run24_eq : (box17503_8_gram1173_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a0)) = box17503_8_gram1173_run24 := by decide +kernel

private def box17503_8_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1173_run24.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a4))).map Grid.toRows)
private def box17503_8_gram1173_run32 : Option (Grid 11) := box17503_8_gram1173_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1173_run32_eq : (box17503_8_gram1173_run24.bind (run row17503Orientation.signs 8 0x4210409821a442939062603293819231903121a0321091a4)) = box17503_8_gram1173_run32 := by decide +kernel

private def box17503_8_gram1173_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1173_run32.bind (run row17503Orientation.signs 4 0x4210409821a44293))).map Grid.toRows)
private def box17503_8_gram1173_run40 : Option (Grid 11) := box17503_8_gram1173_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1173_run40_eq : (box17503_8_gram1173_run32.bind (run row17503Orientation.signs 4 0x4210409821a44293)) = box17503_8_gram1173_run40 := by decide +kernel

private theorem box17503_8_gram1173_run : box17503_8_gram1171_right.bind (run row17503Orientation.signs 44 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041) = box17503_8_gram1173_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041 box17503_8_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a09184 box17503_8_gram1173_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8 box17503_8_gram1173_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a0 box17503_8_gram1173_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x4210409821a442939062603293819231903121a0321091a4 box17503_8_gram1173_run32_eq (box17503_8_gram1173_run40_eq)))))

def box17503_8_gram1173 : Tree 11 := .close 44 0x4210409821a442939062603293819231903121a0321091a421a4a9824298a285924382a042a021a032404298a285923182a042a021a032a8a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041
private theorem box17503_8_gram1173_checked : box17503_8_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1171_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1173_run (by decide +kernel)

def box17503_8_gram1171 : Tree 11 := .split 2 0xa0818031 1 10 (134972278045933) box17503_8_gram1172 box17503_8_gram1173
private theorem box17503_8_gram1171_checked : box17503_8_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1169_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1171_run box17503_8_gram1171_left_eq box17503_8_gram1171_right_eq box17503_8_gram1172_checked box17503_8_gram1173_checked

def box17503_8_gram1169 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1170 box17503_8_gram1171
private theorem box17503_8_gram1169_checked : box17503_8_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1168_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1169_run box17503_8_gram1169_left_eq box17503_8_gram1169_right_eq box17503_8_gram1170_checked box17503_8_gram1171_checked

private def box17503_8_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1168_right.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_8_gram1174_run0 : Option (Grid 11) := box17503_8_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1174_run0_eq : (box17503_8_gram1168_right.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_8_gram1174_run0 := by decide +kernel

private theorem box17503_8_gram1174_run : box17503_8_gram1168_right.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_8_gram1174_run0 :=
  box17503_8_gram1174_run0_eq

private def box17503_8_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1174_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1174_left : Option (Grid 11) := box17503_8_gram1174_leftRows.map Grid.ofRows
private theorem box17503_8_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1174_run0 0 0 1 8 (124662301298082) false = box17503_8_gram1174_left := by decide +kernel

private def box17503_8_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1174_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1174_right : Option (Grid 11) := box17503_8_gram1174_rightRows.map Grid.ofRows
private theorem box17503_8_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1174_run0 0 0 1 8 (124662301298082) true = box17503_8_gram1174_right := by decide +kernel

private def box17503_8_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1174_left.bind (run row17503Orientation.signs 8 0x60737063639260929062923190312130321070a887a3938121a0a38091a4a981a081))).map Grid.toRows)
private def box17503_8_gram1175_run0 : Option (Grid 11) := box17503_8_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1175_run0_eq : (box17503_8_gram1174_left.bind (run row17503Orientation.signs 8 0x60737063639260929062923190312130321070a887a3938121a0a38091a4a981a081)) = box17503_8_gram1175_run0 := by decide +kernel

private def box17503_8_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1175_run0.bind (run row17503Orientation.signs 8 0x607370636392609290629231903121303210))).map Grid.toRows)
private def box17503_8_gram1175_run8 : Option (Grid 11) := box17503_8_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1175_run8_eq : (box17503_8_gram1175_run0.bind (run row17503Orientation.signs 8 0x607370636392609290629231903121303210)) = box17503_8_gram1175_run8 := by decide +kernel

private def box17503_8_gram1175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1175_run8.bind (run row17503Orientation.signs 1 0x6073))).map Grid.toRows)
private def box17503_8_gram1175_run16 : Option (Grid 11) := box17503_8_gram1175_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1175_run16_eq : (box17503_8_gram1175_run8.bind (run row17503Orientation.signs 1 0x6073)) = box17503_8_gram1175_run16 := by decide +kernel

private theorem box17503_8_gram1175_run : box17503_8_gram1174_left.bind (run row17503Orientation.signs 17 0x60737063639260929062923190312130321070a887a3938121a0a38091a4a981a081) = box17503_8_gram1175_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x60737063639260929062923190312130321070a887a3938121a0a38091a4a981a081 box17503_8_gram1175_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x607370636392609290629231903121303210 box17503_8_gram1175_run8_eq (box17503_8_gram1175_run16_eq))

def box17503_8_gram1175 : Tree 11 := .close 17 0x60737063639260929062923190312130321070a887a3938121a0a38091a4a981a081
private theorem box17503_8_gram1175_checked : box17503_8_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1174_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1175_run (by decide +kernel)

private def box17503_8_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1174_right.bind (run row17503Orientation.signs 8 0x9184403184a043104031438184a04031438184a04031438184a090314031a38093814381a0818031))).map Grid.toRows)
private def box17503_8_gram1176_run0 : Option (Grid 11) := box17503_8_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1176_run0_eq : (box17503_8_gram1174_right.bind (run row17503Orientation.signs 8 0x9184403184a043104031438184a04031438184a04031438184a090314031a38093814381a0818031)) = box17503_8_gram1176_run0 := by decide +kernel

private def box17503_8_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1176_run0.bind (run row17503Orientation.signs 8 0x9184403184a043104031438184a04031438184a040314381))).map Grid.toRows)
private def box17503_8_gram1176_run8 : Option (Grid 11) := box17503_8_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1176_run8_eq : (box17503_8_gram1176_run0.bind (run row17503Orientation.signs 8 0x9184403184a043104031438184a04031438184a040314381)) = box17503_8_gram1176_run8 := by decide +kernel

private def box17503_8_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1176_run8.bind (run row17503Orientation.signs 4 0x9184403184a04310))).map Grid.toRows)
private def box17503_8_gram1176_run16 : Option (Grid 11) := box17503_8_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1176_run16_eq : (box17503_8_gram1176_run8.bind (run row17503Orientation.signs 4 0x9184403184a04310)) = box17503_8_gram1176_run16 := by decide +kernel

private theorem box17503_8_gram1176_run : box17503_8_gram1174_right.bind (run row17503Orientation.signs 20 0x9184403184a043104031438184a04031438184a04031438184a090314031a38093814381a0818031) = box17503_8_gram1176_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9184403184a043104031438184a04031438184a04031438184a090314031a38093814381a0818031 box17503_8_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9184403184a043104031438184a04031438184a040314381 box17503_8_gram1176_run8_eq (box17503_8_gram1176_run16_eq))

private def box17503_8_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1176_run16 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1176_left : Option (Grid 11) := box17503_8_gram1176_leftRows.map Grid.ofRows
private theorem box17503_8_gram1176_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1176_run16 0 0 1 10 (134972278045933) false = box17503_8_gram1176_left := by decide +kernel

private def box17503_8_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1176_run16 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1176_right : Option (Grid 11) := box17503_8_gram1176_rightRows.map Grid.ofRows
private theorem box17503_8_gram1176_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1176_run16 0 0 1 10 (134972278045933) true = box17503_8_gram1176_right := by decide +kernel

private def box17503_8_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1176_left.bind (run row17503Orientation.signs 8 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0918487a3a3819381a081403184a04310))).map Grid.toRows)
private def box17503_8_gram1177_run0 : Option (Grid 11) := box17503_8_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1177_run0_eq : (box17503_8_gram1176_left.bind (run row17503Orientation.signs 8 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0918487a3a3819381a081403184a04310)) = box17503_8_gram1177_run0 := by decide +kernel

private def box17503_8_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1177_run0.bind (run row17503Orientation.signs 8 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0))).map Grid.toRows)
private def box17503_8_gram1177_run8 : Option (Grid 11) := box17503_8_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1177_run8_eq : (box17503_8_gram1177_run0.bind (run row17503Orientation.signs 8 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0)) = box17503_8_gram1177_run8 := by decide +kernel

private def box17503_8_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1177_run8.bind (run row17503Orientation.signs 8 0x976297818731923121a0327021707230a0877296918497839183))).map Grid.toRows)
private def box17503_8_gram1177_run16 : Option (Grid 11) := box17503_8_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1177_run16_eq : (box17503_8_gram1177_run8.bind (run row17503Orientation.signs 8 0x976297818731923121a0327021707230a0877296918497839183)) = box17503_8_gram1177_run16 := by decide +kernel

private def box17503_8_gram1177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1177_run16.bind (run row17503Orientation.signs 5 0x976297818731923121a0))).map Grid.toRows)
private def box17503_8_gram1177_run24 : Option (Grid 11) := box17503_8_gram1177_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1177_run24_eq : (box17503_8_gram1177_run16.bind (run row17503Orientation.signs 5 0x976297818731923121a0)) = box17503_8_gram1177_run24 := by decide +kernel

private theorem box17503_8_gram1177_run : box17503_8_gram1176_left.bind (run row17503Orientation.signs 29 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0918487a3a3819381a081403184a04310) = box17503_8_gram1177_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0918487a3a3819381a081403184a04310 box17503_8_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0 box17503_8_gram1177_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297818731923121a0327021707230a0877296918497839183 box17503_8_gram1177_run16_eq (box17503_8_gram1177_run24_eq)))

def box17503_8_gram1177 : Tree 11 := .close 29 0x976297818731923121a0327021707230a087729691849783918371837083817387a19381923184a021a0918487a3a3819381a081403184a04310
private theorem box17503_8_gram1177_checked : box17503_8_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1176_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1177_run (by decide +kernel)

private def box17503_8_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1176_right.bind (run row17503Orientation.signs 7 0x4381403184a0431051a44381a041))).map Grid.toRows)
private def box17503_8_gram1178_run0 : Option (Grid 11) := box17503_8_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1178_run0_eq : (box17503_8_gram1176_right.bind (run row17503Orientation.signs 7 0x4381403184a0431051a44381a041)) = box17503_8_gram1178_run0 := by decide +kernel

private theorem box17503_8_gram1178_run : box17503_8_gram1176_right.bind (run row17503Orientation.signs 7 0x4381403184a0431051a44381a041) = box17503_8_gram1178_run0 :=
  box17503_8_gram1178_run0_eq

private def box17503_8_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1178_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1178_left : Option (Grid 11) := box17503_8_gram1178_leftRows.map Grid.ofRows
private theorem box17503_8_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1178_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1178_left := by decide +kernel

private def box17503_8_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1178_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1178_right : Option (Grid 11) := box17503_8_gram1178_rightRows.map Grid.ofRows
private theorem box17503_8_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1178_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1178_right := by decide +kernel

private def box17503_8_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1178_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819231723071a870a887a19381918487a3a381a380))).map Grid.toRows)
private def box17503_8_gram1179_run0 : Option (Grid 11) := box17503_8_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1179_run0_eq : (box17503_8_gram1178_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819231723071a870a887a19381918487a3a381a380)) = box17503_8_gram1179_run0 := by decide +kernel

private def box17503_8_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1179_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276978192317230))).map Grid.toRows)
private def box17503_8_gram1179_run8 : Option (Grid 11) := box17503_8_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1179_run8_eq : (box17503_8_gram1179_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276978192317230)) = box17503_8_gram1179_run8 := by decide +kernel

private def box17503_8_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1179_run8.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_8_gram1179_run16 : Option (Grid 11) := box17503_8_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1179_run16_eq : (box17503_8_gram1179_run8.bind (run row17503Orientation.signs 1 0x9321)) = box17503_8_gram1179_run16 := by decide +kernel

private theorem box17503_8_gram1179_run : box17503_8_gram1178_left.bind (run row17503Orientation.signs 17 0x93212130321021977296927697819231723071a870a887a19381918487a3a381a380) = box17503_8_gram1179_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93212130321021977296927697819231723071a870a887a19381918487a3a381a380 box17503_8_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x932121303210219772969276978192317230 box17503_8_gram1179_run8_eq (box17503_8_gram1179_run16_eq))

def box17503_8_gram1179 : Tree 11 := .close 17 0x93212130321021977296927697819231723071a870a887a19381918487a3a381a380
private theorem box17503_8_gram1179_checked : box17503_8_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1178_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1179_run (by decide +kernel)

private def box17503_8_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1178_right.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184908487a3a981a381a081403184a0a380))).map Grid.toRows)
private def box17503_8_gram1180_run0 : Option (Grid 11) := box17503_8_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1180_run0_eq : (box17503_8_gram1178_right.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184908487a3a981a381a081403184a0a380)) = box17503_8_gram1180_run0 := by decide +kernel

private def box17503_8_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1180_run0.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184))).map Grid.toRows)
private def box17503_8_gram1180_run8 : Option (Grid 11) := box17503_8_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1180_run8_eq : (box17503_8_gram1180_run0.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184)) = box17503_8_gram1180_run8 := by decide +kernel

private def box17503_8_gram1180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1180_run8.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a0))).map Grid.toRows)
private def box17503_8_gram1180_run16 : Option (Grid 11) := box17503_8_gram1180_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1180_run16_eq : (box17503_8_gram1180_run8.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a0)) = box17503_8_gram1180_run16 := by decide +kernel

private def box17503_8_gram1180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1180_run16.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a821877296))).map Grid.toRows)
private def box17503_8_gram1180_run24 : Option (Grid 11) := box17503_8_gram1180_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1180_run24_eq : (box17503_8_gram1180_run16.bind (run row17503Orientation.signs 8 0x9062603232919381327172302130321070a821877296)) = box17503_8_gram1180_run24 := by decide +kernel

private def box17503_8_gram1180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1180_run24.bind (run row17503Orientation.signs 3 0x906260323291))).map Grid.toRows)
private def box17503_8_gram1180_run32 : Option (Grid 11) := box17503_8_gram1180_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1180_run32_eq : (box17503_8_gram1180_run24.bind (run row17503Orientation.signs 3 0x906260323291)) = box17503_8_gram1180_run32 := by decide +kernel

private theorem box17503_8_gram1180_run : box17503_8_gram1178_right.bind (run row17503Orientation.signs 35 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184908487a3a981a381a081403184a0a380) = box17503_8_gram1180_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184908487a3a981a381a081403184a0a380 box17503_8_gram1180_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184 box17503_8_gram1180_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a0 box17503_8_gram1180_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9062603232919381327172302130321070a821877296 box17503_8_gram1180_run24_eq (box17503_8_gram1180_run32_eq))))

def box17503_8_gram1180 : Tree 11 := .close 35 0x9062603232919381327172302130321070a82187729691849783718387a193819251923184a021a0958095a851a850a8a28593849184908487a3a981a381a081403184a0a380
private theorem box17503_8_gram1180_checked : box17503_8_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1178_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1180_run (by decide +kernel)

def box17503_8_gram1178 : Tree 11 := .split 7 0x4381403184a0431051a44381a041 8 10 (-8743795089182) box17503_8_gram1179 box17503_8_gram1180
private theorem box17503_8_gram1178_checked : box17503_8_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1176_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1178_run box17503_8_gram1178_left_eq box17503_8_gram1178_right_eq box17503_8_gram1179_checked box17503_8_gram1180_checked

def box17503_8_gram1176 : Tree 11 := .split 20 0x9184403184a043104031438184a04031438184a04031438184a090314031a38093814381a0818031 1 10 (134972278045933) box17503_8_gram1177 box17503_8_gram1178
private theorem box17503_8_gram1176_checked : box17503_8_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1174_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1176_run box17503_8_gram1176_left_eq box17503_8_gram1176_right_eq box17503_8_gram1177_checked box17503_8_gram1178_checked

def box17503_8_gram1174 : Tree 11 := .split 2 0x918484a1 1 8 (124662301298082) box17503_8_gram1175 box17503_8_gram1176
private theorem box17503_8_gram1174_checked : box17503_8_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1168_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1174_run box17503_8_gram1174_left_eq box17503_8_gram1174_right_eq box17503_8_gram1175_checked box17503_8_gram1176_checked

def box17503_8_gram1168 : Tree 11 := .split 2 0x51a4a041 8 10 (-21366643384857) box17503_8_gram1169 box17503_8_gram1174
private theorem box17503_8_gram1168_checked : box17503_8_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1158_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1168_run box17503_8_gram1168_left_eq box17503_8_gram1168_right_eq box17503_8_gram1169_checked box17503_8_gram1174_checked

def box17503_8_gram1158 : Tree 11 := .split 0 0x0 1 10 (122349429750258) box17503_8_gram1159 box17503_8_gram1168
theorem box17503_8_gram1158_checked : box17503_8_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1157_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1158_run box17503_8_gram1158_left_eq box17503_8_gram1158_right_eq box17503_8_gram1159_checked box17503_8_gram1168_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
