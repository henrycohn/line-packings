module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_9_gram79_run : box27034_9_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram5_right

private def box27034_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram5_right 0 0 0 6 (89857128406212) false).map Grid.toRows)
private def box27034_9_gram79_left : Option (Grid 12) := box27034_9_gram79_leftRows.map Grid.ofRows
private theorem box27034_9_gram79_left_eq : splitChild? row27034Orientation.signs box27034_9_gram5_right 0 0 0 6 (89857128406212) false = box27034_9_gram79_left := by decide +kernel

private def box27034_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram5_right 0 0 0 6 (89857128406212) true).map Grid.toRows)
private def box27034_9_gram79_right : Option (Grid 12) := box27034_9_gram79_rightRows.map Grid.ofRows
private theorem box27034_9_gram79_right_eq : splitChild? row27034Orientation.signs box27034_9_gram5_right 0 0 0 6 (89857128406212) true = box27034_9_gram79_right := by decide +kernel

private theorem box27034_9_gram80_run : box27034_9_gram79_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram79_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram79_left

private def box27034_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram79_left 0 0 0 11 (-27491077719767) false).map Grid.toRows)
private def box27034_9_gram80_left : Option (Grid 12) := box27034_9_gram80_leftRows.map Grid.ofRows
private theorem box27034_9_gram80_left_eq : splitChild? row27034Orientation.signs box27034_9_gram79_left 0 0 0 11 (-27491077719767) false = box27034_9_gram80_left := by decide +kernel

private def box27034_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram79_left 0 0 0 11 (-27491077719767) true).map Grid.toRows)
private def box27034_9_gram80_right : Option (Grid 12) := box27034_9_gram80_rightRows.map Grid.ofRows
private theorem box27034_9_gram80_right_eq : splitChild? row27034Orientation.signs box27034_9_gram79_left 0 0 0 11 (-27491077719767) true = box27034_9_gram80_right := by decide +kernel

private def box27034_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram80_left.bind (run row27034Orientation.signs 9 0x213032102130632032102130321021b0b410))).map Grid.toRows)
private def box27034_9_gram81_run0 : Option (Grid 12) := box27034_9_gram81_run0Rows.map Grid.ofRows
private theorem box27034_9_gram81_run0_eq : (box27034_9_gram80_left.bind (run row27034Orientation.signs 9 0x213032102130632032102130321021b0b410)) = box27034_9_gram81_run0 := by decide +kernel

private theorem box27034_9_gram81_run : box27034_9_gram80_left.bind (run row27034Orientation.signs 9 0x213032102130632032102130321021b0b410) = box27034_9_gram81_run0 :=
  box27034_9_gram81_run0_eq

private def box27034_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram81_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram81_left : Option (Grid 12) := box27034_9_gram81_leftRows.map Grid.ofRows
private theorem box27034_9_gram81_left_eq : splitChild? row27034Orientation.signs box27034_9_gram81_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram81_left := by decide +kernel

private def box27034_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram81_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram81_right : Option (Grid 12) := box27034_9_gram81_rightRows.map Grid.ofRows
private theorem box27034_9_gram81_right_eq : splitChild? row27034Orientation.signs box27034_9_gram81_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram81_right := by decide +kernel

private def box27034_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram81_left.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_9_gram82_run0 : Option (Grid 12) := box27034_9_gram82_run0Rows.map Grid.ofRows
private theorem box27034_9_gram82_run0_eq : (box27034_9_gram81_left.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_9_gram82_run0 := by decide +kernel

private theorem box27034_9_gram82_run : box27034_9_gram81_left.bind (run row27034Orientation.signs 2 0x61436340) = box27034_9_gram82_run0 :=
  box27034_9_gram82_run0_eq

private def box27034_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram82_run0 0 0 0 6 (56587267634063) false).map Grid.toRows)
private def box27034_9_gram82_left : Option (Grid 12) := box27034_9_gram82_leftRows.map Grid.ofRows
private theorem box27034_9_gram82_left_eq : splitChild? row27034Orientation.signs box27034_9_gram82_run0 0 0 0 6 (56587267634063) false = box27034_9_gram82_left := by decide +kernel

private def box27034_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram82_run0 0 0 0 6 (56587267634063) true).map Grid.toRows)
private def box27034_9_gram82_right : Option (Grid 12) := box27034_9_gram82_rightRows.map Grid.ofRows
private theorem box27034_9_gram82_right_eq : splitChild? row27034Orientation.signs box27034_9_gram82_run0 0 0 0 6 (56587267634063) true = box27034_9_gram82_right := by decide +kernel

private def box27034_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram82_left.bind (run row27034Orientation.signs 28 0x9276926476426432423121402130632032104296923121402130321042969364923142312130632032109143213032109364216063406140))).map Grid.toRows)
private def box27034_9_gram83_run0 : Option (Grid 12) := box27034_9_gram83_run0Rows.map Grid.ofRows
private theorem box27034_9_gram83_run0_eq : (box27034_9_gram82_left.bind (run row27034Orientation.signs 28 0x9276926476426432423121402130632032104296923121402130321042969364923142312130632032109143213032109364216063406140)) = box27034_9_gram83_run0 := by decide +kernel

private theorem box27034_9_gram83_run : box27034_9_gram82_left.bind (run row27034Orientation.signs 28 0x9276926476426432423121402130632032104296923121402130321042969364923142312130632032109143213032109364216063406140) = box27034_9_gram83_run0 :=
  box27034_9_gram83_run0_eq

def box27034_9_gram83 : Tree 12 := .close 28 0x9276926476426432423121402130632032104296923121402130321042969364923142312130632032109143213032109364216063406140
private theorem box27034_9_gram83_checked : box27034_9_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram83_run (by decide +kernel)

private def box27034_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram82_right.bind (run row27034Orientation.signs 9 0x213032102130321021303210426021606140))).map Grid.toRows)
private def box27034_9_gram84_run0 : Option (Grid 12) := box27034_9_gram84_run0Rows.map Grid.ofRows
private theorem box27034_9_gram84_run0_eq : (box27034_9_gram82_right.bind (run row27034Orientation.signs 9 0x213032102130321021303210426021606140)) = box27034_9_gram84_run0 := by decide +kernel

private theorem box27034_9_gram84_run : box27034_9_gram82_right.bind (run row27034Orientation.signs 9 0x213032102130321021303210426021606140) = box27034_9_gram84_run0 :=
  box27034_9_gram84_run0_eq

private def box27034_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram84_run0 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram84_left : Option (Grid 12) := box27034_9_gram84_leftRows.map Grid.ofRows
private theorem box27034_9_gram84_left_eq : splitChild? row27034Orientation.signs box27034_9_gram84_run0 0 0 0 11 (-50988409712528) false = box27034_9_gram84_left := by decide +kernel

private def box27034_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram84_run0 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram84_right : Option (Grid 12) := box27034_9_gram84_rightRows.map Grid.ofRows
private theorem box27034_9_gram84_right_eq : splitChild? row27034Orientation.signs box27034_9_gram84_run0 0 0 0 11 (-50988409712528) true = box27034_9_gram84_right := by decide +kernel

private def box27034_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram84_left.bind (run row27034Orientation.signs 32 0x92b64296b964b483b34092b6b483b340b483b340b964b483b340b483b340b483b340b483b340b483b340b483b340b483b340b483b320321042b021b0b460b260))).map Grid.toRows)
private def box27034_9_gram85_run0 : Option (Grid 12) := box27034_9_gram85_run0Rows.map Grid.ofRows
private theorem box27034_9_gram85_run0_eq : (box27034_9_gram84_left.bind (run row27034Orientation.signs 32 0x92b64296b964b483b34092b6b483b340b483b340b964b483b340b483b340b483b340b483b340b483b340b483b340b483b340b483b320321042b021b0b460b260)) = box27034_9_gram85_run0 := by decide +kernel

private theorem box27034_9_gram85_run : box27034_9_gram84_left.bind (run row27034Orientation.signs 32 0x92b64296b964b483b34092b6b483b340b483b340b964b483b340b483b340b483b340b483b340b483b340b483b340b483b340b483b320321042b021b0b460b260) = box27034_9_gram85_run0 :=
  box27034_9_gram85_run0_eq

private def box27034_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram85_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram85_left : Option (Grid 12) := box27034_9_gram85_leftRows.map Grid.ofRows
private theorem box27034_9_gram85_left_eq : splitChild? row27034Orientation.signs box27034_9_gram85_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram85_left := by decide +kernel

private def box27034_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram85_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram85_right : Option (Grid 12) := box27034_9_gram85_rightRows.map Grid.ofRows
private theorem box27034_9_gram85_right_eq : splitChild? row27034Orientation.signs box27034_9_gram85_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram85_right := by decide +kernel

private def box27034_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram85_left.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_9_gram86_run0 : Option (Grid 12) := box27034_9_gram86_run0Rows.map Grid.ofRows
private theorem box27034_9_gram86_run0_eq : (box27034_9_gram85_left.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_9_gram86_run0 := by decide +kernel

private theorem box27034_9_gram86_run : box27034_9_gram85_left.bind (run row27034Orientation.signs 2 0x64204296) = box27034_9_gram86_run0 :=
  box27034_9_gram86_run0_eq

def box27034_9_gram86 : Tree 12 := .close 2 0x64204296
private theorem box27034_9_gram86_checked : box27034_9_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram86_run (by decide +kernel)

private def box27034_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram85_right.bind (run row27034Orientation.signs 7 0x429692b4b964b483b4604260b340))).map Grid.toRows)
private def box27034_9_gram87_run0 : Option (Grid 12) := box27034_9_gram87_run0Rows.map Grid.ofRows
private theorem box27034_9_gram87_run0_eq : (box27034_9_gram85_right.bind (run row27034Orientation.signs 7 0x429692b4b964b483b4604260b340)) = box27034_9_gram87_run0 := by decide +kernel

private theorem box27034_9_gram87_run : box27034_9_gram85_right.bind (run row27034Orientation.signs 7 0x429692b4b964b483b4604260b340) = box27034_9_gram87_run0 :=
  box27034_9_gram87_run0_eq

def box27034_9_gram87 : Tree 12 := .close 7 0x429692b4b964b483b4604260b340
private theorem box27034_9_gram87_checked : box27034_9_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram87_run (by decide +kernel)

def box27034_9_gram85 : Tree 12 := .split 32 0x92b64296b964b483b34092b6b483b340b483b340b964b483b340b483b340b483b340b483b340b483b340b483b340b483b340b483b320321042b021b0b460b260 4 6 (-92379220116637) box27034_9_gram86 box27034_9_gram87
private theorem box27034_9_gram85_checked : box27034_9_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram85_run box27034_9_gram85_left_eq box27034_9_gram85_right_eq box27034_9_gram86_checked box27034_9_gram87_checked

private def box27034_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram84_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_9_gram88_run0 : Option (Grid 12) := box27034_9_gram88_run0Rows.map Grid.ofRows
private theorem box27034_9_gram88_run0_eq : (box27034_9_gram84_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_9_gram88_run0 := by decide +kernel

private theorem box27034_9_gram88_run : box27034_9_gram84_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_9_gram88_run0 :=
  box27034_9_gram88_run0_eq

private def box27034_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram88_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram88_left : Option (Grid 12) := box27034_9_gram88_leftRows.map Grid.ofRows
private theorem box27034_9_gram88_left_eq : splitChild? row27034Orientation.signs box27034_9_gram88_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram88_left := by decide +kernel

private def box27034_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram88_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram88_right : Option (Grid 12) := box27034_9_gram88_rightRows.map Grid.ofRows
private theorem box27034_9_gram88_right_eq : splitChild? row27034Orientation.signs box27034_9_gram88_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram88_right := by decide +kernel

private def box27034_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram88_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_9_gram89_run0 : Option (Grid 12) := box27034_9_gram89_run0Rows.map Grid.ofRows
private theorem box27034_9_gram89_run0_eq : (box27034_9_gram88_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_9_gram89_run0 := by decide +kernel

private theorem box27034_9_gram89_run : box27034_9_gram88_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_9_gram89_run0 :=
  box27034_9_gram89_run0_eq

def box27034_9_gram89 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_9_gram89_checked : box27034_9_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram89_run (by decide +kernel)

private def box27034_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram88_right.bind (run row27034Orientation.signs 14 0x906490b390626042b34092b690b64296b96493649264b46042606340))).map Grid.toRows)
private def box27034_9_gram90_run0 : Option (Grid 12) := box27034_9_gram90_run0Rows.map Grid.ofRows
private theorem box27034_9_gram90_run0_eq : (box27034_9_gram88_right.bind (run row27034Orientation.signs 14 0x906490b390626042b34092b690b64296b96493649264b46042606340)) = box27034_9_gram90_run0 := by decide +kernel

private theorem box27034_9_gram90_run : box27034_9_gram88_right.bind (run row27034Orientation.signs 14 0x906490b390626042b34092b690b64296b96493649264b46042606340) = box27034_9_gram90_run0 :=
  box27034_9_gram90_run0_eq

def box27034_9_gram90 : Tree 12 := .close 14 0x906490b390626042b34092b690b64296b96493649264b46042606340
private theorem box27034_9_gram90_checked : box27034_9_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram90_run (by decide +kernel)

def box27034_9_gram88 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-92379220116637) box27034_9_gram89 box27034_9_gram90
private theorem box27034_9_gram88_checked : box27034_9_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram88_run box27034_9_gram88_left_eq box27034_9_gram88_right_eq box27034_9_gram89_checked box27034_9_gram90_checked

def box27034_9_gram84 : Tree 12 := .split 9 0x213032102130321021303210426021606140 0 11 (-50988409712528) box27034_9_gram85 box27034_9_gram88
private theorem box27034_9_gram84_checked : box27034_9_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram84_run box27034_9_gram84_left_eq box27034_9_gram84_right_eq box27034_9_gram85_checked box27034_9_gram88_checked

def box27034_9_gram82 : Tree 12 := .split 2 0x61436340 0 6 (56587267634063) box27034_9_gram83 box27034_9_gram84
private theorem box27034_9_gram82_checked : box27034_9_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram82_run box27034_9_gram82_left_eq box27034_9_gram82_right_eq box27034_9_gram83_checked box27034_9_gram84_checked

private def box27034_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram81_right.bind (run row27034Orientation.signs 17 0x90312130321093419143934191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_9_gram91_run0 : Option (Grid 12) := box27034_9_gram91_run0Rows.map Grid.ofRows
private theorem box27034_9_gram91_run0_eq : (box27034_9_gram81_right.bind (run row27034Orientation.signs 17 0x90312130321093419143934191439341904191439341914321606140936461436340)) = box27034_9_gram91_run0 := by decide +kernel

private theorem box27034_9_gram91_run : box27034_9_gram81_right.bind (run row27034Orientation.signs 17 0x90312130321093419143934191439341904191439341914321606140936461436340) = box27034_9_gram91_run0 :=
  box27034_9_gram91_run0_eq

private def box27034_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram91_run0 0 0 0 6 (56587267634063) false).map Grid.toRows)
private def box27034_9_gram91_left : Option (Grid 12) := box27034_9_gram91_leftRows.map Grid.ofRows
private theorem box27034_9_gram91_left_eq : splitChild? row27034Orientation.signs box27034_9_gram91_run0 0 0 0 6 (56587267634063) false = box27034_9_gram91_left := by decide +kernel

private def box27034_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram91_run0 0 0 0 6 (56587267634063) true).map Grid.toRows)
private def box27034_9_gram91_right : Option (Grid 12) := box27034_9_gram91_rightRows.map Grid.ofRows
private theorem box27034_9_gram91_right_eq : splitChild? row27034Orientation.signs box27034_9_gram91_run0 0 0 0 6 (56587267634063) true = box27034_9_gram91_right := by decide +kernel

private def box27034_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram91_left.bind (run row27034Orientation.signs 5 0x31949162923121606120))).map Grid.toRows)
private def box27034_9_gram92_run0 : Option (Grid 12) := box27034_9_gram92_run0Rows.map Grid.ofRows
private theorem box27034_9_gram92_run0_eq : (box27034_9_gram91_left.bind (run row27034Orientation.signs 5 0x31949162923121606120)) = box27034_9_gram92_run0 := by decide +kernel

private theorem box27034_9_gram92_run : box27034_9_gram91_left.bind (run row27034Orientation.signs 5 0x31949162923121606120) = box27034_9_gram92_run0 :=
  box27034_9_gram92_run0_eq

def box27034_9_gram92 : Tree 12 := .close 5 0x31949162923121606120
private theorem box27034_9_gram92_checked : box27034_9_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram92_run (by decide +kernel)

private def box27034_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram91_right.bind (run row27034Orientation.signs 8 0x93419340914090439062923121606140))).map Grid.toRows)
private def box27034_9_gram93_run0 : Option (Grid 12) := box27034_9_gram93_run0Rows.map Grid.ofRows
private theorem box27034_9_gram93_run0_eq : (box27034_9_gram91_right.bind (run row27034Orientation.signs 8 0x93419340914090439062923121606140)) = box27034_9_gram93_run0 := by decide +kernel

private theorem box27034_9_gram93_run : box27034_9_gram91_right.bind (run row27034Orientation.signs 8 0x93419340914090439062923121606140) = box27034_9_gram93_run0 :=
  box27034_9_gram93_run0_eq

def box27034_9_gram93 : Tree 12 := .close 8 0x93419340914090439062923121606140
private theorem box27034_9_gram93_checked : box27034_9_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram91_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram93_run (by decide +kernel)

def box27034_9_gram91 : Tree 12 := .split 17 0x90312130321093419143934191439341904191439341914321606140936461436340 0 6 (56587267634063) box27034_9_gram92 box27034_9_gram93
private theorem box27034_9_gram91_checked : box27034_9_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram91_run box27034_9_gram91_left_eq box27034_9_gram91_right_eq box27034_9_gram92_checked box27034_9_gram93_checked

def box27034_9_gram81 : Tree 12 := .split 9 0x213032102130632032102130321021b0b410 4 6 (-69358615698396) box27034_9_gram82 box27034_9_gram91
private theorem box27034_9_gram81_checked : box27034_9_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram81_run box27034_9_gram81_left_eq box27034_9_gram81_right_eq box27034_9_gram82_checked box27034_9_gram91_checked

private def box27034_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram80_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410))).map Grid.toRows)
private def box27034_9_gram94_run0 : Option (Grid 12) := box27034_9_gram94_run0Rows.map Grid.ofRows
private theorem box27034_9_gram94_run0_eq : (box27034_9_gram80_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410)) = box27034_9_gram94_run0 := by decide +kernel

private theorem box27034_9_gram94_run : box27034_9_gram80_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410) = box27034_9_gram94_run0 :=
  box27034_9_gram94_run0_eq

private def box27034_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram94_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram94_left : Option (Grid 12) := box27034_9_gram94_leftRows.map Grid.ofRows
private theorem box27034_9_gram94_left_eq : splitChild? row27034Orientation.signs box27034_9_gram94_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram94_left := by decide +kernel

private def box27034_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram94_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram94_right : Option (Grid 12) := box27034_9_gram94_rightRows.map Grid.ofRows
private theorem box27034_9_gram94_right_eq : splitChild? row27034Orientation.signs box27034_9_gram94_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram94_right := by decide +kernel

private def box27034_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram94_left.bind (run row27034Orientation.signs 32 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4b9645261504165b054b0b450504154b052b0b450504154b0b450504154b054606140423021303210614365b0631050b161b021b0b140b49642b0b46063406140))).map Grid.toRows)
private def box27034_9_gram95_run0 : Option (Grid 12) := box27034_9_gram95_run0Rows.map Grid.ofRows
private theorem box27034_9_gram95_run0_eq : (box27034_9_gram94_left.bind (run row27034Orientation.signs 32 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4b9645261504165b054b0b450504154b052b0b450504154b0b450504154b054606140423021303210614365b0631050b161b021b0b140b49642b0b46063406140)) = box27034_9_gram95_run0 := by decide +kernel

private def box27034_9_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram95_run0.bind (run row27034Orientation.signs 14 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4))).map Grid.toRows)
private def box27034_9_gram95_run32 : Option (Grid 12) := box27034_9_gram95_run32Rows.map Grid.ofRows
private theorem box27034_9_gram95_run32_eq : (box27034_9_gram95_run0.bind (run row27034Orientation.signs 14 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4)) = box27034_9_gram95_run32 := by decide +kernel

private theorem box27034_9_gram95_run : box27034_9_gram94_left.bind (run row27034Orientation.signs 46 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4b9645261504165b054b0b450504154b052b0b450504154b0b450504154b054606140423021303210614365b0631050b161b021b0b140b49642b0b46063406140) = box27034_9_gram95_run32 :=
  run_from_eq row27034Orientation.signs 32 14 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4b9645261504165b054b0b450504154b052b0b450504154b0b450504154b054606140423021303210614365b0631050b161b021b0b140b49642b0b46063406140 box27034_9_gram95_run0_eq (box27034_9_gram95_run32_eq)

def box27034_9_gram95 : Tree 12 := .close 46 0x6094906292b690b460b4b964b264423164b0b260b450325090b660b4b9645261504165b054b0b450504154b052b0b450504154b0b450504154b054606140423021303210614365b0631050b161b021b0b140b49642b0b46063406140
private theorem box27034_9_gram95_checked : box27034_9_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram95_run (by decide +kernel)

private def box27034_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram94_right.bind (run row27034Orientation.signs 16 0xb05450b3b053b4515341504154b0b130504154606540b3405041b46054606540))).map Grid.toRows)
private def box27034_9_gram96_run0 : Option (Grid 12) := box27034_9_gram96_run0Rows.map Grid.ofRows
private theorem box27034_9_gram96_run0_eq : (box27034_9_gram94_right.bind (run row27034Orientation.signs 16 0xb05450b3b053b4515341504154b0b130504154606540b3405041b46054606540)) = box27034_9_gram96_run0 := by decide +kernel

private theorem box27034_9_gram96_run : box27034_9_gram94_right.bind (run row27034Orientation.signs 16 0xb05450b3b053b4515341504154b0b130504154606540b3405041b46054606540) = box27034_9_gram96_run0 :=
  box27034_9_gram96_run0_eq

def box27034_9_gram96 : Tree 12 := .close 16 0xb05450b3b053b4515341504154b0b130504154606540b3405041b46054606540
private theorem box27034_9_gram96_checked : box27034_9_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram96_run (by decide +kernel)

def box27034_9_gram94 : Tree 12 := .split 5 0x65b050b1b430b130b410 4 6 (-69358615698396) box27034_9_gram95 box27034_9_gram96
private theorem box27034_9_gram94_checked : box27034_9_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram94_run box27034_9_gram94_left_eq box27034_9_gram94_right_eq box27034_9_gram95_checked box27034_9_gram96_checked

def box27034_9_gram80 : Tree 12 := .split 0 0x0 0 11 (-27491077719767) box27034_9_gram81 box27034_9_gram94
private theorem box27034_9_gram80_checked : box27034_9_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram80_run box27034_9_gram80_left_eq box27034_9_gram80_right_eq box27034_9_gram81_checked box27034_9_gram94_checked

private theorem box27034_9_gram97_run : box27034_9_gram79_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram79_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram79_right

private def box27034_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram79_right 0 0 0 11 (-27491077719767) false).map Grid.toRows)
private def box27034_9_gram97_left : Option (Grid 12) := box27034_9_gram97_leftRows.map Grid.ofRows
private theorem box27034_9_gram97_left_eq : splitChild? row27034Orientation.signs box27034_9_gram79_right 0 0 0 11 (-27491077719767) false = box27034_9_gram97_left := by decide +kernel

private def box27034_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram79_right 0 0 0 11 (-27491077719767) true).map Grid.toRows)
private def box27034_9_gram97_right : Option (Grid 12) := box27034_9_gram97_rightRows.map Grid.ofRows
private theorem box27034_9_gram97_right_eq : splitChild? row27034Orientation.signs box27034_9_gram79_right 0 0 0 11 (-27491077719767) true = box27034_9_gram97_right := by decide +kernel

private def box27034_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram97_left.bind (run row27034Orientation.signs 13 0x60b24231b26042306310321060b2b2602130321060b261b021b0))).map Grid.toRows)
private def box27034_9_gram98_run0 : Option (Grid 12) := box27034_9_gram98_run0Rows.map Grid.ofRows
private theorem box27034_9_gram98_run0_eq : (box27034_9_gram97_left.bind (run row27034Orientation.signs 13 0x60b24231b26042306310321060b2b2602130321060b261b021b0)) = box27034_9_gram98_run0 := by decide +kernel

private theorem box27034_9_gram98_run : box27034_9_gram97_left.bind (run row27034Orientation.signs 13 0x60b24231b26042306310321060b2b2602130321060b261b021b0) = box27034_9_gram98_run0 :=
  box27034_9_gram98_run0_eq

private def box27034_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram98_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram98_left : Option (Grid 12) := box27034_9_gram98_leftRows.map Grid.ofRows
private theorem box27034_9_gram98_left_eq : splitChild? row27034Orientation.signs box27034_9_gram98_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram98_left := by decide +kernel

private def box27034_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram98_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram98_right : Option (Grid 12) := box27034_9_gram98_rightRows.map Grid.ofRows
private theorem box27034_9_gram98_right_eq : splitChild? row27034Orientation.signs box27034_9_gram98_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram98_right := by decide +kernel

private theorem box27034_9_gram99_run : box27034_9_gram98_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram98_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram98_left

private def box27034_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram98_left 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram99_left : Option (Grid 12) := box27034_9_gram99_leftRows.map Grid.ofRows
private theorem box27034_9_gram99_left_eq : splitChild? row27034Orientation.signs box27034_9_gram98_left 0 0 0 11 (-50988409712528) false = box27034_9_gram99_left := by decide +kernel

private def box27034_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram98_left 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram99_right : Option (Grid 12) := box27034_9_gram99_rightRows.map Grid.ofRows
private theorem box27034_9_gram99_right_eq : splitChild? row27034Orientation.signs box27034_9_gram98_left 0 0 0 11 (-50988409712528) true = box27034_9_gram99_right := by decide +kernel

private def box27034_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram99_left.bind (run row27034Orientation.signs 32 0x42969264426064204296642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b410b210))).map Grid.toRows)
private def box27034_9_gram100_run0 : Option (Grid 12) := box27034_9_gram100_run0Rows.map Grid.ofRows
private theorem box27034_9_gram100_run0_eq : (box27034_9_gram99_left.bind (run row27034Orientation.signs 32 0x42969264426064204296642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b410b210)) = box27034_9_gram100_run0 := by decide +kernel

private def box27034_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram100_run0.bind (run row27034Orientation.signs 11 0x42969264426064204296642092b64296b964b483b260))).map Grid.toRows)
private def box27034_9_gram100_run32 : Option (Grid 12) := box27034_9_gram100_run32Rows.map Grid.ofRows
private theorem box27034_9_gram100_run32_eq : (box27034_9_gram100_run0.bind (run row27034Orientation.signs 11 0x42969264426064204296642092b64296b964b483b260)) = box27034_9_gram100_run32 := by decide +kernel

private theorem box27034_9_gram100_run : box27034_9_gram99_left.bind (run row27034Orientation.signs 43 0x42969264426064204296642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b410b210) = box27034_9_gram100_run32 :=
  run_from_eq row27034Orientation.signs 32 11 0x42969264426064204296642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b410b210 box27034_9_gram100_run0_eq (box27034_9_gram100_run32_eq)

def box27034_9_gram100 : Tree 12 := .close 43 0x42969264426064204296642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b410b210
private theorem box27034_9_gram100_checked : box27034_9_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram100_run (by decide +kernel)

private def box27034_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram99_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410))).map Grid.toRows)
private def box27034_9_gram101_run0 : Option (Grid 12) := box27034_9_gram101_run0Rows.map Grid.ofRows
private theorem box27034_9_gram101_run0_eq : (box27034_9_gram99_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410)) = box27034_9_gram101_run0 := by decide +kernel

private theorem box27034_9_gram101_run : box27034_9_gram99_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410) = box27034_9_gram101_run0 :=
  box27034_9_gram101_run0_eq

private def box27034_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram101_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram101_left : Option (Grid 12) := box27034_9_gram101_leftRows.map Grid.ofRows
private theorem box27034_9_gram101_left_eq : splitChild? row27034Orientation.signs box27034_9_gram101_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram101_left := by decide +kernel

private def box27034_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram101_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram101_right : Option (Grid 12) := box27034_9_gram101_rightRows.map Grid.ofRows
private theorem box27034_9_gram101_right_eq : splitChild? row27034Orientation.signs box27034_9_gram101_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram101_right := by decide +kernel

private def box27034_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram101_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_9_gram102_run0 : Option (Grid 12) := box27034_9_gram102_run0Rows.map Grid.ofRows
private theorem box27034_9_gram102_run0_eq : (box27034_9_gram101_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_9_gram102_run0 := by decide +kernel

private theorem box27034_9_gram102_run : box27034_9_gram101_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_9_gram102_run0 :=
  box27034_9_gram102_run0_eq

def box27034_9_gram102 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_9_gram102_checked : box27034_9_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram101_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram102_run (by decide +kernel)

private def box27034_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram101_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_9_gram103_run0 : Option (Grid 12) := box27034_9_gram103_run0Rows.map Grid.ofRows
private theorem box27034_9_gram103_run0_eq : (box27034_9_gram101_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_9_gram103_run0 := by decide +kernel

private theorem box27034_9_gram103_run : box27034_9_gram101_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_9_gram103_run0 :=
  box27034_9_gram103_run0_eq

def box27034_9_gram103 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_9_gram103_checked : box27034_9_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram101_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram103_run (by decide +kernel)

def box27034_9_gram101 : Tree 12 := .split 4 0xb26060b2b260b410 4 6 (-92379220116637) box27034_9_gram102 box27034_9_gram103
private theorem box27034_9_gram101_checked : box27034_9_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram99_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram101_run box27034_9_gram101_left_eq box27034_9_gram101_right_eq box27034_9_gram102_checked box27034_9_gram103_checked

def box27034_9_gram99 : Tree 12 := .split 0 0x0 0 11 (-50988409712528) box27034_9_gram100 box27034_9_gram101
private theorem box27034_9_gram99_checked : box27034_9_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram99_run box27034_9_gram99_left_eq box27034_9_gram99_right_eq box27034_9_gram100_checked box27034_9_gram101_checked

private theorem box27034_9_gram104_run : box27034_9_gram98_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram98_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram98_right

private def box27034_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram98_right 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram104_left : Option (Grid 12) := box27034_9_gram104_leftRows.map Grid.ofRows
private theorem box27034_9_gram104_left_eq : splitChild? row27034Orientation.signs box27034_9_gram98_right 0 0 0 11 (-50988409712528) false = box27034_9_gram104_left := by decide +kernel

private def box27034_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram98_right 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram104_right : Option (Grid 12) := box27034_9_gram104_rightRows.map Grid.ofRows
private theorem box27034_9_gram104_right_eq : splitChild? row27034Orientation.signs box27034_9_gram98_right 0 0 0 11 (-50988409712528) true = box27034_9_gram104_right := by decide +kernel

private def box27034_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram104_left.bind (run row27034Orientation.signs 8 0x60b2b2602160614060b2b26060b2b260))).map Grid.toRows)
private def box27034_9_gram105_run0 : Option (Grid 12) := box27034_9_gram105_run0Rows.map Grid.ofRows
private theorem box27034_9_gram105_run0_eq : (box27034_9_gram104_left.bind (run row27034Orientation.signs 8 0x60b2b2602160614060b2b26060b2b260)) = box27034_9_gram105_run0 := by decide +kernel

private theorem box27034_9_gram105_run : box27034_9_gram104_left.bind (run row27034Orientation.signs 8 0x60b2b2602160614060b2b26060b2b260) = box27034_9_gram105_run0 :=
  box27034_9_gram105_run0_eq

private def box27034_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram105_run0 0 0 4 6 (-46338011280155) false).map Grid.toRows)
private def box27034_9_gram105_left : Option (Grid 12) := box27034_9_gram105_leftRows.map Grid.ofRows
private theorem box27034_9_gram105_left_eq : splitChild? row27034Orientation.signs box27034_9_gram105_run0 0 0 4 6 (-46338011280155) false = box27034_9_gram105_left := by decide +kernel

private def box27034_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram105_run0 0 0 4 6 (-46338011280155) true).map Grid.toRows)
private def box27034_9_gram105_right : Option (Grid 12) := box27034_9_gram105_rightRows.map Grid.ofRows
private theorem box27034_9_gram105_right_eq : splitChild? row27034Orientation.signs box27034_9_gram105_run0 0 0 4 6 (-46338011280155) true = box27034_9_gram105_right := by decide +kernel

private def box27034_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram105_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_9_gram106_run0 : Option (Grid 12) := box27034_9_gram106_run0Rows.map Grid.ofRows
private theorem box27034_9_gram106_run0_eq : (box27034_9_gram105_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_9_gram106_run0 := by decide +kernel

private theorem box27034_9_gram106_run : box27034_9_gram105_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_9_gram106_run0 :=
  box27034_9_gram106_run0_eq

def box27034_9_gram106 : Tree 12 := .close 3 0x429692644260
private theorem box27034_9_gram106_checked : box27034_9_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram106_run (by decide +kernel)

private def box27034_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram105_right.bind (run row27034Orientation.signs 10 0x3194936263403210926442602160614021303210))).map Grid.toRows)
private def box27034_9_gram107_run0 : Option (Grid 12) := box27034_9_gram107_run0Rows.map Grid.ofRows
private theorem box27034_9_gram107_run0_eq : (box27034_9_gram105_right.bind (run row27034Orientation.signs 10 0x3194936263403210926442602160614021303210)) = box27034_9_gram107_run0 := by decide +kernel

private theorem box27034_9_gram107_run : box27034_9_gram105_right.bind (run row27034Orientation.signs 10 0x3194936263403210926442602160614021303210) = box27034_9_gram107_run0 :=
  box27034_9_gram107_run0_eq

def box27034_9_gram107 : Tree 12 := .close 10 0x3194936263403210926442602160614021303210
private theorem box27034_9_gram107_checked : box27034_9_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram107_run (by decide +kernel)

def box27034_9_gram105 : Tree 12 := .split 8 0x60b2b2602160614060b2b26060b2b260 4 6 (-46338011280155) box27034_9_gram106 box27034_9_gram107
private theorem box27034_9_gram105_checked : box27034_9_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram105_run box27034_9_gram105_left_eq box27034_9_gram105_right_eq box27034_9_gram106_checked box27034_9_gram107_checked

private def box27034_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram104_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260))).map Grid.toRows)
private def box27034_9_gram108_run0 : Option (Grid 12) := box27034_9_gram108_run0Rows.map Grid.ofRows
private theorem box27034_9_gram108_run0_eq : (box27034_9_gram104_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260)) = box27034_9_gram108_run0 := by decide +kernel

private theorem box27034_9_gram108_run : box27034_9_gram104_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260) = box27034_9_gram108_run0 :=
  box27034_9_gram108_run0_eq

private def box27034_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram108_run0 0 0 4 6 (-46338011280155) false).map Grid.toRows)
private def box27034_9_gram108_left : Option (Grid 12) := box27034_9_gram108_leftRows.map Grid.ofRows
private theorem box27034_9_gram108_left_eq : splitChild? row27034Orientation.signs box27034_9_gram108_run0 0 0 4 6 (-46338011280155) false = box27034_9_gram108_left := by decide +kernel

private def box27034_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram108_run0 0 0 4 6 (-46338011280155) true).map Grid.toRows)
private def box27034_9_gram108_right : Option (Grid 12) := box27034_9_gram108_rightRows.map Grid.ofRows
private theorem box27034_9_gram108_right_eq : splitChild? row27034Orientation.signs box27034_9_gram108_run0 0 0 4 6 (-46338011280155) true = box27034_9_gram108_right := by decide +kernel

private def box27034_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram108_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_9_gram109_run0 : Option (Grid 12) := box27034_9_gram109_run0Rows.map Grid.ofRows
private theorem box27034_9_gram109_run0_eq : (box27034_9_gram108_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_9_gram109_run0 := by decide +kernel

private theorem box27034_9_gram109_run : box27034_9_gram108_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_9_gram109_run0 :=
  box27034_9_gram109_run0_eq

def box27034_9_gram109 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_9_gram109_checked : box27034_9_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram108_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram109_run (by decide +kernel)

private def box27034_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram108_right.bind (run row27034Orientation.signs 15 0x913093109143904393419031914390629341936492649164426063406140))).map Grid.toRows)
private def box27034_9_gram110_run0 : Option (Grid 12) := box27034_9_gram110_run0Rows.map Grid.ofRows
private theorem box27034_9_gram110_run0_eq : (box27034_9_gram108_right.bind (run row27034Orientation.signs 15 0x913093109143904393419031914390629341936492649164426063406140)) = box27034_9_gram110_run0 := by decide +kernel

private theorem box27034_9_gram110_run : box27034_9_gram108_right.bind (run row27034Orientation.signs 15 0x913093109143904393419031914390629341936492649164426063406140) = box27034_9_gram110_run0 :=
  box27034_9_gram110_run0_eq

def box27034_9_gram110 : Tree 12 := .close 15 0x913093109143904393419031914390629341936492649164426063406140
private theorem box27034_9_gram110_checked : box27034_9_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram108_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram110_run (by decide +kernel)

def box27034_9_gram108 : Tree 12 := .split 4 0x60b2b26060b2b260 4 6 (-46338011280155) box27034_9_gram109 box27034_9_gram110
private theorem box27034_9_gram108_checked : box27034_9_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram104_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram108_run box27034_9_gram108_left_eq box27034_9_gram108_right_eq box27034_9_gram109_checked box27034_9_gram110_checked

def box27034_9_gram104 : Tree 12 := .split 0 0x0 0 11 (-50988409712528) box27034_9_gram105 box27034_9_gram108
private theorem box27034_9_gram104_checked : box27034_9_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram98_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram104_run box27034_9_gram104_left_eq box27034_9_gram104_right_eq box27034_9_gram105_checked box27034_9_gram108_checked

def box27034_9_gram98 : Tree 12 := .split 13 0x60b24231b26042306310321060b2b2602130321060b261b021b0 4 6 (-69358615698396) box27034_9_gram99 box27034_9_gram104
private theorem box27034_9_gram98_checked : box27034_9_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram97_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram98_run box27034_9_gram98_left_eq box27034_9_gram98_right_eq box27034_9_gram99_checked box27034_9_gram104_checked

private def box27034_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram97_right.bind (run row27034Orientation.signs 4 0x60b261b0b130b410))).map Grid.toRows)
private def box27034_9_gram111_run0 : Option (Grid 12) := box27034_9_gram111_run0Rows.map Grid.ofRows
private theorem box27034_9_gram111_run0_eq : (box27034_9_gram97_right.bind (run row27034Orientation.signs 4 0x60b261b0b130b410)) = box27034_9_gram111_run0 := by decide +kernel

private theorem box27034_9_gram111_run : box27034_9_gram97_right.bind (run row27034Orientation.signs 4 0x60b261b0b130b410) = box27034_9_gram111_run0 :=
  box27034_9_gram111_run0_eq

private def box27034_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram111_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram111_left : Option (Grid 12) := box27034_9_gram111_leftRows.map Grid.ofRows
private theorem box27034_9_gram111_left_eq : splitChild? row27034Orientation.signs box27034_9_gram111_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram111_left := by decide +kernel

private def box27034_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram111_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram111_right : Option (Grid 12) := box27034_9_gram111_rightRows.map Grid.ofRows
private theorem box27034_9_gram111_right_eq : splitChild? row27034Orientation.signs box27034_9_gram111_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram111_right := by decide +kernel

private def box27034_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram111_left.bind (run row27034Orientation.signs 3 0xb49642966140))).map Grid.toRows)
private def box27034_9_gram112_run0 : Option (Grid 12) := box27034_9_gram112_run0Rows.map Grid.ofRows
private theorem box27034_9_gram112_run0_eq : (box27034_9_gram111_left.bind (run row27034Orientation.signs 3 0xb49642966140)) = box27034_9_gram112_run0 := by decide +kernel

private theorem box27034_9_gram112_run : box27034_9_gram111_left.bind (run row27034Orientation.signs 3 0xb49642966140) = box27034_9_gram112_run0 :=
  box27034_9_gram112_run0_eq

private def box27034_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram112_run0 0 0 0 6 (122499535617488) false).map Grid.toRows)
private def box27034_9_gram112_left : Option (Grid 12) := box27034_9_gram112_leftRows.map Grid.ofRows
private theorem box27034_9_gram112_left_eq : splitChild? row27034Orientation.signs box27034_9_gram112_run0 0 0 0 6 (122499535617488) false = box27034_9_gram112_left := by decide +kernel

private def box27034_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram112_run0 0 0 0 6 (122499535617488) true).map Grid.toRows)
private def box27034_9_gram112_right : Option (Grid 12) := box27034_9_gram112_rightRows.map Grid.ofRows
private theorem box27034_9_gram112_right_eq : splitChild? row27034Orientation.signs box27034_9_gram112_run0 0 0 0 6 (122499535617488) true = box27034_9_gram112_right := by decide +kernel

private def box27034_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram112_left.bind (run row27034Orientation.signs 4 0x9364b46063406310))).map Grid.toRows)
private def box27034_9_gram113_run0 : Option (Grid 12) := box27034_9_gram113_run0Rows.map Grid.ofRows
private theorem box27034_9_gram113_run0_eq : (box27034_9_gram112_left.bind (run row27034Orientation.signs 4 0x9364b46063406310)) = box27034_9_gram113_run0 := by decide +kernel

private theorem box27034_9_gram113_run : box27034_9_gram112_left.bind (run row27034Orientation.signs 4 0x9364b46063406310) = box27034_9_gram113_run0 :=
  box27034_9_gram113_run0_eq

private def box27034_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram113_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram113_left : Option (Grid 12) := box27034_9_gram113_leftRows.map Grid.ofRows
private theorem box27034_9_gram113_left_eq : splitChild? row27034Orientation.signs box27034_9_gram113_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram113_left := by decide +kernel

private def box27034_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram113_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram113_right : Option (Grid 12) := box27034_9_gram113_rightRows.map Grid.ofRows
private theorem box27034_9_gram113_right_eq : splitChild? row27034Orientation.signs box27034_9_gram113_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram113_right := by decide +kernel

private def box27034_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram113_left.bind (run row27034Orientation.signs 32 0xb094b964906490626042642092b64296b96492b332b0b450b350b964504154b042b0b450504154b0b450504154b0504154b0504154b0504154b0504154b050b1b460b260b340b140))).map Grid.toRows)
private def box27034_9_gram114_run0 : Option (Grid 12) := box27034_9_gram114_run0Rows.map Grid.ofRows
private theorem box27034_9_gram114_run0_eq : (box27034_9_gram113_left.bind (run row27034Orientation.signs 32 0xb094b964906490626042642092b64296b96492b332b0b450b350b964504154b042b0b450504154b0b450504154b0504154b0504154b0504154b0504154b050b1b460b260b340b140)) = box27034_9_gram114_run0 := by decide +kernel

private def box27034_9_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram114_run0.bind (run row27034Orientation.signs 4 0xb094b96490649062))).map Grid.toRows)
private def box27034_9_gram114_run32 : Option (Grid 12) := box27034_9_gram114_run32Rows.map Grid.ofRows
private theorem box27034_9_gram114_run32_eq : (box27034_9_gram114_run0.bind (run row27034Orientation.signs 4 0xb094b96490649062)) = box27034_9_gram114_run32 := by decide +kernel

private theorem box27034_9_gram114_run : box27034_9_gram113_left.bind (run row27034Orientation.signs 36 0xb094b964906490626042642092b64296b96492b332b0b450b350b964504154b042b0b450504154b0b450504154b0504154b0504154b0504154b0504154b050b1b460b260b340b140) = box27034_9_gram114_run32 :=
  run_from_eq row27034Orientation.signs 32 4 0xb094b964906490626042642092b64296b96492b332b0b450b350b964504154b042b0b450504154b0b450504154b0504154b0504154b0504154b0504154b050b1b460b260b340b140 box27034_9_gram114_run0_eq (box27034_9_gram114_run32_eq)

def box27034_9_gram114 : Tree 12 := .close 36 0xb094b964906490626042642092b64296b96492b332b0b450b350b964504154b042b0b450504154b0b450504154b0504154b0504154b0504154b0504154b050b1b460b260b340b140
private theorem box27034_9_gram114_checked : box27034_9_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram113_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram114_run (by decide +kernel)

private def box27034_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram113_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_9_gram115_run0 : Option (Grid 12) := box27034_9_gram115_run0Rows.map Grid.ofRows
private theorem box27034_9_gram115_run0_eq : (box27034_9_gram113_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340)) = box27034_9_gram115_run0 := by decide +kernel

private theorem box27034_9_gram115_run : box27034_9_gram113_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340) = box27034_9_gram115_run0 :=
  box27034_9_gram115_run0_eq

def box27034_9_gram115 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b260b340
private theorem box27034_9_gram115_checked : box27034_9_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram113_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram115_run (by decide +kernel)

def box27034_9_gram113 : Tree 12 := .split 4 0x9364b46063406310 0 11 (-3993745727006) box27034_9_gram114 box27034_9_gram115
private theorem box27034_9_gram113_checked : box27034_9_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram113_run box27034_9_gram113_left_eq box27034_9_gram113_right_eq box27034_9_gram114_checked box27034_9_gram115_checked

private def box27034_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram112_right.bind (run row27034Orientation.signs 11 0x42b04210b26021606140614360b2b2606340631061b0))).map Grid.toRows)
private def box27034_9_gram116_run0 : Option (Grid 12) := box27034_9_gram116_run0Rows.map Grid.ofRows
private theorem box27034_9_gram116_run0_eq : (box27034_9_gram112_right.bind (run row27034Orientation.signs 11 0x42b04210b26021606140614360b2b2606340631061b0)) = box27034_9_gram116_run0 := by decide +kernel

private theorem box27034_9_gram116_run : box27034_9_gram112_right.bind (run row27034Orientation.signs 11 0x42b04210b26021606140614360b2b2606340631061b0) = box27034_9_gram116_run0 :=
  box27034_9_gram116_run0_eq

private def box27034_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram116_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram116_left : Option (Grid 12) := box27034_9_gram116_leftRows.map Grid.ofRows
private theorem box27034_9_gram116_left_eq : splitChild? row27034Orientation.signs box27034_9_gram116_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram116_left := by decide +kernel

private def box27034_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram116_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram116_right : Option (Grid 12) := box27034_9_gram116_rightRows.map Grid.ofRows
private theorem box27034_9_gram116_right_eq : splitChild? row27034Orientation.signs box27034_9_gram116_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram116_right := by decide +kernel

private def box27034_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram116_left.bind (run row27034Orientation.signs 10 0x64204296926442604296926460b2b260426060b2))).map Grid.toRows)
private def box27034_9_gram117_run0 : Option (Grid 12) := box27034_9_gram117_run0Rows.map Grid.ofRows
private theorem box27034_9_gram117_run0_eq : (box27034_9_gram116_left.bind (run row27034Orientation.signs 10 0x64204296926442604296926460b2b260426060b2)) = box27034_9_gram117_run0 := by decide +kernel

private theorem box27034_9_gram117_run : box27034_9_gram116_left.bind (run row27034Orientation.signs 10 0x64204296926442604296926460b2b260426060b2) = box27034_9_gram117_run0 :=
  box27034_9_gram117_run0_eq

def box27034_9_gram117 : Tree 12 := .close 10 0x64204296926442604296926460b2b260426060b2
private theorem box27034_9_gram117_checked : box27034_9_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram116_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram117_run (by decide +kernel)

private def box27034_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram116_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram118_run0 : Option (Grid 12) := box27034_9_gram118_run0Rows.map Grid.ofRows
private theorem box27034_9_gram118_run0_eq : (box27034_9_gram116_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram118_run0 := by decide +kernel

private theorem box27034_9_gram118_run : box27034_9_gram116_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram118_run0 :=
  box27034_9_gram118_run0_eq

private def box27034_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram118_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram118_left : Option (Grid 12) := box27034_9_gram118_leftRows.map Grid.ofRows
private theorem box27034_9_gram118_left_eq : splitChild? row27034Orientation.signs box27034_9_gram118_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram118_left := by decide +kernel

private def box27034_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram118_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram118_right : Option (Grid 12) := box27034_9_gram118_rightRows.map Grid.ofRows
private theorem box27034_9_gram118_right_eq : splitChild? row27034Orientation.signs box27034_9_gram118_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram118_right := by decide +kernel

private def box27034_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram118_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_9_gram119_run0 : Option (Grid 12) := box27034_9_gram119_run0Rows.map Grid.ofRows
private theorem box27034_9_gram119_run0_eq : (box27034_9_gram118_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_9_gram119_run0 := by decide +kernel

private theorem box27034_9_gram119_run : box27034_9_gram118_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_9_gram119_run0 :=
  box27034_9_gram119_run0_eq

def box27034_9_gram119 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_9_gram119_checked : box27034_9_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram118_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram119_run (by decide +kernel)

private def box27034_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram118_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_9_gram120_run0 : Option (Grid 12) := box27034_9_gram120_run0Rows.map Grid.ofRows
private theorem box27034_9_gram120_run0_eq : (box27034_9_gram118_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_9_gram120_run0 := by decide +kernel

private theorem box27034_9_gram120_run : box27034_9_gram118_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_9_gram120_run0 :=
  box27034_9_gram120_run0_eq

def box27034_9_gram120 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_9_gram120_checked : box27034_9_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram118_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram120_run (by decide +kernel)

def box27034_9_gram118 : Tree 12 := .split 1 0xb260 4 6 (-92379220116637) box27034_9_gram119 box27034_9_gram120
private theorem box27034_9_gram118_checked : box27034_9_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram116_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram118_run box27034_9_gram118_left_eq box27034_9_gram118_right_eq box27034_9_gram119_checked box27034_9_gram120_checked

def box27034_9_gram116 : Tree 12 := .split 11 0x42b04210b26021606140614360b2b2606340631061b0 0 11 (-3993745727006) box27034_9_gram117 box27034_9_gram118
private theorem box27034_9_gram116_checked : box27034_9_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram112_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram116_run box27034_9_gram116_left_eq box27034_9_gram116_right_eq box27034_9_gram117_checked box27034_9_gram118_checked

def box27034_9_gram112 : Tree 12 := .split 3 0xb49642966140 0 6 (122499535617488) box27034_9_gram113 box27034_9_gram116
private theorem box27034_9_gram112_checked : box27034_9_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram112_run box27034_9_gram112_left_eq box27034_9_gram112_right_eq box27034_9_gram113_checked box27034_9_gram116_checked

private def box27034_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram111_right.bind (run row27034Orientation.signs 2 0x42969064))).map Grid.toRows)
private def box27034_9_gram121_run0 : Option (Grid 12) := box27034_9_gram121_run0Rows.map Grid.ofRows
private theorem box27034_9_gram121_run0_eq : (box27034_9_gram111_right.bind (run row27034Orientation.signs 2 0x42969064)) = box27034_9_gram121_run0 := by decide +kernel

private theorem box27034_9_gram121_run : box27034_9_gram111_right.bind (run row27034Orientation.signs 2 0x42969064) = box27034_9_gram121_run0 :=
  box27034_9_gram121_run0_eq

private def box27034_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram121_run0 0 0 0 6 (122499535617488) false).map Grid.toRows)
private def box27034_9_gram121_left : Option (Grid 12) := box27034_9_gram121_leftRows.map Grid.ofRows
private theorem box27034_9_gram121_left_eq : splitChild? row27034Orientation.signs box27034_9_gram121_run0 0 0 0 6 (122499535617488) false = box27034_9_gram121_left := by decide +kernel

private def box27034_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram121_run0 0 0 0 6 (122499535617488) true).map Grid.toRows)
private def box27034_9_gram121_right : Option (Grid 12) := box27034_9_gram121_rightRows.map Grid.ofRows
private theorem box27034_9_gram121_right_eq : splitChild? row27034Orientation.signs box27034_9_gram121_run0 0 0 0 6 (122499535617488) true = box27034_9_gram121_right := by decide +kernel

private def box27034_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram121_left.bind (run row27034Orientation.signs 32 0x31949350954095649541504154b0b4506540504154b090625061b45165b0b14092645463506165b0b46042604230b41032105061b16021606140614363406310))).map Grid.toRows)
private def box27034_9_gram122_run0 : Option (Grid 12) := box27034_9_gram122_run0Rows.map Grid.ofRows
private theorem box27034_9_gram122_run0_eq : (box27034_9_gram121_left.bind (run row27034Orientation.signs 32 0x31949350954095649541504154b0b4506540504154b090625061b45165b0b14092645463506165b0b46042604230b41032105061b16021606140614363406310)) = box27034_9_gram122_run0 := by decide +kernel

private theorem box27034_9_gram122_run : box27034_9_gram121_left.bind (run row27034Orientation.signs 32 0x31949350954095649541504154b0b4506540504154b090625061b45165b0b14092645463506165b0b46042604230b41032105061b16021606140614363406310) = box27034_9_gram122_run0 :=
  box27034_9_gram122_run0_eq

def box27034_9_gram122 : Tree 12 := .close 32 0x31949350954095649541504154b0b4506540504154b090625061b45165b0b14092645463506165b0b46042604230b41032105061b16021606140614363406310
private theorem box27034_9_gram122_checked : box27034_9_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram121_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram122_run (by decide +kernel)

private def box27034_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram121_right.bind (run row27034Orientation.signs 8 0x42102160634061406143631061b06340))).map Grid.toRows)
private def box27034_9_gram123_run0 : Option (Grid 12) := box27034_9_gram123_run0Rows.map Grid.ofRows
private theorem box27034_9_gram123_run0_eq : (box27034_9_gram121_right.bind (run row27034Orientation.signs 8 0x42102160634061406143631061b06340)) = box27034_9_gram123_run0 := by decide +kernel

private theorem box27034_9_gram123_run : box27034_9_gram121_right.bind (run row27034Orientation.signs 8 0x42102160634061406143631061b06340) = box27034_9_gram123_run0 :=
  box27034_9_gram123_run0_eq

private def box27034_9_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram123_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram123_left : Option (Grid 12) := box27034_9_gram123_leftRows.map Grid.ofRows
private theorem box27034_9_gram123_left_eq : splitChild? row27034Orientation.signs box27034_9_gram123_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram123_left := by decide +kernel

private def box27034_9_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram123_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram123_right : Option (Grid 12) := box27034_9_gram123_rightRows.map Grid.ofRows
private theorem box27034_9_gram123_right_eq : splitChild? row27034Orientation.signs box27034_9_gram123_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram123_right := by decide +kernel

private def box27034_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram123_left.bind (run row27034Orientation.signs 32 0x913093109143904390629341903191439362934132b0b350b34063409264914360b293629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_9_gram124_run0 : Option (Grid 12) := box27034_9_gram124_run0Rows.map Grid.ofRows
private theorem box27034_9_gram124_run0_eq : (box27034_9_gram123_left.bind (run row27034Orientation.signs 32 0x913093109143904390629341903191439362934132b0b350b34063409264914360b293629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410)) = box27034_9_gram124_run0 := by decide +kernel

private def box27034_9_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram124_run0.bind (run row27034Orientation.signs 9 0x913093109143904390629341903191439362))).map Grid.toRows)
private def box27034_9_gram124_run32 : Option (Grid 12) := box27034_9_gram124_run32Rows.map Grid.ofRows
private theorem box27034_9_gram124_run32_eq : (box27034_9_gram124_run0.bind (run row27034Orientation.signs 9 0x913093109143904390629341903191439362)) = box27034_9_gram124_run32 := by decide +kernel

private theorem box27034_9_gram124_run : box27034_9_gram123_left.bind (run row27034Orientation.signs 41 0x913093109143904390629341903191439362934132b0b350b34063409264914360b293629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410) = box27034_9_gram124_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0x913093109143904390629341903191439362934132b0b350b34063409264914360b293629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410 box27034_9_gram124_run0_eq (box27034_9_gram124_run32_eq)

def box27034_9_gram124 : Tree 12 := .close 41 0x913093109143904390629341903191439362934132b0b350b34063409264914360b293629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410
private theorem box27034_9_gram124_checked : box27034_9_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram123_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram124_run (by decide +kernel)

private def box27034_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram123_right.bind (run row27034Orientation.signs 20 0xb062b2404296926464b042b0b450504154b0b450504154b0b460b410546360b250b1b260b160b430))).map Grid.toRows)
private def box27034_9_gram125_run0 : Option (Grid 12) := box27034_9_gram125_run0Rows.map Grid.ofRows
private theorem box27034_9_gram125_run0_eq : (box27034_9_gram123_right.bind (run row27034Orientation.signs 20 0xb062b2404296926464b042b0b450504154b0b450504154b0b460b410546360b250b1b260b160b430)) = box27034_9_gram125_run0 := by decide +kernel

private theorem box27034_9_gram125_run : box27034_9_gram123_right.bind (run row27034Orientation.signs 20 0xb062b2404296926464b042b0b450504154b0b450504154b0b460b410546360b250b1b260b160b430) = box27034_9_gram125_run0 :=
  box27034_9_gram125_run0_eq

def box27034_9_gram125 : Tree 12 := .close 20 0xb062b2404296926464b042b0b450504154b0b450504154b0b460b410546360b250b1b260b160b430
private theorem box27034_9_gram125_checked : box27034_9_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram123_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram125_run (by decide +kernel)

def box27034_9_gram123 : Tree 12 := .split 8 0x42102160634061406143631061b06340 0 11 (-3993745727006) box27034_9_gram124 box27034_9_gram125
private theorem box27034_9_gram123_checked : box27034_9_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram121_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram123_run box27034_9_gram123_left_eq box27034_9_gram123_right_eq box27034_9_gram124_checked box27034_9_gram125_checked

def box27034_9_gram121 : Tree 12 := .split 2 0x42969064 0 6 (122499535617488) box27034_9_gram122 box27034_9_gram123
private theorem box27034_9_gram121_checked : box27034_9_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram121_run box27034_9_gram121_left_eq box27034_9_gram121_right_eq box27034_9_gram122_checked box27034_9_gram123_checked

def box27034_9_gram111 : Tree 12 := .split 4 0x60b261b0b130b410 4 6 (-69358615698396) box27034_9_gram112 box27034_9_gram121
private theorem box27034_9_gram111_checked : box27034_9_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram111_run box27034_9_gram111_left_eq box27034_9_gram111_right_eq box27034_9_gram112_checked box27034_9_gram121_checked

def box27034_9_gram97 : Tree 12 := .split 0 0x0 0 11 (-27491077719767) box27034_9_gram98 box27034_9_gram111
private theorem box27034_9_gram97_checked : box27034_9_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram79_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram97_run box27034_9_gram97_left_eq box27034_9_gram97_right_eq box27034_9_gram98_checked box27034_9_gram111_checked

def box27034_9_gram79 : Tree 12 := .split 0 0x0 0 6 (89857128406212) box27034_9_gram80 box27034_9_gram97
theorem box27034_9_gram79_checked : box27034_9_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram79_run box27034_9_gram79_left_eq box27034_9_gram79_right_eq box27034_9_gram80_checked box27034_9_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
