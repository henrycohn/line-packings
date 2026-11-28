module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_10_gram81_run : box27034_10_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram5_right

private def box27034_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram5_right 0 0 0 6 (90639174289137) false).map Grid.toRows)
private def box27034_10_gram81_left : Option (Grid 12) := box27034_10_gram81_leftRows.map Grid.ofRows
private theorem box27034_10_gram81_left_eq : splitChild? row27034Orientation.signs box27034_10_gram5_right 0 0 0 6 (90639174289137) false = box27034_10_gram81_left := by decide +kernel

private def box27034_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram5_right 0 0 0 6 (90639174289137) true).map Grid.toRows)
private def box27034_10_gram81_right : Option (Grid 12) := box27034_10_gram81_rightRows.map Grid.ofRows
private theorem box27034_10_gram81_right_eq : splitChild? row27034Orientation.signs box27034_10_gram5_right 0 0 0 6 (90639174289137) true = box27034_10_gram81_right := by decide +kernel

private theorem box27034_10_gram82_run : box27034_10_gram81_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram81_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram81_left

private def box27034_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram81_left 0 0 0 11 (-26599171140224) false).map Grid.toRows)
private def box27034_10_gram82_left : Option (Grid 12) := box27034_10_gram82_leftRows.map Grid.ofRows
private theorem box27034_10_gram82_left_eq : splitChild? row27034Orientation.signs box27034_10_gram81_left 0 0 0 11 (-26599171140224) false = box27034_10_gram82_left := by decide +kernel

private def box27034_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram81_left 0 0 0 11 (-26599171140224) true).map Grid.toRows)
private def box27034_10_gram82_right : Option (Grid 12) := box27034_10_gram82_rightRows.map Grid.ofRows
private theorem box27034_10_gram82_right_eq : splitChild? row27034Orientation.signs box27034_10_gram81_left 0 0 0 11 (-26599171140224) true = box27034_10_gram82_right := by decide +kernel

private def box27034_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram82_left.bind (run row27034Orientation.signs 5 0x63202130321021b0b410))).map Grid.toRows)
private def box27034_10_gram83_run0 : Option (Grid 12) := box27034_10_gram83_run0Rows.map Grid.ofRows
private theorem box27034_10_gram83_run0_eq : (box27034_10_gram82_left.bind (run row27034Orientation.signs 5 0x63202130321021b0b410)) = box27034_10_gram83_run0 := by decide +kernel

private theorem box27034_10_gram83_run : box27034_10_gram82_left.bind (run row27034Orientation.signs 5 0x63202130321021b0b410) = box27034_10_gram83_run0 :=
  box27034_10_gram83_run0_eq

private def box27034_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram83_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram83_left : Option (Grid 12) := box27034_10_gram83_leftRows.map Grid.ofRows
private theorem box27034_10_gram83_left_eq : splitChild? row27034Orientation.signs box27034_10_gram83_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram83_left := by decide +kernel

private def box27034_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram83_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram83_right : Option (Grid 12) := box27034_10_gram83_rightRows.map Grid.ofRows
private theorem box27034_10_gram83_right_eq : splitChild? row27034Orientation.signs box27034_10_gram83_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram83_right := by decide +kernel

private def box27034_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram83_left.bind (run row27034Orientation.signs 4 0x6310614363406140))).map Grid.toRows)
private def box27034_10_gram84_run0 : Option (Grid 12) := box27034_10_gram84_run0Rows.map Grid.ofRows
private theorem box27034_10_gram84_run0_eq : (box27034_10_gram83_left.bind (run row27034Orientation.signs 4 0x6310614363406140)) = box27034_10_gram84_run0 := by decide +kernel

private theorem box27034_10_gram84_run : box27034_10_gram83_left.bind (run row27034Orientation.signs 4 0x6310614363406140) = box27034_10_gram84_run0 :=
  box27034_10_gram84_run0_eq

private def box27034_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram84_run0 0 0 0 6 (57522446576693) false).map Grid.toRows)
private def box27034_10_gram84_left : Option (Grid 12) := box27034_10_gram84_leftRows.map Grid.ofRows
private theorem box27034_10_gram84_left_eq : splitChild? row27034Orientation.signs box27034_10_gram84_run0 0 0 0 6 (57522446576693) false = box27034_10_gram84_left := by decide +kernel

private def box27034_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram84_run0 0 0 0 6 (57522446576693) true).map Grid.toRows)
private def box27034_10_gram84_right : Option (Grid 12) := box27034_10_gram84_rightRows.map Grid.ofRows
private theorem box27034_10_gram84_right_eq : splitChild? row27034Orientation.signs box27034_10_gram84_run0 0 0 0 6 (57522446576693) true = box27034_10_gram84_right := by decide +kernel

private def box27034_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram84_left.bind (run row27034Orientation.signs 28 0x4021214021303210429692312140213032104296936491439231213063203210936421306320321091434231213032109364216063406140))).map Grid.toRows)
private def box27034_10_gram85_run0 : Option (Grid 12) := box27034_10_gram85_run0Rows.map Grid.ofRows
private theorem box27034_10_gram85_run0_eq : (box27034_10_gram84_left.bind (run row27034Orientation.signs 28 0x4021214021303210429692312140213032104296936491439231213063203210936421306320321091434231213032109364216063406140)) = box27034_10_gram85_run0 := by decide +kernel

private theorem box27034_10_gram85_run : box27034_10_gram84_left.bind (run row27034Orientation.signs 28 0x4021214021303210429692312140213032104296936491439231213063203210936421306320321091434231213032109364216063406140) = box27034_10_gram85_run0 :=
  box27034_10_gram85_run0_eq

def box27034_10_gram85 : Tree 12 := .close 28 0x4021214021303210429692312140213032104296936491439231213063203210936421306320321091434231213032109364216063406140
private theorem box27034_10_gram85_checked : box27034_10_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram85_run (by decide +kernel)

private def box27034_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram84_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_10_gram86_run0 : Option (Grid 12) := box27034_10_gram86_run0Rows.map Grid.ofRows
private theorem box27034_10_gram86_run0_eq : (box27034_10_gram84_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_10_gram86_run0 := by decide +kernel

private theorem box27034_10_gram86_run : box27034_10_gram84_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_10_gram86_run0 :=
  box27034_10_gram86_run0_eq

private def box27034_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram86_run0 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram86_left : Option (Grid 12) := box27034_10_gram86_leftRows.map Grid.ofRows
private theorem box27034_10_gram86_left_eq : splitChild? row27034Orientation.signs box27034_10_gram86_run0 0 0 0 11 (-50044256065724) false = box27034_10_gram86_left := by decide +kernel

private def box27034_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram86_run0 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram86_right : Option (Grid 12) := box27034_10_gram86_rightRows.map Grid.ofRows
private theorem box27034_10_gram86_right_eq : splitChild? row27034Orientation.signs box27034_10_gram86_run0 0 0 0 11 (-50044256065724) true = box27034_10_gram86_right := by decide +kernel

private def box27034_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram86_left.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_10_gram87_run0 : Option (Grid 12) := box27034_10_gram87_run0Rows.map Grid.ofRows
private theorem box27034_10_gram87_run0_eq : (box27034_10_gram86_left.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_10_gram87_run0 := by decide +kernel

private theorem box27034_10_gram87_run : box27034_10_gram86_left.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_10_gram87_run0 :=
  box27034_10_gram87_run0_eq

private def box27034_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram87_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram87_left : Option (Grid 12) := box27034_10_gram87_leftRows.map Grid.ofRows
private theorem box27034_10_gram87_left_eq : splitChild? row27034Orientation.signs box27034_10_gram87_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram87_left := by decide +kernel

private def box27034_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram87_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram87_right : Option (Grid 12) := box27034_10_gram87_rightRows.map Grid.ofRows
private theorem box27034_10_gram87_right_eq : splitChild? row27034Orientation.signs box27034_10_gram87_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram87_right := by decide +kernel

private def box27034_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram87_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_10_gram88_run0 : Option (Grid 12) := box27034_10_gram88_run0Rows.map Grid.ofRows
private theorem box27034_10_gram88_run0_eq : (box27034_10_gram87_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_10_gram88_run0 := by decide +kernel

private theorem box27034_10_gram88_run : box27034_10_gram87_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_10_gram88_run0 :=
  box27034_10_gram88_run0_eq

def box27034_10_gram88 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_10_gram88_checked : box27034_10_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram87_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram88_run (by decide +kernel)

private def box27034_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram87_right.bind (run row27034Orientation.signs 22 0x906490b3906260424231b340324021402130321092b690b64296b9649364926442b0b4604260216063406140))).map Grid.toRows)
private def box27034_10_gram89_run0 : Option (Grid 12) := box27034_10_gram89_run0Rows.map Grid.ofRows
private theorem box27034_10_gram89_run0_eq : (box27034_10_gram87_right.bind (run row27034Orientation.signs 22 0x906490b3906260424231b340324021402130321092b690b64296b9649364926442b0b4604260216063406140)) = box27034_10_gram89_run0 := by decide +kernel

private theorem box27034_10_gram89_run : box27034_10_gram87_right.bind (run row27034Orientation.signs 22 0x906490b3906260424231b340324021402130321092b690b64296b9649364926442b0b4604260216063406140) = box27034_10_gram89_run0 :=
  box27034_10_gram89_run0_eq

def box27034_10_gram89 : Tree 12 := .close 22 0x906490b3906260424231b340324021402130321092b690b64296b9649364926442b0b4604260216063406140
private theorem box27034_10_gram89_checked : box27034_10_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram87_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram89_run (by decide +kernel)

def box27034_10_gram87 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-93197953583197) box27034_10_gram88 box27034_10_gram89
private theorem box27034_10_gram87_checked : box27034_10_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram86_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram87_run box27034_10_gram87_left_eq box27034_10_gram87_right_eq box27034_10_gram88_checked box27034_10_gram89_checked

private def box27034_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram86_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_10_gram90_run0 : Option (Grid 12) := box27034_10_gram90_run0Rows.map Grid.ofRows
private theorem box27034_10_gram90_run0_eq : (box27034_10_gram86_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_10_gram90_run0 := by decide +kernel

private theorem box27034_10_gram90_run : box27034_10_gram86_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_10_gram90_run0 :=
  box27034_10_gram90_run0_eq

private def box27034_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram90_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram90_left : Option (Grid 12) := box27034_10_gram90_leftRows.map Grid.ofRows
private theorem box27034_10_gram90_left_eq : splitChild? row27034Orientation.signs box27034_10_gram90_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram90_left := by decide +kernel

private def box27034_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram90_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram90_right : Option (Grid 12) := box27034_10_gram90_rightRows.map Grid.ofRows
private theorem box27034_10_gram90_right_eq : splitChild? row27034Orientation.signs box27034_10_gram90_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram90_right := by decide +kernel

private def box27034_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram90_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_10_gram91_run0 : Option (Grid 12) := box27034_10_gram91_run0Rows.map Grid.ofRows
private theorem box27034_10_gram91_run0_eq : (box27034_10_gram90_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_10_gram91_run0 := by decide +kernel

private theorem box27034_10_gram91_run : box27034_10_gram90_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_10_gram91_run0 :=
  box27034_10_gram91_run0_eq

def box27034_10_gram91 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_10_gram91_checked : box27034_10_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram91_run (by decide +kernel)

private def box27034_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram90_right.bind (run row27034Orientation.signs 15 0x906490b390626042b34092b690b64296b9649364926442b0b46042606340))).map Grid.toRows)
private def box27034_10_gram92_run0 : Option (Grid 12) := box27034_10_gram92_run0Rows.map Grid.ofRows
private theorem box27034_10_gram92_run0_eq : (box27034_10_gram90_right.bind (run row27034Orientation.signs 15 0x906490b390626042b34092b690b64296b9649364926442b0b46042606340)) = box27034_10_gram92_run0 := by decide +kernel

private theorem box27034_10_gram92_run : box27034_10_gram90_right.bind (run row27034Orientation.signs 15 0x906490b390626042b34092b690b64296b9649364926442b0b46042606340) = box27034_10_gram92_run0 :=
  box27034_10_gram92_run0_eq

def box27034_10_gram92 : Tree 12 := .close 15 0x906490b390626042b34092b690b64296b9649364926442b0b46042606340
private theorem box27034_10_gram92_checked : box27034_10_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram92_run (by decide +kernel)

def box27034_10_gram90 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-93197953583197) box27034_10_gram91 box27034_10_gram92
private theorem box27034_10_gram90_checked : box27034_10_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram90_run box27034_10_gram90_left_eq box27034_10_gram90_right_eq box27034_10_gram91_checked box27034_10_gram92_checked

def box27034_10_gram86 : Tree 12 := .split 1 0x4260 0 11 (-50044256065724) box27034_10_gram87 box27034_10_gram90
private theorem box27034_10_gram86_checked : box27034_10_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram86_run box27034_10_gram86_left_eq box27034_10_gram86_right_eq box27034_10_gram87_checked box27034_10_gram90_checked

def box27034_10_gram84 : Tree 12 := .split 4 0x6310614363406140 0 6 (57522446576693) box27034_10_gram85 box27034_10_gram86
private theorem box27034_10_gram84_checked : box27034_10_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram84_run box27034_10_gram84_left_eq box27034_10_gram84_right_eq box27034_10_gram85_checked box27034_10_gram86_checked

private def box27034_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram83_right.bind (run row27034Orientation.signs 19 0x9031213093413210914393419143934191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_10_gram93_run0 : Option (Grid 12) := box27034_10_gram93_run0Rows.map Grid.ofRows
private theorem box27034_10_gram93_run0_eq : (box27034_10_gram83_right.bind (run row27034Orientation.signs 19 0x9031213093413210914393419143934191439341904191439341914321606140936461436340)) = box27034_10_gram93_run0 := by decide +kernel

private theorem box27034_10_gram93_run : box27034_10_gram83_right.bind (run row27034Orientation.signs 19 0x9031213093413210914393419143934191439341904191439341914321606140936461436340) = box27034_10_gram93_run0 :=
  box27034_10_gram93_run0_eq

private def box27034_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram93_run0 0 0 0 6 (57522446576693) false).map Grid.toRows)
private def box27034_10_gram93_left : Option (Grid 12) := box27034_10_gram93_leftRows.map Grid.ofRows
private theorem box27034_10_gram93_left_eq : splitChild? row27034Orientation.signs box27034_10_gram93_run0 0 0 0 6 (57522446576693) false = box27034_10_gram93_left := by decide +kernel

private def box27034_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram93_run0 0 0 0 6 (57522446576693) true).map Grid.toRows)
private def box27034_10_gram93_right : Option (Grid 12) := box27034_10_gram93_rightRows.map Grid.ofRows
private theorem box27034_10_gram93_right_eq : splitChild? row27034Orientation.signs box27034_10_gram93_run0 0 0 0 6 (57522446576693) true = box27034_10_gram93_right := by decide +kernel

private def box27034_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram93_left.bind (run row27034Orientation.signs 7 0x3194936491629231216063406120))).map Grid.toRows)
private def box27034_10_gram94_run0 : Option (Grid 12) := box27034_10_gram94_run0Rows.map Grid.ofRows
private theorem box27034_10_gram94_run0_eq : (box27034_10_gram93_left.bind (run row27034Orientation.signs 7 0x3194936491629231216063406120)) = box27034_10_gram94_run0 := by decide +kernel

private theorem box27034_10_gram94_run : box27034_10_gram93_left.bind (run row27034Orientation.signs 7 0x3194936491629231216063406120) = box27034_10_gram94_run0 :=
  box27034_10_gram94_run0_eq

def box27034_10_gram94 : Tree 12 := .close 7 0x3194936491629231216063406120
private theorem box27034_10_gram94_checked : box27034_10_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram94_run (by decide +kernel)

private def box27034_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram93_right.bind (run row27034Orientation.signs 9 0x934193409140931090439062923121606140))).map Grid.toRows)
private def box27034_10_gram95_run0 : Option (Grid 12) := box27034_10_gram95_run0Rows.map Grid.ofRows
private theorem box27034_10_gram95_run0_eq : (box27034_10_gram93_right.bind (run row27034Orientation.signs 9 0x934193409140931090439062923121606140)) = box27034_10_gram95_run0 := by decide +kernel

private theorem box27034_10_gram95_run : box27034_10_gram93_right.bind (run row27034Orientation.signs 9 0x934193409140931090439062923121606140) = box27034_10_gram95_run0 :=
  box27034_10_gram95_run0_eq

def box27034_10_gram95 : Tree 12 := .close 9 0x934193409140931090439062923121606140
private theorem box27034_10_gram95_checked : box27034_10_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram95_run (by decide +kernel)

def box27034_10_gram93 : Tree 12 := .split 19 0x9031213093413210914393419143934191439341904191439341914321606140936461436340 0 6 (57522446576693) box27034_10_gram94 box27034_10_gram95
private theorem box27034_10_gram93_checked : box27034_10_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram93_run box27034_10_gram93_left_eq box27034_10_gram93_right_eq box27034_10_gram94_checked box27034_10_gram95_checked

def box27034_10_gram83 : Tree 12 := .split 5 0x63202130321021b0b410 4 6 (-70267208676881) box27034_10_gram84 box27034_10_gram93
private theorem box27034_10_gram83_checked : box27034_10_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram83_run box27034_10_gram83_left_eq box27034_10_gram83_right_eq box27034_10_gram84_checked box27034_10_gram93_checked

private def box27034_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram82_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410))).map Grid.toRows)
private def box27034_10_gram96_run0 : Option (Grid 12) := box27034_10_gram96_run0Rows.map Grid.ofRows
private theorem box27034_10_gram96_run0_eq : (box27034_10_gram82_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410)) = box27034_10_gram96_run0 := by decide +kernel

private theorem box27034_10_gram96_run : box27034_10_gram82_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410) = box27034_10_gram96_run0 :=
  box27034_10_gram96_run0_eq

private def box27034_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram96_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram96_left : Option (Grid 12) := box27034_10_gram96_leftRows.map Grid.ofRows
private theorem box27034_10_gram96_left_eq : splitChild? row27034Orientation.signs box27034_10_gram96_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram96_left := by decide +kernel

private def box27034_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram96_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram96_right : Option (Grid 12) := box27034_10_gram96_rightRows.map Grid.ofRows
private theorem box27034_10_gram96_right_eq : splitChild? row27034Orientation.signs box27034_10_gram96_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram96_right := by decide +kernel

private def box27034_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram96_left.bind (run row27034Orientation.signs 32 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b450213090b660b4b964504164b054b0b450504154b0b450504154b0b450504154b05460614042303210614365b021306310321050b161b021b0b140b496b46063406140))).map Grid.toRows)
private def box27034_10_gram97_run0 : Option (Grid 12) := box27034_10_gram97_run0Rows.map Grid.ofRows
private theorem box27034_10_gram97_run0_eq : (box27034_10_gram96_left.bind (run row27034Orientation.signs 32 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b450213090b660b4b964504164b054b0b450504154b0b450504154b0b450504154b05460614042303210614365b021306310321050b161b021b0b140b496b46063406140)) = box27034_10_gram97_run0 := by decide +kernel

private def box27034_10_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram97_run0.bind (run row27034Orientation.signs 28 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b4502130))).map Grid.toRows)
private def box27034_10_gram97_run32 : Option (Grid 12) := box27034_10_gram97_run32Rows.map Grid.ofRows
private theorem box27034_10_gram97_run32_eq : (box27034_10_gram97_run0.bind (run row27034Orientation.signs 28 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b4502130)) = box27034_10_gram97_run32 := by decide +kernel

private theorem box27034_10_gram97_run : box27034_10_gram96_left.bind (run row27034Orientation.signs 60 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b450213090b660b4b964504164b054b0b450504154b0b450504154b0b450504154b05460614042303210614365b021306310321050b161b021b0b140b496b46063406140) = box27034_10_gram97_run32 :=
  run_from_eq row27034Orientation.signs 32 28 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b450213090b660b4b964504164b054b0b450504154b0b450504154b0b450504154b05460614042303210614365b021306310321050b161b021b0b140b496b46063406140 box27034_10_gram97_run0_eq (box27034_10_gram97_run32_eq)

def box27034_10_gram97 : Tree 12 := .close 60 0x6094906292b0b96092b690b4b2649062423142b021b0b960b26092603250b14090b460b4b96464b0b4505261504165b054b052b0b450213090b660b4b964504164b054b0b450504154b0b450504154b0b450504154b05460614042303210614365b021306310321050b161b021b0b140b496b46063406140
private theorem box27034_10_gram97_checked : box27034_10_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram97_run (by decide +kernel)

private def box27034_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram96_right.bind (run row27034Orientation.signs 8 0x40b5504154b050b1b4515460b140b460))).map Grid.toRows)
private def box27034_10_gram98_run0 : Option (Grid 12) := box27034_10_gram98_run0Rows.map Grid.ofRows
private theorem box27034_10_gram98_run0_eq : (box27034_10_gram96_right.bind (run row27034Orientation.signs 8 0x40b5504154b050b1b4515460b140b460)) = box27034_10_gram98_run0 := by decide +kernel

private theorem box27034_10_gram98_run : box27034_10_gram96_right.bind (run row27034Orientation.signs 8 0x40b5504154b050b1b4515460b140b460) = box27034_10_gram98_run0 :=
  box27034_10_gram98_run0_eq

def box27034_10_gram98 : Tree 12 := .close 8 0x40b5504154b050b1b4515460b140b460
private theorem box27034_10_gram98_checked : box27034_10_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram98_run (by decide +kernel)

def box27034_10_gram96 : Tree 12 := .split 5 0x65b050b1b430b130b410 4 6 (-70267208676881) box27034_10_gram97 box27034_10_gram98
private theorem box27034_10_gram96_checked : box27034_10_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram96_run box27034_10_gram96_left_eq box27034_10_gram96_right_eq box27034_10_gram97_checked box27034_10_gram98_checked

def box27034_10_gram82 : Tree 12 := .split 0 0x0 0 11 (-26599171140224) box27034_10_gram83 box27034_10_gram96
private theorem box27034_10_gram82_checked : box27034_10_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram82_run box27034_10_gram82_left_eq box27034_10_gram82_right_eq box27034_10_gram83_checked box27034_10_gram96_checked

private theorem box27034_10_gram99_run : box27034_10_gram81_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram81_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram81_right

private def box27034_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram81_right 0 0 0 11 (-26599171140224) false).map Grid.toRows)
private def box27034_10_gram99_left : Option (Grid 12) := box27034_10_gram99_leftRows.map Grid.ofRows
private theorem box27034_10_gram99_left_eq : splitChild? row27034Orientation.signs box27034_10_gram81_right 0 0 0 11 (-26599171140224) false = box27034_10_gram99_left := by decide +kernel

private def box27034_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram81_right 0 0 0 11 (-26599171140224) true).map Grid.toRows)
private def box27034_10_gram99_right : Option (Grid 12) := box27034_10_gram99_rightRows.map Grid.ofRows
private theorem box27034_10_gram99_right_eq : splitChild? row27034Orientation.signs box27034_10_gram81_right 0 0 0 11 (-26599171140224) true = box27034_10_gram99_right := by decide +kernel

private def box27034_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram99_left.bind (run row27034Orientation.signs 9 0x42316310321060b242302130321061b021b0))).map Grid.toRows)
private def box27034_10_gram100_run0 : Option (Grid 12) := box27034_10_gram100_run0Rows.map Grid.ofRows
private theorem box27034_10_gram100_run0_eq : (box27034_10_gram99_left.bind (run row27034Orientation.signs 9 0x42316310321060b242302130321061b021b0)) = box27034_10_gram100_run0 := by decide +kernel

private theorem box27034_10_gram100_run : box27034_10_gram99_left.bind (run row27034Orientation.signs 9 0x42316310321060b242302130321061b021b0) = box27034_10_gram100_run0 :=
  box27034_10_gram100_run0_eq

private def box27034_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram100_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram100_left : Option (Grid 12) := box27034_10_gram100_leftRows.map Grid.ofRows
private theorem box27034_10_gram100_left_eq : splitChild? row27034Orientation.signs box27034_10_gram100_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram100_left := by decide +kernel

private def box27034_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram100_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram100_right : Option (Grid 12) := box27034_10_gram100_rightRows.map Grid.ofRows
private theorem box27034_10_gram100_right_eq : splitChild? row27034Orientation.signs box27034_10_gram100_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram100_right := by decide +kernel

private theorem box27034_10_gram101_run : box27034_10_gram100_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram100_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram100_left

private def box27034_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram100_left 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram101_left : Option (Grid 12) := box27034_10_gram101_leftRows.map Grid.ofRows
private theorem box27034_10_gram101_left_eq : splitChild? row27034Orientation.signs box27034_10_gram100_left 0 0 0 11 (-50044256065724) false = box27034_10_gram101_left := by decide +kernel

private def box27034_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram100_left 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram101_right : Option (Grid 12) := box27034_10_gram101_rightRows.map Grid.ofRows
private theorem box27034_10_gram101_right_eq : splitChild? row27034Orientation.signs box27034_10_gram100_left 0 0 0 11 (-50044256065724) true = box27034_10_gram101_right := by decide +kernel

private def box27034_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram101_left.bind (run row27034Orientation.signs 29 0x429692b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b46060b2b26060b2b410b210))).map Grid.toRows)
private def box27034_10_gram102_run0 : Option (Grid 12) := box27034_10_gram102_run0Rows.map Grid.ofRows
private theorem box27034_10_gram102_run0_eq : (box27034_10_gram101_left.bind (run row27034Orientation.signs 29 0x429692b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b46060b2b26060b2b410b210)) = box27034_10_gram102_run0 := by decide +kernel

private theorem box27034_10_gram102_run : box27034_10_gram101_left.bind (run row27034Orientation.signs 29 0x429692b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b46060b2b26060b2b410b210) = box27034_10_gram102_run0 :=
  box27034_10_gram102_run0_eq

private def box27034_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram102_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram102_left : Option (Grid 12) := box27034_10_gram102_leftRows.map Grid.ofRows
private theorem box27034_10_gram102_left_eq : splitChild? row27034Orientation.signs box27034_10_gram102_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram102_left := by decide +kernel

private def box27034_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram102_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram102_right : Option (Grid 12) := box27034_10_gram102_rightRows.map Grid.ofRows
private theorem box27034_10_gram102_right_eq : splitChild? row27034Orientation.signs box27034_10_gram102_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram102_right := by decide +kernel

private def box27034_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram102_left.bind (run row27034Orientation.signs 7 0x429692b4b9649264b460b2604260))).map Grid.toRows)
private def box27034_10_gram103_run0 : Option (Grid 12) := box27034_10_gram103_run0Rows.map Grid.ofRows
private theorem box27034_10_gram103_run0_eq : (box27034_10_gram102_left.bind (run row27034Orientation.signs 7 0x429692b4b9649264b460b2604260)) = box27034_10_gram103_run0 := by decide +kernel

private theorem box27034_10_gram103_run : box27034_10_gram102_left.bind (run row27034Orientation.signs 7 0x429692b4b9649264b460b2604260) = box27034_10_gram103_run0 :=
  box27034_10_gram103_run0_eq

def box27034_10_gram103 : Tree 12 := .close 7 0x429692b4b9649264b460b2604260
private theorem box27034_10_gram103_checked : box27034_10_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram102_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram103_run (by decide +kernel)

private def box27034_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram102_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_10_gram104_run0 : Option (Grid 12) := box27034_10_gram104_run0Rows.map Grid.ofRows
private theorem box27034_10_gram104_run0_eq : (box27034_10_gram102_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_10_gram104_run0 := by decide +kernel

private theorem box27034_10_gram104_run : box27034_10_gram102_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_10_gram104_run0 :=
  box27034_10_gram104_run0_eq

def box27034_10_gram104 : Tree 12 := .close 3 0x429692644260
private theorem box27034_10_gram104_checked : box27034_10_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram102_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram104_run (by decide +kernel)

def box27034_10_gram102 : Tree 12 := .split 29 0x429692b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b340b46060b2b26060b2b410b210 4 6 (-93197953583197) box27034_10_gram103 box27034_10_gram104
private theorem box27034_10_gram102_checked : box27034_10_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram102_run box27034_10_gram102_left_eq box27034_10_gram102_right_eq box27034_10_gram103_checked box27034_10_gram104_checked

private def box27034_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram101_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410))).map Grid.toRows)
private def box27034_10_gram105_run0 : Option (Grid 12) := box27034_10_gram105_run0Rows.map Grid.ofRows
private theorem box27034_10_gram105_run0_eq : (box27034_10_gram101_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410)) = box27034_10_gram105_run0 := by decide +kernel

private theorem box27034_10_gram105_run : box27034_10_gram101_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410) = box27034_10_gram105_run0 :=
  box27034_10_gram105_run0_eq

private def box27034_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram105_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram105_left : Option (Grid 12) := box27034_10_gram105_leftRows.map Grid.ofRows
private theorem box27034_10_gram105_left_eq : splitChild? row27034Orientation.signs box27034_10_gram105_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram105_left := by decide +kernel

private def box27034_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram105_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram105_right : Option (Grid 12) := box27034_10_gram105_rightRows.map Grid.ofRows
private theorem box27034_10_gram105_right_eq : splitChild? row27034Orientation.signs box27034_10_gram105_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram105_right := by decide +kernel

private def box27034_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram105_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_10_gram106_run0 : Option (Grid 12) := box27034_10_gram106_run0Rows.map Grid.ofRows
private theorem box27034_10_gram106_run0_eq : (box27034_10_gram105_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_10_gram106_run0 := by decide +kernel

private theorem box27034_10_gram106_run : box27034_10_gram105_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_10_gram106_run0 :=
  box27034_10_gram106_run0_eq

def box27034_10_gram106 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_10_gram106_checked : box27034_10_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram106_run (by decide +kernel)

private def box27034_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram105_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_10_gram107_run0 : Option (Grid 12) := box27034_10_gram107_run0Rows.map Grid.ofRows
private theorem box27034_10_gram107_run0_eq : (box27034_10_gram105_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_10_gram107_run0 := by decide +kernel

private theorem box27034_10_gram107_run : box27034_10_gram105_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_10_gram107_run0 :=
  box27034_10_gram107_run0_eq

def box27034_10_gram107 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_10_gram107_checked : box27034_10_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram107_run (by decide +kernel)

def box27034_10_gram105 : Tree 12 := .split 6 0xb26060b2b26060b2b260b410 4 6 (-93197953583197) box27034_10_gram106 box27034_10_gram107
private theorem box27034_10_gram105_checked : box27034_10_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram101_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram105_run box27034_10_gram105_left_eq box27034_10_gram105_right_eq box27034_10_gram106_checked box27034_10_gram107_checked

def box27034_10_gram101 : Tree 12 := .split 0 0x0 0 11 (-50044256065724) box27034_10_gram102 box27034_10_gram105
private theorem box27034_10_gram101_checked : box27034_10_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram100_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram101_run box27034_10_gram101_left_eq box27034_10_gram101_right_eq box27034_10_gram102_checked box27034_10_gram105_checked

private theorem box27034_10_gram108_run : box27034_10_gram100_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram100_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram100_right

private def box27034_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram100_right 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram108_left : Option (Grid 12) := box27034_10_gram108_leftRows.map Grid.ofRows
private theorem box27034_10_gram108_left_eq : splitChild? row27034Orientation.signs box27034_10_gram100_right 0 0 0 11 (-50044256065724) false = box27034_10_gram108_left := by decide +kernel

private def box27034_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram100_right 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram108_right : Option (Grid 12) := box27034_10_gram108_rightRows.map Grid.ofRows
private theorem box27034_10_gram108_right_eq : splitChild? row27034Orientation.signs box27034_10_gram100_right 0 0 0 11 (-50044256065724) true = box27034_10_gram108_right := by decide +kernel

private def box27034_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram108_left.bind (run row27034Orientation.signs 14 0x60b2b260216061402130321060b2b26060b2b2602160614060b2b260))).map Grid.toRows)
private def box27034_10_gram109_run0 : Option (Grid 12) := box27034_10_gram109_run0Rows.map Grid.ofRows
private theorem box27034_10_gram109_run0_eq : (box27034_10_gram108_left.bind (run row27034Orientation.signs 14 0x60b2b260216061402130321060b2b26060b2b2602160614060b2b260)) = box27034_10_gram109_run0 := by decide +kernel

private theorem box27034_10_gram109_run : box27034_10_gram108_left.bind (run row27034Orientation.signs 14 0x60b2b260216061402130321060b2b26060b2b2602160614060b2b260) = box27034_10_gram109_run0 :=
  box27034_10_gram109_run0_eq

private def box27034_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram109_run0 0 0 4 6 (-47336463770566) false).map Grid.toRows)
private def box27034_10_gram109_left : Option (Grid 12) := box27034_10_gram109_leftRows.map Grid.ofRows
private theorem box27034_10_gram109_left_eq : splitChild? row27034Orientation.signs box27034_10_gram109_run0 0 0 4 6 (-47336463770566) false = box27034_10_gram109_left := by decide +kernel

private def box27034_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram109_run0 0 0 4 6 (-47336463770566) true).map Grid.toRows)
private def box27034_10_gram109_right : Option (Grid 12) := box27034_10_gram109_rightRows.map Grid.ofRows
private theorem box27034_10_gram109_right_eq : splitChild? row27034Orientation.signs box27034_10_gram109_run0 0 0 4 6 (-47336463770566) true = box27034_10_gram109_right := by decide +kernel

private def box27034_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram109_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_10_gram110_run0 : Option (Grid 12) := box27034_10_gram110_run0Rows.map Grid.ofRows
private theorem box27034_10_gram110_run0_eq : (box27034_10_gram109_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_10_gram110_run0 := by decide +kernel

private theorem box27034_10_gram110_run : box27034_10_gram109_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_10_gram110_run0 :=
  box27034_10_gram110_run0_eq

def box27034_10_gram110 : Tree 12 := .close 3 0x429692644260
private theorem box27034_10_gram110_checked : box27034_10_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram110_run (by decide +kernel)

private def box27034_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram109_right.bind (run row27034Orientation.signs 10 0x3194936232109264426021606340614021303210))).map Grid.toRows)
private def box27034_10_gram111_run0 : Option (Grid 12) := box27034_10_gram111_run0Rows.map Grid.ofRows
private theorem box27034_10_gram111_run0_eq : (box27034_10_gram109_right.bind (run row27034Orientation.signs 10 0x3194936232109264426021606340614021303210)) = box27034_10_gram111_run0 := by decide +kernel

private theorem box27034_10_gram111_run : box27034_10_gram109_right.bind (run row27034Orientation.signs 10 0x3194936232109264426021606340614021303210) = box27034_10_gram111_run0 :=
  box27034_10_gram111_run0_eq

def box27034_10_gram111 : Tree 12 := .close 10 0x3194936232109264426021606340614021303210
private theorem box27034_10_gram111_checked : box27034_10_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram111_run (by decide +kernel)

def box27034_10_gram109 : Tree 12 := .split 14 0x60b2b260216061402130321060b2b26060b2b2602160614060b2b260 4 6 (-47336463770566) box27034_10_gram110 box27034_10_gram111
private theorem box27034_10_gram109_checked : box27034_10_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram108_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram109_run box27034_10_gram109_left_eq box27034_10_gram109_right_eq box27034_10_gram110_checked box27034_10_gram111_checked

private def box27034_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram108_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260))).map Grid.toRows)
private def box27034_10_gram112_run0 : Option (Grid 12) := box27034_10_gram112_run0Rows.map Grid.ofRows
private theorem box27034_10_gram112_run0_eq : (box27034_10_gram108_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260)) = box27034_10_gram112_run0 := by decide +kernel

private theorem box27034_10_gram112_run : box27034_10_gram108_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260) = box27034_10_gram112_run0 :=
  box27034_10_gram112_run0_eq

private def box27034_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram112_run0 0 0 4 6 (-47336463770566) false).map Grid.toRows)
private def box27034_10_gram112_left : Option (Grid 12) := box27034_10_gram112_leftRows.map Grid.ofRows
private theorem box27034_10_gram112_left_eq : splitChild? row27034Orientation.signs box27034_10_gram112_run0 0 0 4 6 (-47336463770566) false = box27034_10_gram112_left := by decide +kernel

private def box27034_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram112_run0 0 0 4 6 (-47336463770566) true).map Grid.toRows)
private def box27034_10_gram112_right : Option (Grid 12) := box27034_10_gram112_rightRows.map Grid.ofRows
private theorem box27034_10_gram112_right_eq : splitChild? row27034Orientation.signs box27034_10_gram112_run0 0 0 4 6 (-47336463770566) true = box27034_10_gram112_right := by decide +kernel

private def box27034_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram112_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_10_gram113_run0 : Option (Grid 12) := box27034_10_gram113_run0Rows.map Grid.ofRows
private theorem box27034_10_gram113_run0_eq : (box27034_10_gram112_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_10_gram113_run0 := by decide +kernel

private theorem box27034_10_gram113_run : box27034_10_gram112_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_10_gram113_run0 :=
  box27034_10_gram113_run0_eq

def box27034_10_gram113 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_10_gram113_checked : box27034_10_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram113_run (by decide +kernel)

private def box27034_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram112_right.bind (run row27034Orientation.signs 16 0x9140913090439062934190319264914393414296936491649064426063406140))).map Grid.toRows)
private def box27034_10_gram114_run0 : Option (Grid 12) := box27034_10_gram114_run0Rows.map Grid.ofRows
private theorem box27034_10_gram114_run0_eq : (box27034_10_gram112_right.bind (run row27034Orientation.signs 16 0x9140913090439062934190319264914393414296936491649064426063406140)) = box27034_10_gram114_run0 := by decide +kernel

private theorem box27034_10_gram114_run : box27034_10_gram112_right.bind (run row27034Orientation.signs 16 0x9140913090439062934190319264914393414296936491649064426063406140) = box27034_10_gram114_run0 :=
  box27034_10_gram114_run0_eq

def box27034_10_gram114 : Tree 12 := .close 16 0x9140913090439062934190319264914393414296936491649064426063406140
private theorem box27034_10_gram114_checked : box27034_10_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram114_run (by decide +kernel)

def box27034_10_gram112 : Tree 12 := .split 4 0x60b2b26060b2b260 4 6 (-47336463770566) box27034_10_gram113 box27034_10_gram114
private theorem box27034_10_gram112_checked : box27034_10_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram108_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram112_run box27034_10_gram112_left_eq box27034_10_gram112_right_eq box27034_10_gram113_checked box27034_10_gram114_checked

def box27034_10_gram108 : Tree 12 := .split 0 0x0 0 11 (-50044256065724) box27034_10_gram109 box27034_10_gram112
private theorem box27034_10_gram108_checked : box27034_10_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram100_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram108_run box27034_10_gram108_left_eq box27034_10_gram108_right_eq box27034_10_gram109_checked box27034_10_gram112_checked

def box27034_10_gram100 : Tree 12 := .split 9 0x42316310321060b242302130321061b021b0 4 6 (-70267208676881) box27034_10_gram101 box27034_10_gram108
private theorem box27034_10_gram100_checked : box27034_10_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram99_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram100_run box27034_10_gram100_left_eq box27034_10_gram100_right_eq box27034_10_gram101_checked box27034_10_gram108_checked

private def box27034_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram99_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410))).map Grid.toRows)
private def box27034_10_gram115_run0 : Option (Grid 12) := box27034_10_gram115_run0Rows.map Grid.ofRows
private theorem box27034_10_gram115_run0_eq : (box27034_10_gram99_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410)) = box27034_10_gram115_run0 := by decide +kernel

private theorem box27034_10_gram115_run : box27034_10_gram99_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410) = box27034_10_gram115_run0 :=
  box27034_10_gram115_run0_eq

private def box27034_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram115_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram115_left : Option (Grid 12) := box27034_10_gram115_leftRows.map Grid.ofRows
private theorem box27034_10_gram115_left_eq : splitChild? row27034Orientation.signs box27034_10_gram115_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram115_left := by decide +kernel

private def box27034_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram115_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram115_right : Option (Grid 12) := box27034_10_gram115_rightRows.map Grid.ofRows
private theorem box27034_10_gram115_right_eq : splitChild? row27034Orientation.signs box27034_10_gram115_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram115_right := by decide +kernel

private def box27034_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram115_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_10_gram116_run0 : Option (Grid 12) := box27034_10_gram116_run0Rows.map Grid.ofRows
private theorem box27034_10_gram116_run0_eq : (box27034_10_gram115_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_10_gram116_run0 := by decide +kernel

private theorem box27034_10_gram116_run : box27034_10_gram115_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_10_gram116_run0 :=
  box27034_10_gram116_run0_eq

private def box27034_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram116_run0 0 0 0 6 (123144980144010) false).map Grid.toRows)
private def box27034_10_gram116_left : Option (Grid 12) := box27034_10_gram116_leftRows.map Grid.ofRows
private theorem box27034_10_gram116_left_eq : splitChild? row27034Orientation.signs box27034_10_gram116_run0 0 0 0 6 (123144980144010) false = box27034_10_gram116_left := by decide +kernel

private def box27034_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram116_run0 0 0 0 6 (123144980144010) true).map Grid.toRows)
private def box27034_10_gram116_right : Option (Grid 12) := box27034_10_gram116_rightRows.map Grid.ofRows
private theorem box27034_10_gram116_right_eq : splitChild? row27034Orientation.signs box27034_10_gram116_run0 0 0 0 6 (123144980144010) true = box27034_10_gram116_right := by decide +kernel

private def box27034_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram116_left.bind (run row27034Orientation.signs 4 0x9364b46063406310))).map Grid.toRows)
private def box27034_10_gram117_run0 : Option (Grid 12) := box27034_10_gram117_run0Rows.map Grid.ofRows
private theorem box27034_10_gram117_run0_eq : (box27034_10_gram116_left.bind (run row27034Orientation.signs 4 0x9364b46063406310)) = box27034_10_gram117_run0 := by decide +kernel

private theorem box27034_10_gram117_run : box27034_10_gram116_left.bind (run row27034Orientation.signs 4 0x9364b46063406310) = box27034_10_gram117_run0 :=
  box27034_10_gram117_run0_eq

private def box27034_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram117_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram117_left : Option (Grid 12) := box27034_10_gram117_leftRows.map Grid.ofRows
private theorem box27034_10_gram117_left_eq : splitChild? row27034Orientation.signs box27034_10_gram117_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram117_left := by decide +kernel

private def box27034_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram117_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram117_right : Option (Grid 12) := box27034_10_gram117_rightRows.map Grid.ofRows
private theorem box27034_10_gram117_right_eq : splitChild? row27034Orientation.signs box27034_10_gram117_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram117_right := by decide +kernel

private def box27034_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram117_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram118_run0 : Option (Grid 12) := box27034_10_gram118_run0Rows.map Grid.ofRows
private theorem box27034_10_gram118_run0_eq : (box27034_10_gram117_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram118_run0 := by decide +kernel

private theorem box27034_10_gram118_run : box27034_10_gram117_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram118_run0 :=
  box27034_10_gram118_run0_eq

private def box27034_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram118_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram118_left : Option (Grid 12) := box27034_10_gram118_leftRows.map Grid.ofRows
private theorem box27034_10_gram118_left_eq : splitChild? row27034Orientation.signs box27034_10_gram118_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram118_left := by decide +kernel

private def box27034_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram118_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram118_right : Option (Grid 12) := box27034_10_gram118_rightRows.map Grid.ofRows
private theorem box27034_10_gram118_right_eq : splitChild? row27034Orientation.signs box27034_10_gram118_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram118_right := by decide +kernel

private def box27034_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram118_left.bind (run row27034Orientation.signs 13 0x906490b390629031b34092b690b6b96493649164b46063406140))).map Grid.toRows)
private def box27034_10_gram119_run0 : Option (Grid 12) := box27034_10_gram119_run0Rows.map Grid.ofRows
private theorem box27034_10_gram119_run0_eq : (box27034_10_gram118_left.bind (run row27034Orientation.signs 13 0x906490b390629031b34092b690b6b96493649164b46063406140)) = box27034_10_gram119_run0 := by decide +kernel

private theorem box27034_10_gram119_run : box27034_10_gram118_left.bind (run row27034Orientation.signs 13 0x906490b390629031b34092b690b6b96493649164b46063406140) = box27034_10_gram119_run0 :=
  box27034_10_gram119_run0_eq

def box27034_10_gram119 : Tree 12 := .close 13 0x906490b390629031b34092b690b6b96493649164b46063406140
private theorem box27034_10_gram119_checked : box27034_10_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram118_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram119_run (by decide +kernel)

private def box27034_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram118_right.bind (run row27034Orientation.signs 4 0x64204296926442b0))).map Grid.toRows)
private def box27034_10_gram120_run0 : Option (Grid 12) := box27034_10_gram120_run0Rows.map Grid.ofRows
private theorem box27034_10_gram120_run0_eq : (box27034_10_gram118_right.bind (run row27034Orientation.signs 4 0x64204296926442b0)) = box27034_10_gram120_run0 := by decide +kernel

private theorem box27034_10_gram120_run : box27034_10_gram118_right.bind (run row27034Orientation.signs 4 0x64204296926442b0) = box27034_10_gram120_run0 :=
  box27034_10_gram120_run0_eq

def box27034_10_gram120 : Tree 12 := .close 4 0x64204296926442b0
private theorem box27034_10_gram120_checked : box27034_10_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram118_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram120_run (by decide +kernel)

def box27034_10_gram118 : Tree 12 := .split 1 0xb260 4 6 (-93197953583197) box27034_10_gram119 box27034_10_gram120
private theorem box27034_10_gram118_checked : box27034_10_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram117_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram118_run box27034_10_gram118_left_eq box27034_10_gram118_right_eq box27034_10_gram119_checked box27034_10_gram120_checked

private def box27034_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram117_right.bind (run row27034Orientation.signs 13 0x429692b3b3403240b4206420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_10_gram121_run0 : Option (Grid 12) := box27034_10_gram121_run0Rows.map Grid.ofRows
private theorem box27034_10_gram121_run0_eq : (box27034_10_gram117_right.bind (run row27034Orientation.signs 13 0x429692b3b3403240b4206420429692b3b96342b032b0b260b340)) = box27034_10_gram121_run0 := by decide +kernel

private theorem box27034_10_gram121_run : box27034_10_gram117_right.bind (run row27034Orientation.signs 13 0x429692b3b3403240b4206420429692b3b96342b032b0b260b340) = box27034_10_gram121_run0 :=
  box27034_10_gram121_run0_eq

def box27034_10_gram121 : Tree 12 := .close 13 0x429692b3b3403240b4206420429692b3b96342b032b0b260b340
private theorem box27034_10_gram121_checked : box27034_10_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram117_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram121_run (by decide +kernel)

def box27034_10_gram117 : Tree 12 := .split 4 0x9364b46063406310 0 11 (-3154086214724) box27034_10_gram118 box27034_10_gram121
private theorem box27034_10_gram117_checked : box27034_10_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram116_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram117_run box27034_10_gram117_left_eq box27034_10_gram117_right_eq box27034_10_gram118_checked box27034_10_gram121_checked

private def box27034_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram116_right.bind (run row27034Orientation.signs 12 0x42b0b4604210b26021606140614360b2b2606340631061b0))).map Grid.toRows)
private def box27034_10_gram122_run0 : Option (Grid 12) := box27034_10_gram122_run0Rows.map Grid.ofRows
private theorem box27034_10_gram122_run0_eq : (box27034_10_gram116_right.bind (run row27034Orientation.signs 12 0x42b0b4604210b26021606140614360b2b2606340631061b0)) = box27034_10_gram122_run0 := by decide +kernel

private theorem box27034_10_gram122_run : box27034_10_gram116_right.bind (run row27034Orientation.signs 12 0x42b0b4604210b26021606140614360b2b2606340631061b0) = box27034_10_gram122_run0 :=
  box27034_10_gram122_run0_eq

private def box27034_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram122_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram122_left : Option (Grid 12) := box27034_10_gram122_leftRows.map Grid.ofRows
private theorem box27034_10_gram122_left_eq : splitChild? row27034Orientation.signs box27034_10_gram122_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram122_left := by decide +kernel

private def box27034_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram122_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram122_right : Option (Grid 12) := box27034_10_gram122_rightRows.map Grid.ofRows
private theorem box27034_10_gram122_right_eq : splitChild? row27034Orientation.signs box27034_10_gram122_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram122_right := by decide +kernel

private def box27034_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram122_left.bind (run row27034Orientation.signs 13 0x6420429692644296926442604296926460b2b260426060b2b260))).map Grid.toRows)
private def box27034_10_gram123_run0 : Option (Grid 12) := box27034_10_gram123_run0Rows.map Grid.ofRows
private theorem box27034_10_gram123_run0_eq : (box27034_10_gram122_left.bind (run row27034Orientation.signs 13 0x6420429692644296926442604296926460b2b260426060b2b260)) = box27034_10_gram123_run0 := by decide +kernel

private theorem box27034_10_gram123_run : box27034_10_gram122_left.bind (run row27034Orientation.signs 13 0x6420429692644296926442604296926460b2b260426060b2b260) = box27034_10_gram123_run0 :=
  box27034_10_gram123_run0_eq

def box27034_10_gram123 : Tree 12 := .close 13 0x6420429692644296926442604296926460b2b260426060b2b260
private theorem box27034_10_gram123_checked : box27034_10_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram123_run (by decide +kernel)

private def box27034_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram122_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram124_run0 : Option (Grid 12) := box27034_10_gram124_run0Rows.map Grid.ofRows
private theorem box27034_10_gram124_run0_eq : (box27034_10_gram122_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram124_run0 := by decide +kernel

private theorem box27034_10_gram124_run : box27034_10_gram122_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram124_run0 :=
  box27034_10_gram124_run0_eq

private def box27034_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram124_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram124_left : Option (Grid 12) := box27034_10_gram124_leftRows.map Grid.ofRows
private theorem box27034_10_gram124_left_eq : splitChild? row27034Orientation.signs box27034_10_gram124_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram124_left := by decide +kernel

private def box27034_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram124_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram124_right : Option (Grid 12) := box27034_10_gram124_rightRows.map Grid.ofRows
private theorem box27034_10_gram124_right_eq : splitChild? row27034Orientation.signs box27034_10_gram124_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram124_right := by decide +kernel

private def box27034_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram124_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_10_gram125_run0 : Option (Grid 12) := box27034_10_gram125_run0Rows.map Grid.ofRows
private theorem box27034_10_gram125_run0_eq : (box27034_10_gram124_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_10_gram125_run0 := by decide +kernel

private theorem box27034_10_gram125_run : box27034_10_gram124_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_10_gram125_run0 :=
  box27034_10_gram125_run0_eq

def box27034_10_gram125 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_10_gram125_checked : box27034_10_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram124_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram125_run (by decide +kernel)

private def box27034_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram124_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_10_gram126_run0 : Option (Grid 12) := box27034_10_gram126_run0Rows.map Grid.ofRows
private theorem box27034_10_gram126_run0_eq : (box27034_10_gram124_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_10_gram126_run0 := by decide +kernel

private theorem box27034_10_gram126_run : box27034_10_gram124_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_10_gram126_run0 :=
  box27034_10_gram126_run0_eq

def box27034_10_gram126 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_10_gram126_checked : box27034_10_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram126_run (by decide +kernel)

def box27034_10_gram124 : Tree 12 := .split 1 0xb260 4 6 (-93197953583197) box27034_10_gram125 box27034_10_gram126
private theorem box27034_10_gram124_checked : box27034_10_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram122_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram124_run box27034_10_gram124_left_eq box27034_10_gram124_right_eq box27034_10_gram125_checked box27034_10_gram126_checked

def box27034_10_gram122 : Tree 12 := .split 12 0x42b0b4604210b26021606140614360b2b2606340631061b0 0 11 (-3154086214724) box27034_10_gram123 box27034_10_gram124
private theorem box27034_10_gram122_checked : box27034_10_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram116_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram122_run box27034_10_gram122_left_eq box27034_10_gram122_right_eq box27034_10_gram123_checked box27034_10_gram124_checked

def box27034_10_gram116 : Tree 12 := .split 2 0x42966140 0 6 (123144980144010) box27034_10_gram117 box27034_10_gram122
private theorem box27034_10_gram116_checked : box27034_10_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram115_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram116_run box27034_10_gram116_left_eq box27034_10_gram116_right_eq box27034_10_gram117_checked box27034_10_gram122_checked

private def box27034_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram115_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_10_gram127_run0 : Option (Grid 12) := box27034_10_gram127_run0Rows.map Grid.ofRows
private theorem box27034_10_gram127_run0_eq : (box27034_10_gram115_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_10_gram127_run0 := by decide +kernel

private theorem box27034_10_gram127_run : box27034_10_gram115_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_10_gram127_run0 :=
  box27034_10_gram127_run0_eq

private def box27034_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram127_run0 0 0 0 6 (123144980144010) false).map Grid.toRows)
private def box27034_10_gram127_left : Option (Grid 12) := box27034_10_gram127_leftRows.map Grid.ofRows
private theorem box27034_10_gram127_left_eq : splitChild? row27034Orientation.signs box27034_10_gram127_run0 0 0 0 6 (123144980144010) false = box27034_10_gram127_left := by decide +kernel

private def box27034_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram127_run0 0 0 0 6 (123144980144010) true).map Grid.toRows)
private def box27034_10_gram127_right : Option (Grid 12) := box27034_10_gram127_rightRows.map Grid.ofRows
private theorem box27034_10_gram127_right_eq : splitChild? row27034Orientation.signs box27034_10_gram127_run0 0 0 0 6 (123144980144010) true = box27034_10_gram127_right := by decide +kernel

private def box27034_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram127_left.bind (run row27034Orientation.signs 32 0x64b0b450642042969264b064504164b054b042b0b450504154b0b450b451504154b054606540506165b0b140506165b0b460b4105061b16061406143b26063406310))).map Grid.toRows)
private def box27034_10_gram128_run0 : Option (Grid 12) := box27034_10_gram128_run0Rows.map Grid.ofRows
private theorem box27034_10_gram128_run0_eq : (box27034_10_gram127_left.bind (run row27034Orientation.signs 32 0x64b0b450642042969264b064504164b054b042b0b450504154b0b450b451504154b054606540506165b0b140506165b0b460b4105061b16061406143b26063406310)) = box27034_10_gram128_run0 := by decide +kernel

private def box27034_10_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram128_run0.bind (run row27034Orientation.signs 1 0x64b0))).map Grid.toRows)
private def box27034_10_gram128_run32 : Option (Grid 12) := box27034_10_gram128_run32Rows.map Grid.ofRows
private theorem box27034_10_gram128_run32_eq : (box27034_10_gram128_run0.bind (run row27034Orientation.signs 1 0x64b0)) = box27034_10_gram128_run32 := by decide +kernel

private theorem box27034_10_gram128_run : box27034_10_gram127_left.bind (run row27034Orientation.signs 33 0x64b0b450642042969264b064504164b054b042b0b450504154b0b450b451504154b054606540506165b0b140506165b0b460b4105061b16061406143b26063406310) = box27034_10_gram128_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x64b0b450642042969264b064504164b054b042b0b450504154b0b450b451504154b054606540506165b0b140506165b0b460b4105061b16061406143b26063406310 box27034_10_gram128_run0_eq (box27034_10_gram128_run32_eq)

def box27034_10_gram128 : Tree 12 := .close 33 0x64b0b450642042969264b064504164b054b042b0b450504154b0b450b451504154b054606540506165b0b140506165b0b460b4105061b16061406143b26063406310
private theorem box27034_10_gram128_checked : box27034_10_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram128_run (by decide +kernel)

private def box27034_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram127_right.bind (run row27034Orientation.signs 7 0x42102160614061436340631061b0))).map Grid.toRows)
private def box27034_10_gram129_run0 : Option (Grid 12) := box27034_10_gram129_run0Rows.map Grid.ofRows
private theorem box27034_10_gram129_run0_eq : (box27034_10_gram127_right.bind (run row27034Orientation.signs 7 0x42102160614061436340631061b0)) = box27034_10_gram129_run0 := by decide +kernel

private theorem box27034_10_gram129_run : box27034_10_gram127_right.bind (run row27034Orientation.signs 7 0x42102160614061436340631061b0) = box27034_10_gram129_run0 :=
  box27034_10_gram129_run0_eq

private def box27034_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram129_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram129_left : Option (Grid 12) := box27034_10_gram129_leftRows.map Grid.ofRows
private theorem box27034_10_gram129_left_eq : splitChild? row27034Orientation.signs box27034_10_gram129_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram129_left := by decide +kernel

private def box27034_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram129_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram129_right : Option (Grid 12) := box27034_10_gram129_rightRows.map Grid.ofRows
private theorem box27034_10_gram129_right_eq : splitChild? row27034Orientation.signs box27034_10_gram129_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram129_right := by decide +kernel

private def box27034_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram129_left.bind (run row27034Orientation.signs 32 0x9341934091439043936290629341903132b0b350b340914360b290629341504154b0926491439362504154b032b0b460b2604260b340634093649264546360b25061b460b26042606340614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_10_gram130_run0 : Option (Grid 12) := box27034_10_gram130_run0Rows.map Grid.ofRows
private theorem box27034_10_gram130_run0_eq : (box27034_10_gram129_left.bind (run row27034Orientation.signs 32 0x9341934091439043936290629341903132b0b350b340914360b290629341504154b0926491439362504154b032b0b460b2604260b340634093649264546360b25061b460b26042606340614060b242b0b460b260b410)) = box27034_10_gram130_run0 := by decide +kernel

private def box27034_10_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram130_run0.bind (run row27034Orientation.signs 11 0x9341934091439043936290629341903132b0b350b340))).map Grid.toRows)
private def box27034_10_gram130_run32 : Option (Grid 12) := box27034_10_gram130_run32Rows.map Grid.ofRows
private theorem box27034_10_gram130_run32_eq : (box27034_10_gram130_run0.bind (run row27034Orientation.signs 11 0x9341934091439043936290629341903132b0b350b340)) = box27034_10_gram130_run32 := by decide +kernel

private theorem box27034_10_gram130_run : box27034_10_gram129_left.bind (run row27034Orientation.signs 43 0x9341934091439043936290629341903132b0b350b340914360b290629341504154b0926491439362504154b032b0b460b2604260b340634093649264546360b25061b460b26042606340614060b242b0b460b260b410) = box27034_10_gram130_run32 :=
  run_from_eq row27034Orientation.signs 32 11 0x9341934091439043936290629341903132b0b350b340914360b290629341504154b0926491439362504154b032b0b460b2604260b340634093649264546360b25061b460b26042606340614060b242b0b460b260b410 box27034_10_gram130_run0_eq (box27034_10_gram130_run32_eq)

def box27034_10_gram130 : Tree 12 := .close 43 0x9341934091439043936290629341903132b0b350b340914360b290629341504154b0926491439362504154b032b0b460b2604260b340634093649264546360b25061b460b26042606340614060b242b0b460b260b410
private theorem box27034_10_gram130_checked : box27034_10_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram130_run (by decide +kernel)

private def box27034_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram129_right.bind (run row27034Orientation.signs 29 0x31949350954090629541504195b054b0b9409264504154b042b0b4509062504154b0b460b4109264546360b250b142b0b260b160b430b130b410))).map Grid.toRows)
private def box27034_10_gram131_run0 : Option (Grid 12) := box27034_10_gram131_run0Rows.map Grid.ofRows
private theorem box27034_10_gram131_run0_eq : (box27034_10_gram129_right.bind (run row27034Orientation.signs 29 0x31949350954090629541504195b054b0b9409264504154b042b0b4509062504154b0b460b4109264546360b250b142b0b260b160b430b130b410)) = box27034_10_gram131_run0 := by decide +kernel

private theorem box27034_10_gram131_run : box27034_10_gram129_right.bind (run row27034Orientation.signs 29 0x31949350954090629541504195b054b0b9409264504154b042b0b4509062504154b0b460b4109264546360b250b142b0b260b160b430b130b410) = box27034_10_gram131_run0 :=
  box27034_10_gram131_run0_eq

def box27034_10_gram131 : Tree 12 := .close 29 0x31949350954090629541504195b054b0b9409264504154b042b0b4509062504154b0b460b4109264546360b250b142b0b260b160b430b130b410
private theorem box27034_10_gram131_checked : box27034_10_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram129_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram131_run (by decide +kernel)

def box27034_10_gram129 : Tree 12 := .split 7 0x42102160614061436340631061b0 0 11 (-3154086214724) box27034_10_gram130 box27034_10_gram131
private theorem box27034_10_gram129_checked : box27034_10_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram127_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram129_run box27034_10_gram129_left_eq box27034_10_gram129_right_eq box27034_10_gram130_checked box27034_10_gram131_checked

def box27034_10_gram127 : Tree 12 := .split 1 0x4296 0 6 (123144980144010) box27034_10_gram128 box27034_10_gram129
private theorem box27034_10_gram127_checked : box27034_10_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram115_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram127_run box27034_10_gram127_left_eq box27034_10_gram127_right_eq box27034_10_gram128_checked box27034_10_gram129_checked

def box27034_10_gram115 : Tree 12 := .split 4 0x60b261b0b430b410 4 6 (-70267208676881) box27034_10_gram116 box27034_10_gram127
private theorem box27034_10_gram115_checked : box27034_10_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram99_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram115_run box27034_10_gram115_left_eq box27034_10_gram115_right_eq box27034_10_gram116_checked box27034_10_gram127_checked

def box27034_10_gram99 : Tree 12 := .split 0 0x0 0 11 (-26599171140224) box27034_10_gram100 box27034_10_gram115
private theorem box27034_10_gram99_checked : box27034_10_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram81_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram99_run box27034_10_gram99_left_eq box27034_10_gram99_right_eq box27034_10_gram100_checked box27034_10_gram115_checked

def box27034_10_gram81 : Tree 12 := .split 0 0x0 0 6 (90639174289137) box27034_10_gram82 box27034_10_gram99
theorem box27034_10_gram81_checked : box27034_10_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram81_run box27034_10_gram81_left_eq box27034_10_gram81_right_eq box27034_10_gram82_checked box27034_10_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
