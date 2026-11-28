module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram163_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_29_gram187_run0 : Option (Grid 12) := box30328_29_gram187_run0Rows.map Grid.ofRows
private theorem box30328_29_gram187_run0_eq : (box30328_29_gram163_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_29_gram187_run0 := by decide +kernel

private theorem box30328_29_gram187_run : box30328_29_gram163_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_29_gram187_run0 :=
  box30328_29_gram187_run0_eq

private def box30328_29_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram187_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram187_left : Option (Grid 12) := box30328_29_gram187_leftRows.map Grid.ofRows
private theorem box30328_29_gram187_left_eq : splitChild? row30328Orientation.signs box30328_29_gram187_run0 0 0 0 5 (96827986068339) false = box30328_29_gram187_left := by decide +kernel

private def box30328_29_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram187_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram187_right : Option (Grid 12) := box30328_29_gram187_rightRows.map Grid.ofRows
private theorem box30328_29_gram187_right_eq : splitChild? row30328Orientation.signs box30328_29_gram187_run0 0 0 0 5 (96827986068339) true = box30328_29_gram187_right := by decide +kernel

private def box30328_29_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram187_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram188_run0 : Option (Grid 12) := box30328_29_gram188_run0Rows.map Grid.ofRows
private theorem box30328_29_gram188_run0_eq : (box30328_29_gram187_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram188_run0 := by decide +kernel

private theorem box30328_29_gram188_run : box30328_29_gram187_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram188_run0 :=
  box30328_29_gram188_run0_eq

private def box30328_29_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram188_run0 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram188_left : Option (Grid 12) := box30328_29_gram188_leftRows.map Grid.ofRows
private theorem box30328_29_gram188_left_eq : splitChild? row30328Orientation.signs box30328_29_gram188_run0 0 0 0 7 (141828560338006) false = box30328_29_gram188_left := by decide +kernel

private def box30328_29_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram188_run0 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram188_right : Option (Grid 12) := box30328_29_gram188_rightRows.map Grid.ofRows
private theorem box30328_29_gram188_right_eq : splitChild? row30328Orientation.signs box30328_29_gram188_run0 0 0 0 7 (141828560338006) true = box30328_29_gram188_right := by decide +kernel

private def box30328_29_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram188_left.bind (run row30328Orientation.signs 5 0x532053a7a372a0723270))).map Grid.toRows)
private def box30328_29_gram189_run0 : Option (Grid 12) := box30328_29_gram189_run0Rows.map Grid.ofRows
private theorem box30328_29_gram189_run0_eq : (box30328_29_gram188_left.bind (run row30328Orientation.signs 5 0x532053a7a372a0723270)) = box30328_29_gram189_run0 := by decide +kernel

private theorem box30328_29_gram189_run : box30328_29_gram188_left.bind (run row30328Orientation.signs 5 0x532053a7a372a0723270) = box30328_29_gram189_run0 :=
  box30328_29_gram189_run0_eq

private def box30328_29_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram189_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram189_left : Option (Grid 12) := box30328_29_gram189_leftRows.map Grid.ofRows
private theorem box30328_29_gram189_left_eq : splitChild? row30328Orientation.signs box30328_29_gram189_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram189_left := by decide +kernel

private def box30328_29_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram189_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram189_right : Option (Grid 12) := box30328_29_gram189_rightRows.map Grid.ofRows
private theorem box30328_29_gram189_right_eq : splitChild? row30328Orientation.signs box30328_29_gram189_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram189_right := by decide +kernel

private def box30328_29_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram189_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_29_gram190_run0 : Option (Grid 12) := box30328_29_gram190_run0Rows.map Grid.ofRows
private theorem box30328_29_gram190_run0_eq : (box30328_29_gram189_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_29_gram190_run0 := by decide +kernel

private theorem box30328_29_gram190_run : box30328_29_gram189_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_29_gram190_run0 :=
  box30328_29_gram190_run0_eq

private def box30328_29_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram190_run0 0 0 0 5 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram190_left : Option (Grid 12) := box30328_29_gram190_leftRows.map Grid.ofRows
private theorem box30328_29_gram190_left_eq : splitChild? row30328Orientation.signs box30328_29_gram190_run0 0 0 0 5 (85577842500922) false = box30328_29_gram190_left := by decide +kernel

private def box30328_29_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram190_run0 0 0 0 5 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram190_right : Option (Grid 12) := box30328_29_gram190_rightRows.map Grid.ofRows
private theorem box30328_29_gram190_right_eq : splitChild? row30328Orientation.signs box30328_29_gram190_run0 0 0 0 5 (85577842500922) true = box30328_29_gram190_right := by decide +kernel

private theorem box30328_29_gram191_run : box30328_29_gram190_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram190_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram190_left

private def box30328_29_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram190_left 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram191_left : Option (Grid 12) := box30328_29_gram191_leftRows.map Grid.ofRows
private theorem box30328_29_gram191_left_eq : splitChild? row30328Orientation.signs box30328_29_gram190_left 0 0 0 7 (130578416770589) false = box30328_29_gram191_left := by decide +kernel

private def box30328_29_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram190_left 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram191_right : Option (Grid 12) := box30328_29_gram191_rightRows.map Grid.ofRows
private theorem box30328_29_gram191_right_eq : splitChild? row30328Orientation.signs box30328_29_gram190_left 0 0 0 7 (130578416770589) true = box30328_29_gram191_right := by decide +kernel

private def box30328_29_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram191_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250))).map Grid.toRows)
private def box30328_29_gram192_run0 : Option (Grid 12) := box30328_29_gram192_run0Rows.map Grid.ofRows
private theorem box30328_29_gram192_run0_eq : (box30328_29_gram191_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250)) = box30328_29_gram192_run0 := by decide +kernel

private theorem box30328_29_gram192_run : box30328_29_gram191_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250) = box30328_29_gram192_run0 :=
  box30328_29_gram192_run0_eq

def box30328_29_gram192 : Tree 12 := .close 5 0xa075a072a052a2707250
private theorem box30328_29_gram192_checked : box30328_29_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram191_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram192_run (by decide +kernel)

private def box30328_29_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram191_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_29_gram193_run0 : Option (Grid 12) := box30328_29_gram193_run0Rows.map Grid.ofRows
private theorem box30328_29_gram193_run0_eq : (box30328_29_gram191_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_29_gram193_run0 := by decide +kernel

private theorem box30328_29_gram193_run : box30328_29_gram191_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_29_gram193_run0 :=
  box30328_29_gram193_run0_eq

def box30328_29_gram193 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_29_gram193_checked : box30328_29_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram191_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram193_run (by decide +kernel)

def box30328_29_gram191 : Tree 12 := .split 0 0x0 0 7 (130578416770589) box30328_29_gram192 box30328_29_gram193
private theorem box30328_29_gram191_checked : box30328_29_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram190_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram191_run box30328_29_gram191_left_eq box30328_29_gram191_right_eq box30328_29_gram192_checked box30328_29_gram193_checked

private def box30328_29_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram190_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_29_gram194_run0 : Option (Grid 12) := box30328_29_gram194_run0Rows.map Grid.ofRows
private theorem box30328_29_gram194_run0_eq : (box30328_29_gram190_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_29_gram194_run0 := by decide +kernel

private theorem box30328_29_gram194_run : box30328_29_gram190_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_29_gram194_run0 :=
  box30328_29_gram194_run0_eq

private def box30328_29_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram194_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram194_left : Option (Grid 12) := box30328_29_gram194_leftRows.map Grid.ofRows
private theorem box30328_29_gram194_left_eq : splitChild? row30328Orientation.signs box30328_29_gram194_run0 0 0 0 7 (130578416770589) false = box30328_29_gram194_left := by decide +kernel

private def box30328_29_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram194_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram194_right : Option (Grid 12) := box30328_29_gram194_rightRows.map Grid.ofRows
private theorem box30328_29_gram194_right_eq : splitChild? row30328Orientation.signs box30328_29_gram194_run0 0 0 0 7 (130578416770589) true = box30328_29_gram194_right := by decide +kernel

private def box30328_29_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram194_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120))).map Grid.toRows)
private def box30328_29_gram195_run0 : Option (Grid 12) := box30328_29_gram195_run0Rows.map Grid.ofRows
private theorem box30328_29_gram195_run0_eq : (box30328_29_gram194_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120)) = box30328_29_gram195_run0 := by decide +kernel

private theorem box30328_29_gram195_run : box30328_29_gram194_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120) = box30328_29_gram195_run0 :=
  box30328_29_gram195_run0_eq

def box30328_29_gram195 : Tree 12 := .close 12 0xb0a5b075b073b3a2a372a072b271a2703270725071507120
private theorem box30328_29_gram195_checked : box30328_29_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram195_run (by decide +kernel)

private def box30328_29_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram194_right.bind (run row30328Orientation.signs 22 0x853053b780b6b0a5a075b073a0726072b3a072a0a370a2708650b0a5b073a07380736572a072607272507230))).map Grid.toRows)
private def box30328_29_gram196_run0 : Option (Grid 12) := box30328_29_gram196_run0Rows.map Grid.ofRows
private theorem box30328_29_gram196_run0_eq : (box30328_29_gram194_right.bind (run row30328Orientation.signs 22 0x853053b780b6b0a5a075b073a0726072b3a072a0a370a2708650b0a5b073a07380736572a072607272507230)) = box30328_29_gram196_run0 := by decide +kernel

private theorem box30328_29_gram196_run : box30328_29_gram194_right.bind (run row30328Orientation.signs 22 0x853053b780b6b0a5a075b073a0726072b3a072a0a370a2708650b0a5b073a07380736572a072607272507230) = box30328_29_gram196_run0 :=
  box30328_29_gram196_run0_eq

def box30328_29_gram196 : Tree 12 := .close 22 0x853053b780b6b0a5a075b073a0726072b3a072a0a370a2708650b0a5b073a07380736572a072607272507230
private theorem box30328_29_gram196_checked : box30328_29_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram194_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram196_run (by decide +kernel)

def box30328_29_gram194 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (130578416770589) box30328_29_gram195 box30328_29_gram196
private theorem box30328_29_gram194_checked : box30328_29_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram190_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram194_run box30328_29_gram194_left_eq box30328_29_gram194_right_eq box30328_29_gram195_checked box30328_29_gram196_checked

def box30328_29_gram190 : Tree 12 := .split 1 0xba75 0 5 (85577842500922) box30328_29_gram191 box30328_29_gram194
private theorem box30328_29_gram190_checked : box30328_29_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram189_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram190_run box30328_29_gram190_left_eq box30328_29_gram190_right_eq box30328_29_gram191_checked box30328_29_gram194_checked

private def box30328_29_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram189_right.bind (run row30328Orientation.signs 13 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b073b3a7b3a5ba75))).map Grid.toRows)
private def box30328_29_gram197_run0 : Option (Grid 12) := box30328_29_gram197_run0Rows.map Grid.ofRows
private theorem box30328_29_gram197_run0_eq : (box30328_29_gram189_right.bind (run row30328Orientation.signs 13 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b073b3a7b3a5ba75)) = box30328_29_gram197_run0 := by decide +kernel

private theorem box30328_29_gram197_run : box30328_29_gram189_right.bind (run row30328Orientation.signs 13 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b073b3a7b3a5ba75) = box30328_29_gram197_run0 :=
  box30328_29_gram197_run0_eq

def box30328_29_gram197 : Tree 12 := .close 13 0x50b7b0a7a0b5b0a5b075a07272a0b0a7a0b5b073b3a7b3a5ba75
private theorem box30328_29_gram197_checked : box30328_29_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram197_run (by decide +kernel)

def box30328_29_gram189 : Tree 12 := .split 5 0x532053a7a372a0723270 5 7 (-149416916714766) box30328_29_gram190 box30328_29_gram197
private theorem box30328_29_gram189_checked : box30328_29_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram188_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram189_run box30328_29_gram189_left_eq box30328_29_gram189_right_eq box30328_29_gram190_checked box30328_29_gram197_checked

private def box30328_29_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram188_right.bind (run row30328Orientation.signs 20 0xa132865080536572a372a072607253207120312053a772a6a672a372327072a6a0738073a6727230))).map Grid.toRows)
private def box30328_29_gram198_run0 : Option (Grid 12) := box30328_29_gram198_run0Rows.map Grid.ofRows
private theorem box30328_29_gram198_run0_eq : (box30328_29_gram188_right.bind (run row30328Orientation.signs 20 0xa132865080536572a372a072607253207120312053a772a6a672a372327072a6a0738073a6727230)) = box30328_29_gram198_run0 := by decide +kernel

private theorem box30328_29_gram198_run : box30328_29_gram188_right.bind (run row30328Orientation.signs 20 0xa132865080536572a372a072607253207120312053a772a6a672a372327072a6a0738073a6727230) = box30328_29_gram198_run0 :=
  box30328_29_gram198_run0_eq

private def box30328_29_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram198_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram198_left : Option (Grid 12) := box30328_29_gram198_leftRows.map Grid.ofRows
private theorem box30328_29_gram198_left_eq : splitChild? row30328Orientation.signs box30328_29_gram198_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram198_left := by decide +kernel

private def box30328_29_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram198_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram198_right : Option (Grid 12) := box30328_29_gram198_rightRows.map Grid.ofRows
private theorem box30328_29_gram198_right_eq : splitChild? row30328Orientation.signs box30328_29_gram198_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram198_right := by decide +kernel

private def box30328_29_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram198_left.bind (run row30328Orientation.signs 21 0x7063607270627260762063b8b3a56073a37272608650762063b8607386538053637263b853b7b3a5ba75))).map Grid.toRows)
private def box30328_29_gram199_run0 : Option (Grid 12) := box30328_29_gram199_run0Rows.map Grid.ofRows
private theorem box30328_29_gram199_run0_eq : (box30328_29_gram198_left.bind (run row30328Orientation.signs 21 0x7063607270627260762063b8b3a56073a37272608650762063b8607386538053637263b853b7b3a5ba75)) = box30328_29_gram199_run0 := by decide +kernel

private theorem box30328_29_gram199_run : box30328_29_gram198_left.bind (run row30328Orientation.signs 21 0x7063607270627260762063b8b3a56073a37272608650762063b8607386538053637263b853b7b3a5ba75) = box30328_29_gram199_run0 :=
  box30328_29_gram199_run0_eq

def box30328_29_gram199 : Tree 12 := .close 21 0x7063607270627260762063b8b3a56073a37272608650762063b8607386538053637263b853b7b3a5ba75
private theorem box30328_29_gram199_checked : box30328_29_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram198_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram199_run (by decide +kernel)

private def box30328_29_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram198_right.bind (run row30328Orientation.signs 23 0x5086857665736073875386538053705360727632653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_29_gram200_run0 : Option (Grid 12) := box30328_29_gram200_run0Rows.map Grid.ofRows
private theorem box30328_29_gram200_run0_eq : (box30328_29_gram198_right.bind (run row30328Orientation.signs 23 0x5086857665736073875386538053705360727632653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75)) = box30328_29_gram200_run0 := by decide +kernel

private theorem box30328_29_gram200_run : box30328_29_gram198_right.bind (run row30328Orientation.signs 23 0x5086857665736073875386538053705360727632653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75) = box30328_29_gram200_run0 :=
  box30328_29_gram200_run0_eq

def box30328_29_gram200 : Tree 12 := .close 23 0x5086857665736073875386538053705360727632653263a032505320321063b8a3b753b731b7b3a7b3a571a5ba75
private theorem box30328_29_gram200_checked : box30328_29_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram198_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram200_run (by decide +kernel)

def box30328_29_gram198 : Tree 12 := .split 20 0xa132865080536572a372a072607253207120312053a772a6a672a372327072a6a0738073a6727230 5 7 (-149416916714766) box30328_29_gram199 box30328_29_gram200
private theorem box30328_29_gram198_checked : box30328_29_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram188_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram198_run box30328_29_gram198_left_eq box30328_29_gram198_right_eq box30328_29_gram199_checked box30328_29_gram200_checked

def box30328_29_gram188 : Tree 12 := .split 1 0x2150 0 7 (141828560338006) box30328_29_gram189 box30328_29_gram198
private theorem box30328_29_gram188_checked : box30328_29_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram187_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram188_run box30328_29_gram188_left_eq box30328_29_gram188_right_eq box30328_29_gram189_checked box30328_29_gram198_checked

private theorem box30328_29_gram201_run : box30328_29_gram187_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram187_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram187_right

private def box30328_29_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram187_right 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram201_left : Option (Grid 12) := box30328_29_gram201_leftRows.map Grid.ofRows
private theorem box30328_29_gram201_left_eq : splitChild? row30328Orientation.signs box30328_29_gram187_right 0 0 0 7 (141828560338006) false = box30328_29_gram201_left := by decide +kernel

private def box30328_29_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram187_right 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram201_right : Option (Grid 12) := box30328_29_gram201_rightRows.map Grid.ofRows
private theorem box30328_29_gram201_right_eq : splitChild? row30328Orientation.signs box30328_29_gram187_right 0 0 0 7 (141828560338006) true = box30328_29_gram201_right := by decide +kernel

private def box30328_29_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram201_left.bind (run row30328Orientation.signs 3 0xa372a0723270))).map Grid.toRows)
private def box30328_29_gram202_run0 : Option (Grid 12) := box30328_29_gram202_run0Rows.map Grid.ofRows
private theorem box30328_29_gram202_run0_eq : (box30328_29_gram201_left.bind (run row30328Orientation.signs 3 0xa372a0723270)) = box30328_29_gram202_run0 := by decide +kernel

private theorem box30328_29_gram202_run : box30328_29_gram201_left.bind (run row30328Orientation.signs 3 0xa372a0723270) = box30328_29_gram202_run0 :=
  box30328_29_gram202_run0_eq

private def box30328_29_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram202_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram202_left : Option (Grid 12) := box30328_29_gram202_leftRows.map Grid.ofRows
private theorem box30328_29_gram202_left_eq : splitChild? row30328Orientation.signs box30328_29_gram202_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram202_left := by decide +kernel

private def box30328_29_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram202_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram202_right : Option (Grid 12) := box30328_29_gram202_rightRows.map Grid.ofRows
private theorem box30328_29_gram202_right_eq : splitChild? row30328Orientation.signs box30328_29_gram202_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram202_right := by decide +kernel

private def box30328_29_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram202_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram203_run0 : Option (Grid 12) := box30328_29_gram203_run0Rows.map Grid.ofRows
private theorem box30328_29_gram203_run0_eq : (box30328_29_gram202_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_29_gram203_run0 := by decide +kernel

private theorem box30328_29_gram203_run : box30328_29_gram202_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_29_gram203_run0 :=
  box30328_29_gram203_run0_eq

private def box30328_29_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram203_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram203_left : Option (Grid 12) := box30328_29_gram203_leftRows.map Grid.ofRows
private theorem box30328_29_gram203_left_eq : splitChild? row30328Orientation.signs box30328_29_gram203_run0 0 0 0 5 (108078129635756) false = box30328_29_gram203_left := by decide +kernel

private def box30328_29_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram203_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram203_right : Option (Grid 12) := box30328_29_gram203_rightRows.map Grid.ofRows
private theorem box30328_29_gram203_right_eq : splitChild? row30328Orientation.signs box30328_29_gram203_run0 0 0 0 5 (108078129635756) true = box30328_29_gram203_right := by decide +kernel

private def box30328_29_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram203_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_29_gram204_run0 : Option (Grid 12) := box30328_29_gram204_run0Rows.map Grid.ofRows
private theorem box30328_29_gram204_run0_eq : (box30328_29_gram203_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_29_gram204_run0 := by decide +kernel

private theorem box30328_29_gram204_run : box30328_29_gram203_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_29_gram204_run0 :=
  box30328_29_gram204_run0_eq

private def box30328_29_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram204_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram204_left : Option (Grid 12) := box30328_29_gram204_leftRows.map Grid.ofRows
private theorem box30328_29_gram204_left_eq : splitChild? row30328Orientation.signs box30328_29_gram204_run0 0 0 0 7 (130578416770589) false = box30328_29_gram204_left := by decide +kernel

private def box30328_29_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram204_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram204_right : Option (Grid 12) := box30328_29_gram204_rightRows.map Grid.ofRows
private theorem box30328_29_gram204_right_eq : splitChild? row30328Orientation.signs box30328_29_gram204_run0 0 0 0 7 (130578416770589) true = box30328_29_gram204_right := by decide +kernel

private def box30328_29_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram204_left.bind (run row30328Orientation.signs 32 0x60b56583b073865363726072b35276b15370865072505320321053b731b7b3a5b1a5a175a37261726072725132707150532071203120721053a771a5a175a17272a032707120))).map Grid.toRows)
private def box30328_29_gram205_run0 : Option (Grid 12) := box30328_29_gram205_run0Rows.map Grid.ofRows
private theorem box30328_29_gram205_run0_eq : (box30328_29_gram204_left.bind (run row30328Orientation.signs 32 0x60b56583b073865363726072b35276b15370865072505320321053b731b7b3a5b1a5a175a37261726072725132707150532071203120721053a771a5a175a17272a032707120)) = box30328_29_gram205_run0 := by decide +kernel

private def box30328_29_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram205_run0.bind (run row30328Orientation.signs 3 0x60b56583b073))).map Grid.toRows)
private def box30328_29_gram205_run32 : Option (Grid 12) := box30328_29_gram205_run32Rows.map Grid.ofRows
private theorem box30328_29_gram205_run32_eq : (box30328_29_gram205_run0.bind (run row30328Orientation.signs 3 0x60b56583b073)) = box30328_29_gram205_run32 := by decide +kernel

private theorem box30328_29_gram205_run : box30328_29_gram204_left.bind (run row30328Orientation.signs 35 0x60b56583b073865363726072b35276b15370865072505320321053b731b7b3a5b1a5a175a37261726072725132707150532071203120721053a771a5a175a17272a032707120) = box30328_29_gram205_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x60b56583b073865363726072b35276b15370865072505320321053b731b7b3a5b1a5a175a37261726072725132707150532071203120721053a771a5a175a17272a032707120 box30328_29_gram205_run0_eq (box30328_29_gram205_run32_eq)

def box30328_29_gram205 : Tree 12 := .close 35 0x60b56583b073865363726072b35276b15370865072505320321053b731b7b3a5b1a5a175a37261726072725132707150532071203120721053a771a5a175a17272a032707120
private theorem box30328_29_gram205_checked : box30328_29_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram204_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram205_run (by decide +kernel)

private def box30328_29_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram204_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3758653637231505320321063b853b731b7b3a5b1a571a5a175a372a17272a0865053207120312053a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_29_gram206_run0 : Option (Grid 12) := box30328_29_gram206_run0Rows.map Grid.ofRows
private theorem box30328_29_gram206_run0_eq : (box30328_29_gram204_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3758653637231505320321063b853b731b7b3a5b1a571a5a175a372a17272a0865053207120312053a7a07380736572a372a072607232707230)) = box30328_29_gram206_run0 := by decide +kernel

private theorem box30328_29_gram206_run : box30328_29_gram204_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3758653637231505320321063b853b731b7b3a5b1a571a5a175a372a17272a0865053207120312053a7a07380736572a372a072607232707230) = box30328_29_gram206_run0 :=
  box30328_29_gram206_run0_eq

def box30328_29_gram206 : Tree 12 := .close 32 0x7632321063b8b3758653637231505320321063b853b731b7b3a5b1a571a5a175a372a17272a0865053207120312053a7a07380736572a372a072607232707230
private theorem box30328_29_gram206_checked : box30328_29_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram206_run (by decide +kernel)

def box30328_29_gram204 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (130578416770589) box30328_29_gram205 box30328_29_gram206
private theorem box30328_29_gram204_checked : box30328_29_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram203_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram204_run box30328_29_gram204_left_eq box30328_29_gram204_right_eq box30328_29_gram205_checked box30328_29_gram206_checked

private def box30328_29_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram203_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_29_gram207_run0 : Option (Grid 12) := box30328_29_gram207_run0Rows.map Grid.ofRows
private theorem box30328_29_gram207_run0_eq : (box30328_29_gram203_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_29_gram207_run0 := by decide +kernel

private theorem box30328_29_gram207_run : box30328_29_gram203_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_29_gram207_run0 :=
  box30328_29_gram207_run0_eq

private def box30328_29_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram207_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram207_left : Option (Grid 12) := box30328_29_gram207_leftRows.map Grid.ofRows
private theorem box30328_29_gram207_left_eq : splitChild? row30328Orientation.signs box30328_29_gram207_run0 0 0 0 7 (130578416770589) false = box30328_29_gram207_left := by decide +kernel

private def box30328_29_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram207_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram207_right : Option (Grid 12) := box30328_29_gram207_rightRows.map Grid.ofRows
private theorem box30328_29_gram207_right_eq : splitChild? row30328Orientation.signs box30328_29_gram207_run0 0 0 0 7 (130578416770589) true = box30328_29_gram207_right := by decide +kernel

private def box30328_29_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram207_left.bind (run row30328Orientation.signs 32 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a05320b210321053b731b7b073a0726072b3a07210b1a571a5a175b0736572a372a072b052b271b3a072a032707210b0a771a5a372a172a07272a0327072507120))).map Grid.toRows)
private def box30328_29_gram208_run0 : Option (Grid 12) := box30328_29_gram208_run0Rows.map Grid.ofRows
private theorem box30328_29_gram208_run0_eq : (box30328_29_gram207_left.bind (run row30328Orientation.signs 32 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a05320b210321053b731b7b073a0726072b3a07210b1a571a5a175b0736572a372a072b052b271b3a072a032707210b0a771a5a372a172a07272a0327072507120)) = box30328_29_gram208_run0 := by decide +kernel

private def box30328_29_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram208_run0.bind (run row30328Orientation.signs 32 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a0))).map Grid.toRows)
private def box30328_29_gram208_run32 : Option (Grid 12) := box30328_29_gram208_run32Rows.map Grid.ofRows
private theorem box30328_29_gram208_run32_eq : (box30328_29_gram208_run0.bind (run row30328Orientation.signs 32 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a0)) = box30328_29_gram208_run32 := by decide +kernel

private def box30328_29_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram208_run32.bind (run row30328Orientation.signs 4 0x312032a772868276))).map Grid.toRows)
private def box30328_29_gram208_run64 : Option (Grid 12) := box30328_29_gram208_run64Rows.map Grid.ofRows
private theorem box30328_29_gram208_run64_eq : (box30328_29_gram208_run32.bind (run row30328Orientation.signs 4 0x312032a772868276)) = box30328_29_gram208_run64 := by decide +kernel

private theorem box30328_29_gram208_run : box30328_29_gram207_left.bind (run row30328Orientation.signs 68 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a05320b210321053b731b7b073a0726072b3a07210b1a571a5a175b0736572a372a072b052b271b3a072a032707210b0a771a5a372a172a07272a0327072507120) = box30328_29_gram208_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a05320b210321053b731b7b073a0726072b3a07210b1a571a5a175b0736572a372a072b052b271b3a072a032707210b0a771a5a372a172a07272a0327072507120 box30328_29_gram208_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a0 box30328_29_gram208_run32_eq (box30328_29_gram208_run64_eq))

def box30328_29_gram208 : Tree 12 := .close 68 0x312032a77286827676b58765658387538253a372637286b065b072a0865031505320321053b7b073a2538053a372b35265b0315082305320321053b731b7b3a5b073a372b052b3a05320b210321053b731b7b073a0726072b3a07210b1a571a5a175b0736572a372a072b052b271b3a072a032707210b0a771a5a372a172a07272a0327072507120
private theorem box30328_29_gram208_checked : box30328_29_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram208_run (by decide +kernel)

private def box30328_29_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram207_right.bind (run row30328Orientation.signs 32 0x7632321063b88653b370637031505320321063b853b731b7b0736072b052b3a072a08650b210b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a07380736372a072327072507230))).map Grid.toRows)
private def box30328_29_gram209_run0 : Option (Grid 12) := box30328_29_gram209_run0Rows.map Grid.ofRows
private theorem box30328_29_gram209_run0_eq : (box30328_29_gram207_right.bind (run row30328Orientation.signs 32 0x7632321063b88653b370637031505320321063b853b731b7b0736072b052b3a072a08650b210b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a07380736372a072327072507230)) = box30328_29_gram209_run0 := by decide +kernel

private def box30328_29_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram209_run0.bind (run row30328Orientation.signs 8 0x7632321063b88653b370637031505320))).map Grid.toRows)
private def box30328_29_gram209_run32 : Option (Grid 12) := box30328_29_gram209_run32Rows.map Grid.ofRows
private theorem box30328_29_gram209_run32_eq : (box30328_29_gram209_run0.bind (run row30328Orientation.signs 8 0x7632321063b88653b370637031505320)) = box30328_29_gram209_run32 := by decide +kernel

private theorem box30328_29_gram209_run : box30328_29_gram207_right.bind (run row30328Orientation.signs 40 0x7632321063b88653b370637031505320321063b853b731b7b0736072b052b3a072a08650b210b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a07380736372a072327072507230) = box30328_29_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7632321063b88653b370637031505320321063b853b731b7b0736072b052b3a072a08650b210b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a07380736372a072327072507230 box30328_29_gram209_run0_eq (box30328_29_gram209_run32_eq)

def box30328_29_gram209 : Tree 12 := .close 40 0x7632321063b88653b370637031505320321063b853b731b7b0736072b052b3a072a08650b210b1a571a5a175b073b3a26572a372a172a0726072b05272a07120b2a7a07380736372a072327072507230
private theorem box30328_29_gram209_checked : box30328_29_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram209_run (by decide +kernel)

def box30328_29_gram207 : Tree 12 := .split 3 0x3120b0522150 0 7 (130578416770589) box30328_29_gram208 box30328_29_gram209
private theorem box30328_29_gram207_checked : box30328_29_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram207_run box30328_29_gram207_left_eq box30328_29_gram207_right_eq box30328_29_gram208_checked box30328_29_gram209_checked

def box30328_29_gram203 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (108078129635756) box30328_29_gram204 box30328_29_gram207
private theorem box30328_29_gram203_checked : box30328_29_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram202_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram203_run box30328_29_gram203_left_eq box30328_29_gram203_right_eq box30328_29_gram204_checked box30328_29_gram207_checked

private def box30328_29_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram202_right.bind (run row30328Orientation.signs 5 0x71a5b3a753a7a1b5ba75))).map Grid.toRows)
private def box30328_29_gram210_run0 : Option (Grid 12) := box30328_29_gram210_run0Rows.map Grid.ofRows
private theorem box30328_29_gram210_run0_eq : (box30328_29_gram202_right.bind (run row30328Orientation.signs 5 0x71a5b3a753a7a1b5ba75)) = box30328_29_gram210_run0 := by decide +kernel

private theorem box30328_29_gram210_run : box30328_29_gram202_right.bind (run row30328Orientation.signs 5 0x71a5b3a753a7a1b5ba75) = box30328_29_gram210_run0 :=
  box30328_29_gram210_run0_eq

private def box30328_29_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram210_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram210_left : Option (Grid 12) := box30328_29_gram210_leftRows.map Grid.ofRows
private theorem box30328_29_gram210_left_eq : splitChild? row30328Orientation.signs box30328_29_gram210_run0 0 0 0 5 (108078129635756) false = box30328_29_gram210_left := by decide +kernel

private def box30328_29_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram210_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram210_right : Option (Grid 12) := box30328_29_gram210_rightRows.map Grid.ofRows
private theorem box30328_29_gram210_right_eq : splitChild? row30328Orientation.signs box30328_29_gram210_run0 0 0 0 5 (108078129635756) true = box30328_29_gram210_right := by decide +kernel

private def box30328_29_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram210_left.bind (run row30328Orientation.signs 22 0x75305320321053b731b7b3a5a3725320321031b7b3a5a37232707210b1a571a5a175a1b77120312021505320))).map Grid.toRows)
private def box30328_29_gram211_run0 : Option (Grid 12) := box30328_29_gram211_run0Rows.map Grid.ofRows
private theorem box30328_29_gram211_run0_eq : (box30328_29_gram210_left.bind (run row30328Orientation.signs 22 0x75305320321053b731b7b3a5a3725320321031b7b3a5a37232707210b1a571a5a175a1b77120312021505320)) = box30328_29_gram211_run0 := by decide +kernel

private theorem box30328_29_gram211_run : box30328_29_gram210_left.bind (run row30328Orientation.signs 22 0x75305320321053b731b7b3a5a3725320321031b7b3a5a37232707210b1a571a5a175a1b77120312021505320) = box30328_29_gram211_run0 :=
  box30328_29_gram211_run0_eq

def box30328_29_gram211 : Tree 12 := .close 22 0x75305320321053b731b7b3a5a3725320321031b7b3a5a37232707210b1a571a5a175a1b77120312021505320
private theorem box30328_29_gram211_checked : box30328_29_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram211_run (by decide +kernel)

private def box30328_29_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram210_right.bind (run row30328Orientation.signs 7 0x721071a5a17571a5a1b771202150))).map Grid.toRows)
private def box30328_29_gram212_run0 : Option (Grid 12) := box30328_29_gram212_run0Rows.map Grid.ofRows
private theorem box30328_29_gram212_run0_eq : (box30328_29_gram210_right.bind (run row30328Orientation.signs 7 0x721071a5a17571a5a1b771202150)) = box30328_29_gram212_run0 := by decide +kernel

private theorem box30328_29_gram212_run : box30328_29_gram210_right.bind (run row30328Orientation.signs 7 0x721071a5a17571a5a1b771202150) = box30328_29_gram212_run0 :=
  box30328_29_gram212_run0_eq

private def box30328_29_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram212_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram212_left : Option (Grid 12) := box30328_29_gram212_leftRows.map Grid.ofRows
private theorem box30328_29_gram212_left_eq : splitChild? row30328Orientation.signs box30328_29_gram212_run0 0 0 0 7 (130578416770589) false = box30328_29_gram212_left := by decide +kernel

private def box30328_29_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram212_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram212_right : Option (Grid 12) := box30328_29_gram212_rightRows.map Grid.ofRows
private theorem box30328_29_gram212_right_eq : splitChild? row30328Orientation.signs box30328_29_gram212_run0 0 0 0 7 (130578416770589) true = box30328_29_gram212_right := by decide +kernel

private def box30328_29_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram212_left.bind (run row30328Orientation.signs 3 0x502121707250))).map Grid.toRows)
private def box30328_29_gram213_run0 : Option (Grid 12) := box30328_29_gram213_run0Rows.map Grid.ofRows
private theorem box30328_29_gram213_run0_eq : (box30328_29_gram212_left.bind (run row30328Orientation.signs 3 0x502121707250)) = box30328_29_gram213_run0 := by decide +kernel

private theorem box30328_29_gram213_run : box30328_29_gram212_left.bind (run row30328Orientation.signs 3 0x502121707250) = box30328_29_gram213_run0 :=
  box30328_29_gram213_run0_eq

def box30328_29_gram213 : Tree 12 := .close 3 0x502121707250
private theorem box30328_29_gram213_checked : box30328_29_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram212_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram213_run (by decide +kernel)

private def box30328_29_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram212_right.bind (run row30328Orientation.signs 15 0xa73272a032a0a370a270a32032a7a075a073a372a072a270327072507230))).map Grid.toRows)
private def box30328_29_gram214_run0 : Option (Grid 12) := box30328_29_gram214_run0Rows.map Grid.ofRows
private theorem box30328_29_gram214_run0_eq : (box30328_29_gram212_right.bind (run row30328Orientation.signs 15 0xa73272a032a0a370a270a32032a7a075a073a372a072a270327072507230)) = box30328_29_gram214_run0 := by decide +kernel

private theorem box30328_29_gram214_run : box30328_29_gram212_right.bind (run row30328Orientation.signs 15 0xa73272a032a0a370a270a32032a7a075a073a372a072a270327072507230) = box30328_29_gram214_run0 :=
  box30328_29_gram214_run0_eq

def box30328_29_gram214 : Tree 12 := .close 15 0xa73272a032a0a370a270a32032a7a075a073a372a072a270327072507230
private theorem box30328_29_gram214_checked : box30328_29_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram214_run (by decide +kernel)

def box30328_29_gram212 : Tree 12 := .split 7 0x721071a5a17571a5a1b771202150 0 7 (130578416770589) box30328_29_gram213 box30328_29_gram214
private theorem box30328_29_gram212_checked : box30328_29_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram210_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram212_run box30328_29_gram212_left_eq box30328_29_gram212_right_eq box30328_29_gram213_checked box30328_29_gram214_checked

def box30328_29_gram210 : Tree 12 := .split 5 0x71a5b3a753a7a1b5ba75 0 5 (108078129635756) box30328_29_gram211 box30328_29_gram212
private theorem box30328_29_gram210_checked : box30328_29_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram202_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram210_run box30328_29_gram210_left_eq box30328_29_gram210_right_eq box30328_29_gram211_checked box30328_29_gram212_checked

def box30328_29_gram202 : Tree 12 := .split 3 0xa372a0723270 5 7 (-149416916714766) box30328_29_gram203 box30328_29_gram210
private theorem box30328_29_gram202_checked : box30328_29_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram202_run box30328_29_gram202_left_eq box30328_29_gram202_right_eq box30328_29_gram203_checked box30328_29_gram210_checked

private def box30328_29_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram201_right.bind (run row30328Orientation.signs 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230))).map Grid.toRows)
private def box30328_29_gram215_run0 : Option (Grid 12) := box30328_29_gram215_run0Rows.map Grid.ofRows
private theorem box30328_29_gram215_run0_eq : (box30328_29_gram201_right.bind (run row30328Orientation.signs 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230)) = box30328_29_gram215_run0 := by decide +kernel

private theorem box30328_29_gram215_run : box30328_29_gram201_right.bind (run row30328Orientation.signs 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230) = box30328_29_gram215_run0 :=
  box30328_29_gram215_run0_eq

private def box30328_29_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram215_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram215_left : Option (Grid 12) := box30328_29_gram215_leftRows.map Grid.ofRows
private theorem box30328_29_gram215_left_eq : splitChild? row30328Orientation.signs box30328_29_gram215_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram215_left := by decide +kernel

private def box30328_29_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram215_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram215_right : Option (Grid 12) := box30328_29_gram215_rightRows.map Grid.ofRows
private theorem box30328_29_gram215_right_eq : splitChild? row30328Orientation.signs box30328_29_gram215_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram215_right := by decide +kernel

private def box30328_29_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram215_left.bind (run row30328Orientation.signs 27 0x763063b8b387607386b086508730652063b880b660738653805363b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572))).map Grid.toRows)
private def box30328_29_gram216_run0 : Option (Grid 12) := box30328_29_gram216_run0Rows.map Grid.ofRows
private theorem box30328_29_gram216_run0_eq : (box30328_29_gram215_left.bind (run row30328Orientation.signs 27 0x763063b8b387607386b086508730652063b880b660738653805363b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572)) = box30328_29_gram216_run0 := by decide +kernel

private theorem box30328_29_gram216_run : box30328_29_gram215_left.bind (run row30328Orientation.signs 27 0x763063b8b387607386b086508730652063b880b660738653805363b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572) = box30328_29_gram216_run0 :=
  box30328_29_gram216_run0_eq

def box30328_29_gram216 : Tree 12 := .close 27 0x763063b8b387607386b086508730652063b880b660738653805363b853b7b073b3a063708650b073b3a2b0526052b2a7b2a6ba756572
private theorem box30328_29_gram216_checked : box30328_29_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram216_run (by decide +kernel)

private def box30328_29_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram215_right.bind (run row30328Orientation.signs 13 0x7620607363b8b3a58653865063b8a3b753b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_29_gram217_run0 : Option (Grid 12) := box30328_29_gram217_run0Rows.map Grid.ofRows
private theorem box30328_29_gram217_run0_eq : (box30328_29_gram215_right.bind (run row30328Orientation.signs 13 0x7620607363b8b3a58653865063b8a3b753b765a7b3a7b3a5ba75)) = box30328_29_gram217_run0 := by decide +kernel

private theorem box30328_29_gram217_run : box30328_29_gram215_right.bind (run row30328Orientation.signs 13 0x7620607363b8b3a58653865063b8a3b753b765a7b3a7b3a5ba75) = box30328_29_gram217_run0 :=
  box30328_29_gram217_run0_eq

def box30328_29_gram217 : Tree 12 := .close 13 0x7620607363b8b3a58653865063b8a3b753b765a7b3a7b3a5ba75
private theorem box30328_29_gram217_checked : box30328_29_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram217_run (by decide +kernel)

def box30328_29_gram215 : Tree 12 := .split 14 0x8650532053a76572a3726372a0726072327072a6a0738073a6727230 5 7 (-149416916714766) box30328_29_gram216 box30328_29_gram217
private theorem box30328_29_gram215_checked : box30328_29_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram215_run box30328_29_gram215_left_eq box30328_29_gram215_right_eq box30328_29_gram216_checked box30328_29_gram217_checked

def box30328_29_gram201 : Tree 12 := .split 0 0x0 0 7 (141828560338006) box30328_29_gram202 box30328_29_gram215
private theorem box30328_29_gram201_checked : box30328_29_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram201_run box30328_29_gram201_left_eq box30328_29_gram201_right_eq box30328_29_gram202_checked box30328_29_gram215_checked

def box30328_29_gram187 : Tree 12 := .split 1 0x65a7 0 5 (96827986068339) box30328_29_gram188 box30328_29_gram201
theorem box30328_29_gram187_checked : box30328_29_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram187_run box30328_29_gram187_left_eq box30328_29_gram187_right_eq box30328_29_gram188_checked box30328_29_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
