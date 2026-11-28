module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12587_9_start : Option (Grid 12) := box12587_9_startRows.map Grid.ofRows
private theorem box12587_9_start_eq : (some (angleStart row12587Pattern row12587Cuts (207112806300908, 207482242207841))) = box12587_9_start := by decide +kernel

private def box12587_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_start.bind (run row12587Orientation.signs 18 0x3240439842a5b493984365a2403132104398a265b384b493984343985394a984b3849843))).map Grid.toRows)
private def box12587_9_gram0_run0 : Option (Grid 12) := box12587_9_gram0_run0Rows.map Grid.ofRows
private theorem box12587_9_gram0_run0_eq : (box12587_9_start.bind (run row12587Orientation.signs 18 0x3240439842a5b493984365a2403132104398a265b384b493984343985394a984b3849843)) = box12587_9_gram0_run0 := by decide +kernel

private theorem box12587_9_gram0_run : box12587_9_start.bind (run row12587Orientation.signs 18 0x3240439842a5b493984365a2403132104398a265b384b493984343985394a984b3849843) = box12587_9_gram0_run0 :=
  box12587_9_gram0_run0_eq

private def box12587_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram0_run0 0 0 3 10 (-121893589784175) false).map Grid.toRows)
private def box12587_9_gram0_left : Option (Grid 12) := box12587_9_gram0_leftRows.map Grid.ofRows
private theorem box12587_9_gram0_left_eq : splitChild? row12587Orientation.signs box12587_9_gram0_run0 0 0 3 10 (-121893589784175) false = box12587_9_gram0_left := by decide +kernel

private def box12587_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram0_run0 0 0 3 10 (-121893589784175) true).map Grid.toRows)
private def box12587_9_gram0_right : Option (Grid 12) := box12587_9_gram0_rightRows.map Grid.ofRows
private theorem box12587_9_gram0_right_eq : splitChild? row12587Orientation.signs box12587_9_gram0_run0 0 0 3 10 (-121893589784175) true = box12587_9_gram0_right := by decide +kernel

private def box12587_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram0_left.bind (run row12587Orientation.signs 5 0x64a542a5a26596baa943))).map Grid.toRows)
private def box12587_9_gram1_run0 : Option (Grid 12) := box12587_9_gram1_run0Rows.map Grid.ofRows
private theorem box12587_9_gram1_run0_eq : (box12587_9_gram0_left.bind (run row12587Orientation.signs 5 0x64a542a5a26596baa943)) = box12587_9_gram1_run0 := by decide +kernel

private theorem box12587_9_gram1_run : box12587_9_gram0_left.bind (run row12587Orientation.signs 5 0x64a542a5a26596baa943) = box12587_9_gram1_run0 :=
  box12587_9_gram1_run0_eq

private def box12587_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram1_run0 0 0 3 10 (-164687915996008) false).map Grid.toRows)
private def box12587_9_gram1_left : Option (Grid 12) := box12587_9_gram1_leftRows.map Grid.ofRows
private theorem box12587_9_gram1_left_eq : splitChild? row12587Orientation.signs box12587_9_gram1_run0 0 0 3 10 (-164687915996008) false = box12587_9_gram1_left := by decide +kernel

private def box12587_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram1_run0 0 0 3 10 (-164687915996008) true).map Grid.toRows)
private def box12587_9_gram1_right : Option (Grid 12) := box12587_9_gram1_rightRows.map Grid.ofRows
private theorem box12587_9_gram1_right_eq : splitChild? row12587Orientation.signs box12587_9_gram1_run0 0 0 3 10 (-164687915996008) true = box12587_9_gram1_right := by decide +kernel

private def box12587_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram1_left.bind (run row12587Orientation.signs 32 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073507365a2615287a1708187313240213064b9b49861a7659742a5a26553a4519471838173984391438143a0434031324096ba43a8659795a451a487a3a173a943))).map Grid.toRows)
private def box12587_9_gram2_run0 : Option (Grid 12) := box12587_9_gram2_run0Rows.map Grid.ofRows
private theorem box12587_9_gram2_run0_eq : (box12587_9_gram1_left.bind (run row12587Orientation.signs 32 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073507365a2615287a1708187313240213064b9b49861a7659742a5a26553a4519471838173984391438143a0434031324096ba43a8659795a451a487a3a173a943)) = box12587_9_gram2_run0 := by decide +kernel

private def box12587_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram2_run0.bind (run row12587Orientation.signs 32 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073))).map Grid.toRows)
private def box12587_9_gram2_run32 : Option (Grid 12) := box12587_9_gram2_run32Rows.map Grid.ofRows
private theorem box12587_9_gram2_run32_eq : (box12587_9_gram2_run0.bind (run row12587Orientation.signs 32 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073)) = box12587_9_gram2_run32 := by decide +kernel

private def box12587_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram2_run32.bind (run row12587Orientation.signs 32 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a050736043))).map Grid.toRows)
private def box12587_9_gram2_run64 : Option (Grid 12) := box12587_9_gram2_run64Rows.map Grid.ofRows
private theorem box12587_9_gram2_run64_eq : (box12587_9_gram2_run32.bind (run row12587Orientation.signs 32 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a050736043)) = box12587_9_gram2_run64 := by decide +kernel

private def box12587_9_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram2_run64.bind (run row12587Orientation.signs 23 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a4))).map Grid.toRows)
private def box12587_9_gram2_run96 : Option (Grid 12) := box12587_9_gram2_run96Rows.map Grid.ofRows
private theorem box12587_9_gram2_run96_eq : (box12587_9_gram2_run64.bind (run row12587Orientation.signs 23 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a4)) = box12587_9_gram2_run96 := by decide +kernel

private theorem box12587_9_gram2_run : box12587_9_gram1_left.bind (run row12587Orientation.signs 119 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073507365a2615287a1708187313240213064b9b49861a7659742a5a26553a4519471838173984391438143a0434031324096ba43a8659795a451a487a3a173a943) = box12587_9_gram2_run96 :=
  run_from_eq row12587Orientation.signs 32 87 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073507365a2615287a1708187313240213064b9b49861a7659742a5a26553a4519471838173984391438143a0434031324096ba43a8659795a451a487a3a173a943 box12587_9_gram2_run0_eq (run_from_eq row12587Orientation.signs 32 55 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073 box12587_9_gram2_run32_eq (run_from_eq row12587Orientation.signs 32 23 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a050736043 box12587_9_gram2_run64_eq (box12587_9_gram2_run96_eq)))

def box12587_9_gram2 : Tree 12 := .close 119 0x43a64396937596a495a463a4a6945394a96493646354536263a161a03240643064b9b498a697659740a598a496a495a463a4a964a0545073604353625062605263a161a064306597a05450739543604353625062605263a161a0a0545073604353625062605263a161a05073604353626052643263a161a050735362605263a161a050735362605263a160a161a0324064a542a5a265a073507365a26152605260a170812130a26551a4a173a073507365a2615287a1708187313240213064b9b49861a7659742a5a26553a4519471838173984391438143a0434031324096ba43a8659795a451a487a3a173a943
private theorem box12587_9_gram2_checked : box12587_9_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12587_9_gram2_run (by decide +kernel)

private def box12587_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram1_right.bind (run row12587Orientation.signs 5 0x8193918493a763a787a3))).map Grid.toRows)
private def box12587_9_gram3_run0 : Option (Grid 12) := box12587_9_gram3_run0Rows.map Grid.ofRows
private theorem box12587_9_gram3_run0_eq : (box12587_9_gram1_right.bind (run row12587Orientation.signs 5 0x8193918493a763a787a3)) = box12587_9_gram3_run0 := by decide +kernel

private theorem box12587_9_gram3_run : box12587_9_gram1_right.bind (run row12587Orientation.signs 5 0x8193918493a763a787a3) = box12587_9_gram3_run0 :=
  box12587_9_gram3_run0_eq

private def box12587_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram3_run0 0 0 3 4 (53777430059264) false).map Grid.toRows)
private def box12587_9_gram3_left : Option (Grid 12) := box12587_9_gram3_leftRows.map Grid.ofRows
private theorem box12587_9_gram3_left_eq : splitChild? row12587Orientation.signs box12587_9_gram3_run0 0 0 3 4 (53777430059264) false = box12587_9_gram3_left := by decide +kernel

private def box12587_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram3_run0 0 0 3 4 (53777430059264) true).map Grid.toRows)
private def box12587_9_gram3_right : Option (Grid 12) := box12587_9_gram3_rightRows.map Grid.ofRows
private theorem box12587_9_gram3_right_eq : splitChild? row12587Orientation.signs box12587_9_gram3_run0 0 0 3 4 (53777430059264) true = box12587_9_gram3_right := by decide +kernel

private def box12587_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram3_left.bind (run row12587Orientation.signs 9 0x213070813240b49851949843914381434031))).map Grid.toRows)
private def box12587_9_gram4_run0 : Option (Grid 12) := box12587_9_gram4_run0Rows.map Grid.ofRows
private theorem box12587_9_gram4_run0_eq : (box12587_9_gram3_left.bind (run row12587Orientation.signs 9 0x213070813240b49851949843914381434031)) = box12587_9_gram4_run0 := by decide +kernel

private theorem box12587_9_gram4_run : box12587_9_gram3_left.bind (run row12587Orientation.signs 9 0x213070813240b49851949843914381434031) = box12587_9_gram4_run0 :=
  box12587_9_gram4_run0_eq

private def box12587_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram4_run0 0 0 3 10 (-143290752890092) false).map Grid.toRows)
private def box12587_9_gram4_left : Option (Grid 12) := box12587_9_gram4_leftRows.map Grid.ofRows
private theorem box12587_9_gram4_left_eq : splitChild? row12587Orientation.signs box12587_9_gram4_run0 0 0 3 10 (-143290752890092) false = box12587_9_gram4_left := by decide +kernel

private def box12587_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_9_gram4_run0 0 0 3 10 (-143290752890092) true).map Grid.toRows)
private def box12587_9_gram4_right : Option (Grid 12) := box12587_9_gram4_rightRows.map Grid.ofRows
private theorem box12587_9_gram4_right_eq : splitChild? row12587Orientation.signs box12587_9_gram4_run0 0 0 3 10 (-143290752890092) true = box12587_9_gram4_right := by decide +kernel

private def box12587_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram4_left.bind (run row12587Orientation.signs 32 0x9861863161a06340612040a664a5914365a2605260a164b993a761a76597a26595a450a49184a98371838173a0736152708196ba93a76597968787a3a943a043))).map Grid.toRows)
private def box12587_9_gram5_run0 : Option (Grid 12) := box12587_9_gram5_run0Rows.map Grid.ofRows
private theorem box12587_9_gram5_run0_eq : (box12587_9_gram4_left.bind (run row12587Orientation.signs 32 0x9861863161a06340612040a664a5914365a2605260a164b993a761a76597a26595a450a49184a98371838173a0736152708196ba93a76597968787a3a943a043)) = box12587_9_gram5_run0 := by decide +kernel

private theorem box12587_9_gram5_run : box12587_9_gram4_left.bind (run row12587Orientation.signs 32 0x9861863161a06340612040a664a5914365a2605260a164b993a761a76597a26595a450a49184a98371838173a0736152708196ba93a76597968787a3a943a043) = box12587_9_gram5_run0 :=
  box12587_9_gram5_run0_eq

def box12587_9_gram5 : Tree 12 := .close 32 0x9861863161a06340612040a664a5914365a2605260a164b993a761a76597a26595a450a49184a98371838173a0736152708196ba93a76597968787a3a943a043
private theorem box12587_9_gram5_checked : box12587_9_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12587_9_gram5_run (by decide +kernel)

private def box12587_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram4_right.bind (run row12587Orientation.signs 23 0x6430649898a786a763a7a697a9544063954353626052603264b963a863a76597968795a450a487a3a983a073a043))).map Grid.toRows)
private def box12587_9_gram6_run0 : Option (Grid 12) := box12587_9_gram6_run0Rows.map Grid.ofRows
private theorem box12587_9_gram6_run0_eq : (box12587_9_gram4_right.bind (run row12587Orientation.signs 23 0x6430649898a786a763a7a697a9544063954353626052603264b963a863a76597968795a450a487a3a983a073a043)) = box12587_9_gram6_run0 := by decide +kernel

private theorem box12587_9_gram6_run : box12587_9_gram4_right.bind (run row12587Orientation.signs 23 0x6430649898a786a763a7a697a9544063954353626052603264b963a863a76597968795a450a487a3a983a073a043) = box12587_9_gram6_run0 :=
  box12587_9_gram6_run0_eq

def box12587_9_gram6 : Tree 12 := .close 23 0x6430649898a786a763a7a697a9544063954353626052603264b963a863a76597968795a450a487a3a983a073a043
private theorem box12587_9_gram6_checked : box12587_9_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12587_9_gram6_run (by decide +kernel)

def box12587_9_gram4 : Tree 12 := .split 9 0x213070813240b49851949843914381434031 3 10 (-143290752890092) box12587_9_gram5 box12587_9_gram6
private theorem box12587_9_gram4_checked : box12587_9_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12587_9_gram4_run box12587_9_gram4_left_eq box12587_9_gram4_right_eq box12587_9_gram5_checked box12587_9_gram6_checked

private def box12587_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram3_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_9_gram7_run0 : Option (Grid 12) := box12587_9_gram7_run0Rows.map Grid.ofRows
private theorem box12587_9_gram7_run0_eq : (box12587_9_gram3_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_9_gram7_run0 := by decide +kernel

private theorem box12587_9_gram7_run : box12587_9_gram3_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_9_gram7_run0 :=
  box12587_9_gram7_run0_eq

def box12587_9_gram7 : Tree 12 := .close 2 0x43204031
private theorem box12587_9_gram7_checked : box12587_9_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_9_gram7_run (by decide +kernel)

def box12587_9_gram3 : Tree 12 := .split 5 0x8193918493a763a787a3 3 4 (53777430059264) box12587_9_gram4 box12587_9_gram7
private theorem box12587_9_gram3_checked : box12587_9_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_9_gram3_run box12587_9_gram3_left_eq box12587_9_gram3_right_eq box12587_9_gram4_checked box12587_9_gram7_checked

def box12587_9_gram1 : Tree 12 := .split 5 0x64a542a5a26596baa943 3 10 (-164687915996008) box12587_9_gram2 box12587_9_gram3
private theorem box12587_9_gram1_checked : box12587_9_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_9_gram1_run box12587_9_gram1_left_eq box12587_9_gram1_right_eq box12587_9_gram2_checked box12587_9_gram3_checked

private def box12587_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_9_gram0_right.bind (run row12587Orientation.signs 13 0x93a595a4539495a3a9539543536263a863a76597968787a3a983))).map Grid.toRows)
private def box12587_9_gram8_run0 : Option (Grid 12) := box12587_9_gram8_run0Rows.map Grid.ofRows
private theorem box12587_9_gram8_run0_eq : (box12587_9_gram0_right.bind (run row12587Orientation.signs 13 0x93a595a4539495a3a9539543536263a863a76597968787a3a983)) = box12587_9_gram8_run0 := by decide +kernel

private theorem box12587_9_gram8_run : box12587_9_gram0_right.bind (run row12587Orientation.signs 13 0x93a595a4539495a3a9539543536263a863a76597968787a3a983) = box12587_9_gram8_run0 :=
  box12587_9_gram8_run0_eq

def box12587_9_gram8 : Tree 12 := .close 13 0x93a595a4539495a3a9539543536263a863a76597968787a3a983
private theorem box12587_9_gram8_checked : box12587_9_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_9_gram8_run (by decide +kernel)

def box12587_9_gram0 : Tree 12 := .split 18 0x3240439842a5b493984365a2403132104398a265b384b493984343985394a984b3849843 3 10 (-121893589784175) box12587_9_gram1 box12587_9_gram8
private theorem box12587_9_gram0_checked : box12587_9_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_9_start = true :=
  Tree.checkToFrom_split_eq box12587_9_gram0_run box12587_9_gram0_left_eq box12587_9_gram0_right_eq box12587_9_gram1_checked box12587_9_gram8_checked

def box12587_9 : CoherenceTree 12 := .box box12587_9_gram0

theorem box12587_9_checked : box12587_9.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12587_9_gram0)
    box12587_9_start_eq box12587_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
