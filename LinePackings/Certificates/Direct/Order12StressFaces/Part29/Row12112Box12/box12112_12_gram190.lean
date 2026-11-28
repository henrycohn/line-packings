module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram164_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_12_gram190_run0 : Option (Grid 12) := box12112_12_gram190_run0Rows.map Grid.ofRows
private theorem box12112_12_gram190_run0_eq : (box12112_12_gram164_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_12_gram190_run0 := by decide +kernel

private theorem box12112_12_gram190_run : box12112_12_gram164_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_12_gram190_run0 :=
  box12112_12_gram190_run0_eq

private def box12112_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram190_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram190_left : Option (Grid 12) := box12112_12_gram190_leftRows.map Grid.ofRows
private theorem box12112_12_gram190_left_eq : splitChild? row12112Orientation.signs box12112_12_gram190_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram190_left := by decide +kernel

private def box12112_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram190_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram190_right : Option (Grid 12) := box12112_12_gram190_rightRows.map Grid.ofRows
private theorem box12112_12_gram190_right_eq : splitChild? row12112Orientation.signs box12112_12_gram190_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram190_right := by decide +kernel

private def box12112_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram190_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_12_gram191_run0 : Option (Grid 12) := box12112_12_gram191_run0Rows.map Grid.ofRows
private theorem box12112_12_gram191_run0_eq : (box12112_12_gram190_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_12_gram191_run0 := by decide +kernel

private theorem box12112_12_gram191_run : box12112_12_gram190_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_12_gram191_run0 :=
  box12112_12_gram191_run0_eq

private def box12112_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram191_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram191_left : Option (Grid 12) := box12112_12_gram191_leftRows.map Grid.ofRows
private theorem box12112_12_gram191_left_eq : splitChild? row12112Orientation.signs box12112_12_gram191_run0 0 0 2 3 (34464347539126) false = box12112_12_gram191_left := by decide +kernel

private def box12112_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram191_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram191_right : Option (Grid 12) := box12112_12_gram191_rightRows.map Grid.ofRows
private theorem box12112_12_gram191_right_eq : splitChild? row12112Orientation.signs box12112_12_gram191_run0 0 0 2 3 (34464347539126) true = box12112_12_gram191_right := by decide +kernel

private def box12112_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram191_left.bind (run row12112Orientation.signs 5 0x42108652653251322130))).map Grid.toRows)
private def box12112_12_gram192_run0 : Option (Grid 12) := box12112_12_gram192_run0Rows.map Grid.ofRows
private theorem box12112_12_gram192_run0_eq : (box12112_12_gram191_left.bind (run row12112Orientation.signs 5 0x42108652653251322130)) = box12112_12_gram192_run0 := by decide +kernel

private theorem box12112_12_gram192_run : box12112_12_gram191_left.bind (run row12112Orientation.signs 5 0x42108652653251322130) = box12112_12_gram192_run0 :=
  box12112_12_gram192_run0_eq

private def box12112_12_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram192_run0 0 0 3 6 (2293395587369) false).map Grid.toRows)
private def box12112_12_gram192_left : Option (Grid 12) := box12112_12_gram192_leftRows.map Grid.ofRows
private theorem box12112_12_gram192_left_eq : splitChild? row12112Orientation.signs box12112_12_gram192_run0 0 0 3 6 (2293395587369) false = box12112_12_gram192_left := by decide +kernel

private def box12112_12_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram192_run0 0 0 3 6 (2293395587369) true).map Grid.toRows)
private def box12112_12_gram192_right : Option (Grid 12) := box12112_12_gram192_rightRows.map Grid.ofRows
private theorem box12112_12_gram192_right_eq : splitChild? row12112Orientation.signs box12112_12_gram192_run0 0 0 3 6 (2293395587369) true = box12112_12_gram192_right := by decide +kernel

private def box12112_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram192_left.bind (run row12112Orientation.signs 32 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873b563b26343b2b372b8324251403154baa3b6b563b263726343b2b372425154ba76b3b563b263b372b263b163b3727283b2637263b37676835163863265326132))).map Grid.toRows)
private def box12112_12_gram193_run0 : Option (Grid 12) := box12112_12_gram193_run0Rows.map Grid.ofRows
private theorem box12112_12_gram193_run0_eq : (box12112_12_gram192_left.bind (run row12112Orientation.signs 32 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873b563b26343b2b372b8324251403154baa3b6b563b263726343b2b372425154ba76b3b563b263b372b263b163b3727283b2637263b37676835163863265326132)) = box12112_12_gram193_run0 := by decide +kernel

private def box12112_12_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram193_run0.bind (run row12112Orientation.signs 22 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873))).map Grid.toRows)
private def box12112_12_gram193_run32 : Option (Grid 12) := box12112_12_gram193_run32Rows.map Grid.ofRows
private theorem box12112_12_gram193_run32_eq : (box12112_12_gram193_run0.bind (run row12112Orientation.signs 22 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873)) = box12112_12_gram193_run32 := by decide +kernel

private theorem box12112_12_gram193_run : box12112_12_gram192_left.bind (run row12112Orientation.signs 54 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873b563b26343b2b372b8324251403154baa3b6b563b263726343b2b372425154ba76b3b563b263b372b263b163b3727283b2637263b37676835163863265326132) = box12112_12_gram193_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873b563b26343b2b372b8324251403154baa3b6b563b263726343b2b372425154ba76b3b563b263b372b263b163b3727283b2637263b37676835163863265326132 box12112_12_gram193_run0_eq (box12112_12_gram193_run32_eq)

def box12112_12_gram193 : Tree 12 := .close 54 0xb1a4b432a132a3414310a3b543654031431054ba43b2b372a152b432b13242514031431054baa2b8a8b5b873b563b26343b2b372b8324251403154baa3b6b563b263726343b2b372425154ba76b3b563b263b372b263b163b3727283b2637263b37676835163863265326132
private theorem box12112_12_gram193_checked : box12112_12_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram193_run (by decide +kernel)

private def box12112_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram192_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832425154baa3b6b563b263b163b372b263b372728372637683b2635163865265326132))).map Grid.toRows)
private def box12112_12_gram194_run0 : Option (Grid 12) := box12112_12_gram194_run0Rows.map Grid.ofRows
private theorem box12112_12_gram194_run0_eq : (box12112_12_gram192_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832425154baa3b6b563b263b163b372b263b372728372637683b2635163865265326132)) = box12112_12_gram194_run0 := by decide +kernel

private def box12112_12_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram194_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132))).map Grid.toRows)
private def box12112_12_gram194_run32 : Option (Grid 12) := box12112_12_gram194_run32Rows.map Grid.ofRows
private theorem box12112_12_gram194_run32_eq : (box12112_12_gram194_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132)) = box12112_12_gram194_run32 := by decide +kernel

private theorem box12112_12_gram194_run : box12112_12_gram192_right.bind (run row12112Orientation.signs 36 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832425154baa3b6b563b263b163b372b263b372728372637683b2635163865265326132) = box12112_12_gram194_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832425154baa3b6b563b263b163b372b263b372728372637683b2635163865265326132 box12112_12_gram194_run0_eq (box12112_12_gram194_run32_eq)

def box12112_12_gram194 : Tree 12 := .close 36 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832425154baa3b6b563b263b163b372b263b372728372637683b2635163865265326132
private theorem box12112_12_gram194_checked : box12112_12_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram194_run (by decide +kernel)

def box12112_12_gram192 : Tree 12 := .split 5 0x42108652653251322130 3 6 (2293395587369) box12112_12_gram193 box12112_12_gram194
private theorem box12112_12_gram192_checked : box12112_12_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram192_run box12112_12_gram192_left_eq box12112_12_gram192_right_eq box12112_12_gram193_checked box12112_12_gram194_checked

private def box12112_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram191_right.bind (run row12112Orientation.signs 12 0x72857532728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_12_gram195_run0 : Option (Grid 12) := box12112_12_gram195_run0Rows.map Grid.ofRows
private theorem box12112_12_gram195_run0_eq : (box12112_12_gram191_right.bind (run row12112Orientation.signs 12 0x72857532728575327285752172837263b162613251322130)) = box12112_12_gram195_run0 := by decide +kernel

private theorem box12112_12_gram195_run : box12112_12_gram191_right.bind (run row12112Orientation.signs 12 0x72857532728575327285752172837263b162613251322130) = box12112_12_gram195_run0 :=
  box12112_12_gram195_run0_eq

private def box12112_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram195_run0 0 0 3 6 (2293395587369) false).map Grid.toRows)
private def box12112_12_gram195_left : Option (Grid 12) := box12112_12_gram195_leftRows.map Grid.ofRows
private theorem box12112_12_gram195_left_eq : splitChild? row12112Orientation.signs box12112_12_gram195_run0 0 0 3 6 (2293395587369) false = box12112_12_gram195_left := by decide +kernel

private def box12112_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram195_run0 0 0 3 6 (2293395587369) true).map Grid.toRows)
private def box12112_12_gram195_right : Option (Grid 12) := box12112_12_gram195_rightRows.map Grid.ofRows
private theorem box12112_12_gram195_right_eq : splitChild? row12112Orientation.signs box12112_12_gram195_run0 0 0 3 6 (2293395587369) true = box12112_12_gram195_right := by decide +kernel

private def box12112_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram195_left.bind (run row12112Orientation.signs 4 0xb263936265329271))).map Grid.toRows)
private def box12112_12_gram196_run0 : Option (Grid 12) := box12112_12_gram196_run0Rows.map Grid.ofRows
private theorem box12112_12_gram196_run0_eq : (box12112_12_gram195_left.bind (run row12112Orientation.signs 4 0xb263936265329271)) = box12112_12_gram196_run0 := by decide +kernel

private theorem box12112_12_gram196_run : box12112_12_gram195_left.bind (run row12112Orientation.signs 4 0xb263936265329271) = box12112_12_gram196_run0 :=
  box12112_12_gram196_run0_eq

private def box12112_12_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram196_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram196_left : Option (Grid 12) := box12112_12_gram196_leftRows.map Grid.ofRows
private theorem box12112_12_gram196_left_eq : splitChild? row12112Orientation.signs box12112_12_gram196_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram196_left := by decide +kernel

private def box12112_12_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram196_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram196_right : Option (Grid 12) := box12112_12_gram196_rightRows.map Grid.ofRows
private theorem box12112_12_gram196_right_eq : splitChild? row12112Orientation.signs box12112_12_gram196_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram196_right := by decide +kernel

private def box12112_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram196_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b263b37271327285b2637532b387a19472839183b86386328132))).map Grid.toRows)
private def box12112_12_gram197_run0 : Option (Grid 12) := box12112_12_gram197_run0Rows.map Grid.ofRows
private theorem box12112_12_gram197_run0_eq : (box12112_12_gram196_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b263b37271327285b2637532b387a19472839183b86386328132)) = box12112_12_gram197_run0 := by decide +kernel

private theorem box12112_12_gram197_run : box12112_12_gram196_left.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b263b37271327285b2637532b387a19472839183b86386328132) = box12112_12_gram197_run0 :=
  box12112_12_gram197_run0_eq

def box12112_12_gram197 : Tree 12 := .close 27 0xb1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b263b37271327285b2637532b387a19472839183b86386328132
private theorem box12112_12_gram197_checked : box12112_12_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram197_run (by decide +kernel)

private def box12112_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram196_right.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152a2b1b1a5b172b563b263b372b263b3727132a194728391838132))).map Grid.toRows)
private def box12112_12_gram198_run0 : Option (Grid 12) := box12112_12_gram198_run0Rows.map Grid.ofRows
private theorem box12112_12_gram198_run0_eq : (box12112_12_gram196_right.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152a2b1b1a5b172b563b263b372b263b3727132a194728391838132)) = box12112_12_gram198_run0 := by decide +kernel

private theorem box12112_12_gram198_run : box12112_12_gram196_right.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152a2b1b1a5b172b563b263b372b263b3727132a194728391838132) = box12112_12_gram198_run0 :=
  box12112_12_gram198_run0_eq

def box12112_12_gram198 : Tree 12 := .close 17 0xb1a5b563b372a152a2b1b1a5b172b563b263b372b263b3727132a194728391838132
private theorem box12112_12_gram198_checked : box12112_12_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram198_run (by decide +kernel)

def box12112_12_gram196 : Tree 12 := .split 4 0xb263936265329271 2 8 (-148025120143702) box12112_12_gram197 box12112_12_gram198
private theorem box12112_12_gram196_checked : box12112_12_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram196_run box12112_12_gram196_left_eq box12112_12_gram196_right_eq box12112_12_gram197_checked box12112_12_gram198_checked

private def box12112_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram195_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_12_gram199_run0 : Option (Grid 12) := box12112_12_gram199_run0Rows.map Grid.ofRows
private theorem box12112_12_gram199_run0_eq : (box12112_12_gram195_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_12_gram199_run0 := by decide +kernel

private theorem box12112_12_gram199_run : box12112_12_gram195_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_12_gram199_run0 :=
  box12112_12_gram199_run0_eq

private def box12112_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram199_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram199_left : Option (Grid 12) := box12112_12_gram199_leftRows.map Grid.ofRows
private theorem box12112_12_gram199_left_eq : splitChild? row12112Orientation.signs box12112_12_gram199_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram199_left := by decide +kernel

private def box12112_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram199_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram199_right : Option (Grid 12) := box12112_12_gram199_rightRows.map Grid.ofRows
private theorem box12112_12_gram199_right_eq : splitChild? row12112Orientation.signs box12112_12_gram199_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram199_right := by decide +kernel

private def box12112_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram199_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_12_gram200_run0 : Option (Grid 12) := box12112_12_gram200_run0Rows.map Grid.ofRows
private theorem box12112_12_gram200_run0_eq : (box12112_12_gram199_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132)) = box12112_12_gram200_run0 := by decide +kernel

private theorem box12112_12_gram200_run : box12112_12_gram199_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132) = box12112_12_gram200_run0 :=
  box12112_12_gram200_run0_eq

def box12112_12_gram200 : Tree 12 := .close 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132
private theorem box12112_12_gram200_checked : box12112_12_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram200_run (by decide +kernel)

private def box12112_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram199_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b263b372b1328132))).map Grid.toRows)
private def box12112_12_gram201_run0 : Option (Grid 12) := box12112_12_gram201_run0Rows.map Grid.ofRows
private theorem box12112_12_gram201_run0_eq : (box12112_12_gram199_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b263b372b1328132)) = box12112_12_gram201_run0 := by decide +kernel

private theorem box12112_12_gram201_run : box12112_12_gram199_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b263b372b1328132) = box12112_12_gram201_run0 :=
  box12112_12_gram201_run0_eq

def box12112_12_gram201 : Tree 12 := .close 16 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b263b372b1328132
private theorem box12112_12_gram201_checked : box12112_12_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram201_run (by decide +kernel)

def box12112_12_gram199 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-148025120143702) box12112_12_gram200 box12112_12_gram201
private theorem box12112_12_gram199_checked : box12112_12_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram199_run box12112_12_gram199_left_eq box12112_12_gram199_right_eq box12112_12_gram200_checked box12112_12_gram201_checked

def box12112_12_gram195 : Tree 12 := .split 12 0x72857532728575327285752172837263b162613251322130 3 6 (2293395587369) box12112_12_gram196 box12112_12_gram199
private theorem box12112_12_gram195_checked : box12112_12_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram195_run box12112_12_gram195_left_eq box12112_12_gram195_right_eq box12112_12_gram196_checked box12112_12_gram199_checked

def box12112_12_gram191 : Tree 12 := .split 1 0xa285 2 3 (34464347539126) box12112_12_gram192 box12112_12_gram195
private theorem box12112_12_gram191_checked : box12112_12_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram190_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram191_run box12112_12_gram191_left_eq box12112_12_gram191_right_eq box12112_12_gram192_checked box12112_12_gram195_checked

private def box12112_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram190_right.bind (run row12112Orientation.signs 32 0xa2b8b38776b3b8737263b832b387a8b576b3b873b563b263b387b873b832b263b3875386b873b832b263b37265325386b263b37265325386b173b263b372b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_12_gram202_run0 : Option (Grid 12) := box12112_12_gram202_run0Rows.map Grid.ofRows
private theorem box12112_12_gram202_run0_eq : (box12112_12_gram190_right.bind (run row12112Orientation.signs 32 0xa2b8b38776b3b8737263b832b387a8b576b3b873b563b263b387b873b832b263b3875386b873b832b263b37265325386b263b37265325386b173b263b372b2767683728372638163863276838652)) = box12112_12_gram202_run0 := by decide +kernel

private def box12112_12_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram202_run0.bind (run row12112Orientation.signs 7 0xa2b8b38776b3b8737263b832b387))).map Grid.toRows)
private def box12112_12_gram202_run32 : Option (Grid 12) := box12112_12_gram202_run32Rows.map Grid.ofRows
private theorem box12112_12_gram202_run32_eq : (box12112_12_gram202_run0.bind (run row12112Orientation.signs 7 0xa2b8b38776b3b8737263b832b387)) = box12112_12_gram202_run32 := by decide +kernel

private theorem box12112_12_gram202_run : box12112_12_gram190_right.bind (run row12112Orientation.signs 39 0xa2b8b38776b3b8737263b832b387a8b576b3b873b563b263b387b873b832b263b3875386b873b832b263b37265325386b263b37265325386b173b263b372b2767683728372638163863276838652) = box12112_12_gram202_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa2b8b38776b3b8737263b832b387a8b576b3b873b563b263b387b873b832b263b3875386b873b832b263b37265325386b263b37265325386b173b263b372b2767683728372638163863276838652 box12112_12_gram202_run0_eq (box12112_12_gram202_run32_eq)

private def box12112_12_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram202_run32 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram202_left : Option (Grid 12) := box12112_12_gram202_leftRows.map Grid.ofRows
private theorem box12112_12_gram202_left_eq : splitChild? row12112Orientation.signs box12112_12_gram202_run32 0 0 2 3 (34464347539126) false = box12112_12_gram202_left := by decide +kernel

private def box12112_12_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram202_run32 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram202_right : Option (Grid 12) := box12112_12_gram202_rightRows.map Grid.ofRows
private theorem box12112_12_gram202_right_eq : splitChild? row12112Orientation.signs box12112_12_gram202_run32 0 0 2 3 (34464347539126) true = box12112_12_gram202_right := by decide +kernel

private def box12112_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram202_left.bind (run row12112Orientation.signs 24 0xb1a8a187a8b5a7b5b1a5b873b5637563a15275326532b1325132a2b8b38753867283b873b263b8328632653281322130))).map Grid.toRows)
private def box12112_12_gram203_run0 : Option (Grid 12) := box12112_12_gram203_run0Rows.map Grid.ofRows
private theorem box12112_12_gram203_run0_eq : (box12112_12_gram202_left.bind (run row12112Orientation.signs 24 0xb1a8a187a8b5a7b5b1a5b873b5637563a15275326532b1325132a2b8b38753867283b873b263b8328632653281322130)) = box12112_12_gram203_run0 := by decide +kernel

private theorem box12112_12_gram203_run : box12112_12_gram202_left.bind (run row12112Orientation.signs 24 0xb1a8a187a8b5a7b5b1a5b873b5637563a15275326532b1325132a2b8b38753867283b873b263b8328632653281322130) = box12112_12_gram203_run0 :=
  box12112_12_gram203_run0_eq

def box12112_12_gram203 : Tree 12 := .close 24 0xb1a8a187a8b5a7b5b1a5b873b5637563a15275326532b1325132a2b8b38753867283b873b263b8328632653281322130
private theorem box12112_12_gram203_checked : box12112_12_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram203_run (by decide +kernel)

private def box12112_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram202_right.bind (run row12112Orientation.signs 12 0x21b7b1a57283b563b2637263a1526532b132713251322130))).map Grid.toRows)
private def box12112_12_gram204_run0 : Option (Grid 12) := box12112_12_gram204_run0Rows.map Grid.ofRows
private theorem box12112_12_gram204_run0_eq : (box12112_12_gram202_right.bind (run row12112Orientation.signs 12 0x21b7b1a57283b563b2637263a1526532b132713251322130)) = box12112_12_gram204_run0 := by decide +kernel

private theorem box12112_12_gram204_run : box12112_12_gram202_right.bind (run row12112Orientation.signs 12 0x21b7b1a57283b563b2637263a1526532b132713251322130) = box12112_12_gram204_run0 :=
  box12112_12_gram204_run0_eq

def box12112_12_gram204 : Tree 12 := .close 12 0x21b7b1a57283b563b2637263a1526532b132713251322130
private theorem box12112_12_gram204_checked : box12112_12_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram204_run (by decide +kernel)

def box12112_12_gram202 : Tree 12 := .split 39 0xa2b8b38776b3b8737263b832b387a8b576b3b873b563b263b387b873b832b263b3875386b873b832b263b37265325386b263b37265325386b173b263b372b2767683728372638163863276838652 2 3 (34464347539126) box12112_12_gram203 box12112_12_gram204
private theorem box12112_12_gram202_checked : box12112_12_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram190_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram202_run box12112_12_gram202_left_eq box12112_12_gram202_right_eq box12112_12_gram203_checked box12112_12_gram204_checked

def box12112_12_gram190 : Tree 12 := .split 4 0x5163516265326132 2 8 (-136392300865727) box12112_12_gram191 box12112_12_gram202
theorem box12112_12_gram190_checked : box12112_12_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram164_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram190_run box12112_12_gram190_left_eq box12112_12_gram190_right_eq box12112_12_gram191_checked box12112_12_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
