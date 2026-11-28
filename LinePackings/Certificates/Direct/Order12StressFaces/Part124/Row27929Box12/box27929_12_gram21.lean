module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds

/-! # Gram checks for row 27929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_12_gram21_run : box27929_12_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram1_right

private def box27929_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram1_right 0 0 3 7 (76002818065444) false).map Grid.toRows)
private def box27929_12_gram21_left : Option (Grid 12) := box27929_12_gram21_leftRows.map Grid.ofRows
private theorem box27929_12_gram21_left_eq : splitChild? row27929Orientation.signs box27929_12_gram1_right 0 0 3 7 (76002818065444) false = box27929_12_gram21_left := by decide +kernel

private def box27929_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram1_right 0 0 3 7 (76002818065444) true).map Grid.toRows)
private def box27929_12_gram21_right : Option (Grid 12) := box27929_12_gram21_rightRows.map Grid.ofRows
private theorem box27929_12_gram21_right_eq : splitChild? row27929Orientation.signs box27929_12_gram1_right 0 0 3 7 (76002818065444) true = box27929_12_gram21_right := by decide +kernel

private def box27929_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram21_left.bind (run row27929Orientation.signs 3 0x9175957375b3))).map Grid.toRows)
private def box27929_12_gram22_run0 : Option (Grid 12) := box27929_12_gram22_run0Rows.map Grid.ofRows
private theorem box27929_12_gram22_run0_eq : (box27929_12_gram21_left.bind (run row27929Orientation.signs 3 0x9175957375b3)) = box27929_12_gram22_run0 := by decide +kernel

private theorem box27929_12_gram22_run : box27929_12_gram21_left.bind (run row27929Orientation.signs 3 0x9175957375b3) = box27929_12_gram22_run0 :=
  box27929_12_gram22_run0_eq

private def box27929_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram22_run0 0 0 0 7 (127855054605375) false).map Grid.toRows)
private def box27929_12_gram22_left : Option (Grid 12) := box27929_12_gram22_leftRows.map Grid.ofRows
private theorem box27929_12_gram22_left_eq : splitChild? row27929Orientation.signs box27929_12_gram22_run0 0 0 0 7 (127855054605375) false = box27929_12_gram22_left := by decide +kernel

private def box27929_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram22_run0 0 0 0 7 (127855054605375) true).map Grid.toRows)
private def box27929_12_gram22_right : Option (Grid 12) := box27929_12_gram22_rightRows.map Grid.ofRows
private theorem box27929_12_gram22_right_eq : splitChild? row27929Orientation.signs box27929_12_gram22_run0 0 0 0 7 (127855054605375) true = box27929_12_gram22_right := by decide +kernel

private def box27929_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram22_left.bind (run row27929Orientation.signs 1 0x7681))).map Grid.toRows)
private def box27929_12_gram23_run0 : Option (Grid 12) := box27929_12_gram23_run0Rows.map Grid.ofRows
private theorem box27929_12_gram23_run0_eq : (box27929_12_gram22_left.bind (run row27929Orientation.signs 1 0x7681)) = box27929_12_gram23_run0 := by decide +kernel

private theorem box27929_12_gram23_run : box27929_12_gram22_left.bind (run row27929Orientation.signs 1 0x7681) = box27929_12_gram23_run0 :=
  box27929_12_gram23_run0_eq

private def box27929_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram23_run0 0 0 3 7 (53843290103756) false).map Grid.toRows)
private def box27929_12_gram23_left : Option (Grid 12) := box27929_12_gram23_leftRows.map Grid.ofRows
private theorem box27929_12_gram23_left_eq : splitChild? row27929Orientation.signs box27929_12_gram23_run0 0 0 3 7 (53843290103756) false = box27929_12_gram23_left := by decide +kernel

private def box27929_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram23_run0 0 0 3 7 (53843290103756) true).map Grid.toRows)
private def box27929_12_gram23_right : Option (Grid 12) := box27929_12_gram23_rightRows.map Grid.ofRows
private theorem box27929_12_gram23_right_eq : splitChild? row27929Orientation.signs box27929_12_gram23_run0 0 0 3 7 (53843290103756) true = box27929_12_gram23_right := by decide +kernel

private def box27929_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram23_left.bind (run row27929Orientation.signs 2 0x64a88673))).map Grid.toRows)
private def box27929_12_gram24_run0 : Option (Grid 12) := box27929_12_gram24_run0Rows.map Grid.ofRows
private theorem box27929_12_gram24_run0_eq : (box27929_12_gram23_left.bind (run row27929Orientation.signs 2 0x64a88673)) = box27929_12_gram24_run0 := by decide +kernel

private theorem box27929_12_gram24_run : box27929_12_gram23_left.bind (run row27929Orientation.signs 2 0x64a88673) = box27929_12_gram24_run0 :=
  box27929_12_gram24_run0_eq

private def box27929_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram24_run0 0 0 0 7 (112738442132953) false).map Grid.toRows)
private def box27929_12_gram24_left : Option (Grid 12) := box27929_12_gram24_leftRows.map Grid.ofRows
private theorem box27929_12_gram24_left_eq : splitChild? row27929Orientation.signs box27929_12_gram24_run0 0 0 0 7 (112738442132953) false = box27929_12_gram24_left := by decide +kernel

private def box27929_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram24_run0 0 0 0 7 (112738442132953) true).map Grid.toRows)
private def box27929_12_gram24_right : Option (Grid 12) := box27929_12_gram24_rightRows.map Grid.ofRows
private theorem box27929_12_gram24_right_eq : splitChild? row27929Orientation.signs box27929_12_gram24_run0 0 0 0 7 (112738442132953) true = box27929_12_gram24_right := by decide +kernel

private theorem box27929_12_gram25_run : box27929_12_gram24_left.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram24_left :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram24_left

private def box27929_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram24_left 0 0 3 7 (42763526122912) false).map Grid.toRows)
private def box27929_12_gram25_left : Option (Grid 12) := box27929_12_gram25_leftRows.map Grid.ofRows
private theorem box27929_12_gram25_left_eq : splitChild? row27929Orientation.signs box27929_12_gram24_left 0 0 3 7 (42763526122912) false = box27929_12_gram25_left := by decide +kernel

private def box27929_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram24_left 0 0 3 7 (42763526122912) true).map Grid.toRows)
private def box27929_12_gram25_right : Option (Grid 12) := box27929_12_gram25_rightRows.map Grid.ofRows
private theorem box27929_12_gram25_right_eq : splitChild? row27929Orientation.signs box27929_12_gram24_left 0 0 3 7 (42763526122912) true = box27929_12_gram25_right := by decide +kernel

private def box27929_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram25_left.bind (run row27929Orientation.signs 32 0xa75475a15471a75154a8a59671a5a17585a4a174a754a79395738573a5969576a375a75475b3a7939573547154a8b387a596a386957675b397838673957375637632857132707130))).map Grid.toRows)
private def box27929_12_gram26_run0 : Option (Grid 12) := box27929_12_gram26_run0Rows.map Grid.ofRows
private theorem box27929_12_gram26_run0_eq : (box27929_12_gram25_left.bind (run row27929Orientation.signs 32 0xa75475a15471a75154a8a59671a5a17585a4a174a754a79395738573a5969576a375a75475b3a7939573547154a8b387a596a386957675b397838673957375637632857132707130)) = box27929_12_gram26_run0 := by decide +kernel

private def box27929_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram26_run0.bind (run row27929Orientation.signs 4 0xa75475a15471a751))).map Grid.toRows)
private def box27929_12_gram26_run32 : Option (Grid 12) := box27929_12_gram26_run32Rows.map Grid.ofRows
private theorem box27929_12_gram26_run32_eq : (box27929_12_gram26_run0.bind (run row27929Orientation.signs 4 0xa75475a15471a751)) = box27929_12_gram26_run32 := by decide +kernel

private theorem box27929_12_gram26_run : box27929_12_gram25_left.bind (run row27929Orientation.signs 36 0xa75475a15471a75154a8a59671a5a17585a4a174a754a79395738573a5969576a375a75475b3a7939573547154a8b387a596a386957675b397838673957375637632857132707130) = box27929_12_gram26_run32 :=
  run_from_eq row27929Orientation.signs 32 4 0xa75475a15471a75154a8a59671a5a17585a4a174a754a79395738573a5969576a375a75475b3a7939573547154a8b387a596a386957675b397838673957375637632857132707130 box27929_12_gram26_run0_eq (box27929_12_gram26_run32_eq)

def box27929_12_gram26 : Tree 12 := .close 36 0xa75475a15471a75154a8a59671a5a17585a4a174a754a79395738573a5969576a375a75475b3a7939573547154a8b387a596a386957675b397838673957375637632857132707130
private theorem box27929_12_gram26_checked : box27929_12_gram26.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram26_run (by decide +kernel)

private def box27929_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram25_right.bind (run row27929Orientation.signs 24 0x71a5a174a75475b3a793a362a2815471219054a8b387a796a596957675b3978395738573827391739073763232707130))).map Grid.toRows)
private def box27929_12_gram27_run0 : Option (Grid 12) := box27929_12_gram27_run0Rows.map Grid.ofRows
private theorem box27929_12_gram27_run0_eq : (box27929_12_gram25_right.bind (run row27929Orientation.signs 24 0x71a5a174a75475b3a793a362a2815471219054a8b387a796a596957675b3978395738573827391739073763232707130)) = box27929_12_gram27_run0 := by decide +kernel

private theorem box27929_12_gram27_run : box27929_12_gram25_right.bind (run row27929Orientation.signs 24 0x71a5a174a75475b3a793a362a2815471219054a8b387a796a596957675b3978395738573827391739073763232707130) = box27929_12_gram27_run0 :=
  box27929_12_gram27_run0_eq

def box27929_12_gram27 : Tree 12 := .close 24 0x71a5a174a75475b3a793a362a2815471219054a8b387a796a596957675b3978395738573827391739073763232707130
private theorem box27929_12_gram27_checked : box27929_12_gram27.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram27_run (by decide +kernel)

def box27929_12_gram25 : Tree 12 := .split 0 0x0 3 7 (42763526122912) box27929_12_gram26 box27929_12_gram27
private theorem box27929_12_gram25_checked : box27929_12_gram25.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram25_run box27929_12_gram25_left_eq box27929_12_gram25_right_eq box27929_12_gram26_checked box27929_12_gram27_checked

private def box27929_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram24_right.bind (run row27929Orientation.signs 3 0x437676323270))).map Grid.toRows)
private def box27929_12_gram28_run0 : Option (Grid 12) := box27929_12_gram28_run0Rows.map Grid.ofRows
private theorem box27929_12_gram28_run0_eq : (box27929_12_gram24_right.bind (run row27929Orientation.signs 3 0x437676323270)) = box27929_12_gram28_run0 := by decide +kernel

private theorem box27929_12_gram28_run : box27929_12_gram24_right.bind (run row27929Orientation.signs 3 0x437676323270) = box27929_12_gram28_run0 :=
  box27929_12_gram28_run0_eq

private def box27929_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram28_run0 0 0 3 7 (42763526122912) false).map Grid.toRows)
private def box27929_12_gram28_left : Option (Grid 12) := box27929_12_gram28_leftRows.map Grid.ofRows
private theorem box27929_12_gram28_left_eq : splitChild? row27929Orientation.signs box27929_12_gram28_run0 0 0 3 7 (42763526122912) false = box27929_12_gram28_left := by decide +kernel

private def box27929_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram28_run0 0 0 3 7 (42763526122912) true).map Grid.toRows)
private def box27929_12_gram28_right : Option (Grid 12) := box27929_12_gram28_rightRows.map Grid.ofRows
private theorem box27929_12_gram28_right_eq : splitChild? row27929Orientation.signs box27929_12_gram28_run0 0 0 3 7 (42763526122912) true = box27929_12_gram28_right := by decide +kernel

private def box27929_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram28_left.bind (run row27929Orientation.signs 31 0xa793a341a596a19661b59573b1324361219061a964a8957661b5a174b673b27391738691b387a796617597839083b1739173617380737632437132707130))).map Grid.toRows)
private def box27929_12_gram29_run0 : Option (Grid 12) := box27929_12_gram29_run0Rows.map Grid.ofRows
private theorem box27929_12_gram29_run0_eq : (box27929_12_gram28_left.bind (run row27929Orientation.signs 31 0xa793a341a596a19661b59573b1324361219061a964a8957661b5a174b673b27391738691b387a796617597839083b1739173617380737632437132707130)) = box27929_12_gram29_run0 := by decide +kernel

private theorem box27929_12_gram29_run : box27929_12_gram28_left.bind (run row27929Orientation.signs 31 0xa793a341a596a19661b59573b1324361219061a964a8957661b5a174b673b27391738691b387a796617597839083b1739173617380737632437132707130) = box27929_12_gram29_run0 :=
  box27929_12_gram29_run0_eq

private def box27929_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram29_run0 0 0 0 7 (120296748369164) false).map Grid.toRows)
private def box27929_12_gram29_left : Option (Grid 12) := box27929_12_gram29_leftRows.map Grid.ofRows
private theorem box27929_12_gram29_left_eq : splitChild? row27929Orientation.signs box27929_12_gram29_run0 0 0 0 7 (120296748369164) false = box27929_12_gram29_left := by decide +kernel

private def box27929_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram29_run0 0 0 0 7 (120296748369164) true).map Grid.toRows)
private def box27929_12_gram29_right : Option (Grid 12) := box27929_12_gram29_rightRows.map Grid.ofRows
private theorem box27929_12_gram29_right_eq : splitChild? row27929Orientation.signs box27929_12_gram29_run0 0 0 0 7 (120296748369164) true = box27929_12_gram29_right := by decide +kernel

private def box27929_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram29_left.bind (run row27929Orientation.signs 11 0x71a661b5a174a754b673b17375637632547132707130))).map Grid.toRows)
private def box27929_12_gram30_run0 : Option (Grid 12) := box27929_12_gram30_run0Rows.map Grid.ofRows
private theorem box27929_12_gram30_run0_eq : (box27929_12_gram29_left.bind (run row27929Orientation.signs 11 0x71a661b5a174a754b673b17375637632547132707130)) = box27929_12_gram30_run0 := by decide +kernel

private theorem box27929_12_gram30_run : box27929_12_gram29_left.bind (run row27929Orientation.signs 11 0x71a661b5a174a754b673b17375637632547132707130) = box27929_12_gram30_run0 :=
  box27929_12_gram30_run0_eq

def box27929_12_gram30 : Tree 12 := .close 11 0x71a661b5a174a754b673b17375637632547132707130
private theorem box27929_12_gram30_checked : box27929_12_gram30.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram30_run (by decide +kernel)

private def box27929_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram29_right.bind (run row27929Orientation.signs 15 0x983181b791a6a19661b5b165a174b673b173917361737632637132707130))).map Grid.toRows)
private def box27929_12_gram31_run0 : Option (Grid 12) := box27929_12_gram31_run0Rows.map Grid.ofRows
private theorem box27929_12_gram31_run0_eq : (box27929_12_gram29_right.bind (run row27929Orientation.signs 15 0x983181b791a6a19661b5b165a174b673b173917361737632637132707130)) = box27929_12_gram31_run0 := by decide +kernel

private theorem box27929_12_gram31_run : box27929_12_gram29_right.bind (run row27929Orientation.signs 15 0x983181b791a6a19661b5b165a174b673b173917361737632637132707130) = box27929_12_gram31_run0 :=
  box27929_12_gram31_run0_eq

def box27929_12_gram31 : Tree 12 := .close 15 0x983181b791a6a19661b5b165a174b673b173917361737632637132707130
private theorem box27929_12_gram31_checked : box27929_12_gram31.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram31_run (by decide +kernel)

def box27929_12_gram29 : Tree 12 := .split 31 0xa793a341a596a19661b59573b1324361219061a964a8957661b5a174b673b27391738691b387a796617597839083b1739173617380737632437132707130 0 7 (120296748369164) box27929_12_gram30 box27929_12_gram31
private theorem box27929_12_gram29_checked : box27929_12_gram29.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram29_run box27929_12_gram29_left_eq box27929_12_gram29_right_eq box27929_12_gram30_checked box27929_12_gram31_checked

private def box27929_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram28_right.bind (run row27929Orientation.signs 21 0x91a6a19661b5a174b67391737632b132219063973297b387a79697839083b27391738073763232707130))).map Grid.toRows)
private def box27929_12_gram32_run0 : Option (Grid 12) := box27929_12_gram32_run0Rows.map Grid.ofRows
private theorem box27929_12_gram32_run0_eq : (box27929_12_gram28_right.bind (run row27929Orientation.signs 21 0x91a6a19661b5a174b67391737632b132219063973297b387a79697839083b27391738073763232707130)) = box27929_12_gram32_run0 := by decide +kernel

private theorem box27929_12_gram32_run : box27929_12_gram28_right.bind (run row27929Orientation.signs 21 0x91a6a19661b5a174b67391737632b132219063973297b387a79697839083b27391738073763232707130) = box27929_12_gram32_run0 :=
  box27929_12_gram32_run0_eq

def box27929_12_gram32 : Tree 12 := .close 21 0x91a6a19661b5a174b67391737632b132219063973297b387a79697839083b27391738073763232707130
private theorem box27929_12_gram32_checked : box27929_12_gram32.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram32_run (by decide +kernel)

def box27929_12_gram28 : Tree 12 := .split 3 0x437676323270 3 7 (42763526122912) box27929_12_gram29 box27929_12_gram32
private theorem box27929_12_gram28_checked : box27929_12_gram28.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram28_run box27929_12_gram28_left_eq box27929_12_gram28_right_eq box27929_12_gram29_checked box27929_12_gram32_checked

def box27929_12_gram24 : Tree 12 := .split 2 0x64a88673 0 7 (112738442132953) box27929_12_gram25 box27929_12_gram28
private theorem box27929_12_gram24_checked : box27929_12_gram24.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram24_run box27929_12_gram24_left_eq box27929_12_gram24_right_eq box27929_12_gram25_checked box27929_12_gram28_checked

private def box27929_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram23_right.bind (run row27929Orientation.signs 11 0x75b321902130b3879783827391736173907332707130))).map Grid.toRows)
private def box27929_12_gram33_run0 : Option (Grid 12) := box27929_12_gram33_run0Rows.map Grid.ofRows
private theorem box27929_12_gram33_run0_eq : (box27929_12_gram23_right.bind (run row27929Orientation.signs 11 0x75b321902130b3879783827391736173907332707130)) = box27929_12_gram33_run0 := by decide +kernel

private theorem box27929_12_gram33_run : box27929_12_gram23_right.bind (run row27929Orientation.signs 11 0x75b321902130b3879783827391736173907332707130) = box27929_12_gram33_run0 :=
  box27929_12_gram33_run0_eq

private def box27929_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram33_run0 0 0 0 7 (112738442132953) false).map Grid.toRows)
private def box27929_12_gram33_left : Option (Grid 12) := box27929_12_gram33_leftRows.map Grid.ofRows
private theorem box27929_12_gram33_left_eq : splitChild? row27929Orientation.signs box27929_12_gram33_run0 0 0 0 7 (112738442132953) false = box27929_12_gram33_left := by decide +kernel

private def box27929_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram33_run0 0 0 0 7 (112738442132953) true).map Grid.toRows)
private def box27929_12_gram33_right : Option (Grid 12) := box27929_12_gram33_rightRows.map Grid.ofRows
private theorem box27929_12_gram33_right_eq : splitChild? row27929Orientation.signs box27929_12_gram33_run0 0 0 0 7 (112738442132953) true = box27929_12_gram33_right := by decide +kernel

private def box27929_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram33_left.bind (run row27929Orientation.signs 18 0x54a8a59695769573a162a2966175a17421909270a796907376329132a281857132707130))).map Grid.toRows)
private def box27929_12_gram34_run0 : Option (Grid 12) := box27929_12_gram34_run0Rows.map Grid.ofRows
private theorem box27929_12_gram34_run0_eq : (box27929_12_gram33_left.bind (run row27929Orientation.signs 18 0x54a8a59695769573a162a2966175a17421909270a796907376329132a281857132707130)) = box27929_12_gram34_run0 := by decide +kernel

private theorem box27929_12_gram34_run : box27929_12_gram33_left.bind (run row27929Orientation.signs 18 0x54a8a59695769573a162a2966175a17421909270a796907376329132a281857132707130) = box27929_12_gram34_run0 :=
  box27929_12_gram34_run0_eq

private def box27929_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram34_run0 0 0 3 7 (64923054084600) false).map Grid.toRows)
private def box27929_12_gram34_left : Option (Grid 12) := box27929_12_gram34_leftRows.map Grid.ofRows
private theorem box27929_12_gram34_left_eq : splitChild? row27929Orientation.signs box27929_12_gram34_run0 0 0 3 7 (64923054084600) false = box27929_12_gram34_left := by decide +kernel

private def box27929_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram34_run0 0 0 3 7 (64923054084600) true).map Grid.toRows)
private def box27929_12_gram34_right : Option (Grid 12) := box27929_12_gram34_rightRows.map Grid.ofRows
private theorem box27929_12_gram34_right_eq : splitChild? row27929Orientation.signs box27929_12_gram34_run0 0 0 3 7 (64923054084600) true = box27929_12_gram34_right := by decide +kernel

private def box27929_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram34_left.bind (run row27929Orientation.signs 11 0xa19797a6a175a174a75475b3978391735471a7417130))).map Grid.toRows)
private def box27929_12_gram35_run0 : Option (Grid 12) := box27929_12_gram35_run0Rows.map Grid.ofRows
private theorem box27929_12_gram35_run0_eq : (box27929_12_gram34_left.bind (run row27929Orientation.signs 11 0xa19797a6a175a174a75475b3978391735471a7417130)) = box27929_12_gram35_run0 := by decide +kernel

private theorem box27929_12_gram35_run : box27929_12_gram34_left.bind (run row27929Orientation.signs 11 0xa19797a6a175a174a75475b3978391735471a7417130) = box27929_12_gram35_run0 :=
  box27929_12_gram35_run0_eq

def box27929_12_gram35 : Tree 12 := .close 11 0xa19797a6a175a174a75475b3978391735471a7417130
private theorem box27929_12_gram35_checked : box27929_12_gram35.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram35_run (by decide +kernel)

private def box27929_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram34_right.bind (run row27929Orientation.signs 17 0xa7545471a751a5969576a18585a4a17475b397839573763285715471537132707130))).map Grid.toRows)
private def box27929_12_gram36_run0 : Option (Grid 12) := box27929_12_gram36_run0Rows.map Grid.ofRows
private theorem box27929_12_gram36_run0_eq : (box27929_12_gram34_right.bind (run row27929Orientation.signs 17 0xa7545471a751a5969576a18585a4a17475b397839573763285715471537132707130)) = box27929_12_gram36_run0 := by decide +kernel

private theorem box27929_12_gram36_run : box27929_12_gram34_right.bind (run row27929Orientation.signs 17 0xa7545471a751a5969576a18585a4a17475b397839573763285715471537132707130) = box27929_12_gram36_run0 :=
  box27929_12_gram36_run0_eq

def box27929_12_gram36 : Tree 12 := .close 17 0xa7545471a751a5969576a18585a4a17475b397839573763285715471537132707130
private theorem box27929_12_gram36_checked : box27929_12_gram36.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram36_run (by decide +kernel)

def box27929_12_gram34 : Tree 12 := .split 18 0x54a8a59695769573a162a2966175a17421909270a796907376329132a281857132707130 3 7 (64923054084600) box27929_12_gram35 box27929_12_gram36
private theorem box27929_12_gram34_checked : box27929_12_gram34.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram34_run box27929_12_gram34_left_eq box27929_12_gram34_right_eq box27929_12_gram35_checked box27929_12_gram36_checked

private def box27929_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram33_right.bind (run row27929Orientation.signs 32 0xa754a7939783a37275325471a7413270713054a8739885b73297a796a596a2965296a196957661b5a174b673957370927632b13221909270913097203297a79652b39083b2738093807390727632a28132707130))).map Grid.toRows)
private def box27929_12_gram37_run0 : Option (Grid 12) := box27929_12_gram37_run0Rows.map Grid.ofRows
private theorem box27929_12_gram37_run0_eq : (box27929_12_gram33_right.bind (run row27929Orientation.signs 32 0xa754a7939783a37275325471a7413270713054a8739885b73297a796a596a2965296a196957661b5a174b673957370927632b13221909270913097203297a79652b39083b2738093807390727632a28132707130)) = box27929_12_gram37_run0 := by decide +kernel

private def box27929_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram37_run0.bind (run row27929Orientation.signs 10 0xa754a7939783a37275325471a7413270713054a8))).map Grid.toRows)
private def box27929_12_gram37_run32 : Option (Grid 12) := box27929_12_gram37_run32Rows.map Grid.ofRows
private theorem box27929_12_gram37_run32_eq : (box27929_12_gram37_run0.bind (run row27929Orientation.signs 10 0xa754a7939783a37275325471a7413270713054a8)) = box27929_12_gram37_run32 := by decide +kernel

private theorem box27929_12_gram37_run : box27929_12_gram33_right.bind (run row27929Orientation.signs 42 0xa754a7939783a37275325471a7413270713054a8739885b73297a796a596a2965296a196957661b5a174b673957370927632b13221909270913097203297a79652b39083b2738093807390727632a28132707130) = box27929_12_gram37_run32 :=
  run_from_eq row27929Orientation.signs 32 10 0xa754a7939783a37275325471a7413270713054a8739885b73297a796a596a2965296a196957661b5a174b673957370927632b13221909270913097203297a79652b39083b2738093807390727632a28132707130 box27929_12_gram37_run0_eq (box27929_12_gram37_run32_eq)

def box27929_12_gram37 : Tree 12 := .close 42 0xa754a7939783a37275325471a7413270713054a8739885b73297a796a596a2965296a196957661b5a174b673957370927632b13221909270913097203297a79652b39083b2738093807390727632a28132707130
private theorem box27929_12_gram37_checked : box27929_12_gram37.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram37_run (by decide +kernel)

def box27929_12_gram33 : Tree 12 := .split 11 0x75b321902130b3879783827391736173907332707130 0 7 (112738442132953) box27929_12_gram34 box27929_12_gram37
private theorem box27929_12_gram33_checked : box27929_12_gram33.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram33_run box27929_12_gram33_left_eq box27929_12_gram33_right_eq box27929_12_gram34_checked box27929_12_gram37_checked

def box27929_12_gram23 : Tree 12 := .split 1 0x7681 3 7 (53843290103756) box27929_12_gram24 box27929_12_gram33
private theorem box27929_12_gram23_checked : box27929_12_gram23.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram23_run box27929_12_gram23_left_eq box27929_12_gram23_right_eq box27929_12_gram24_checked box27929_12_gram33_checked

private def box27929_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram22_right.bind (run row27929Orientation.signs 3 0x809380739072))).map Grid.toRows)
private def box27929_12_gram38_run0 : Option (Grid 12) := box27929_12_gram38_run0Rows.map Grid.ofRows
private theorem box27929_12_gram38_run0_eq : (box27929_12_gram22_right.bind (run row27929Orientation.signs 3 0x809380739072)) = box27929_12_gram38_run0 := by decide +kernel

private theorem box27929_12_gram38_run : box27929_12_gram22_right.bind (run row27929Orientation.signs 3 0x809380739072) = box27929_12_gram38_run0 :=
  box27929_12_gram38_run0_eq

private def box27929_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram38_run0 0 0 3 7 (53843290103756) false).map Grid.toRows)
private def box27929_12_gram38_left : Option (Grid 12) := box27929_12_gram38_leftRows.map Grid.ofRows
private theorem box27929_12_gram38_left_eq : splitChild? row27929Orientation.signs box27929_12_gram38_run0 0 0 3 7 (53843290103756) false = box27929_12_gram38_left := by decide +kernel

private def box27929_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram38_run0 0 0 3 7 (53843290103756) true).map Grid.toRows)
private def box27929_12_gram38_right : Option (Grid 12) := box27929_12_gram38_rightRows.map Grid.ofRows
private theorem box27929_12_gram38_right_eq : splitChild? row27929Orientation.signs box27929_12_gram38_run0 0 0 3 7 (53843290103756) true = box27929_12_gram38_right := by decide +kernel

private theorem box27929_12_gram39_run : box27929_12_gram38_left.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram38_left :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram38_left

private def box27929_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram38_left 0 0 0 7 (142971667077796) false).map Grid.toRows)
private def box27929_12_gram39_left : Option (Grid 12) := box27929_12_gram39_leftRows.map Grid.ofRows
private theorem box27929_12_gram39_left_eq : splitChild? row27929Orientation.signs box27929_12_gram38_left 0 0 0 7 (142971667077796) false = box27929_12_gram39_left := by decide +kernel

private def box27929_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram38_left 0 0 0 7 (142971667077796) true).map Grid.toRows)
private def box27929_12_gram39_right : Option (Grid 12) := box27929_12_gram39_rightRows.map Grid.ofRows
private theorem box27929_12_gram39_right_eq : splitChild? row27929Orientation.signs box27929_12_gram38_left 0 0 0 7 (142971667077796) true = box27929_12_gram39_right := by decide +kernel

private def box27929_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram39_left.bind (run row27929Orientation.signs 5 0x2190b273917332707130))).map Grid.toRows)
private def box27929_12_gram40_run0 : Option (Grid 12) := box27929_12_gram40_run0Rows.map Grid.ofRows
private theorem box27929_12_gram40_run0_eq : (box27929_12_gram39_left.bind (run row27929Orientation.signs 5 0x2190b273917332707130)) = box27929_12_gram40_run0 := by decide +kernel

private theorem box27929_12_gram40_run : box27929_12_gram39_left.bind (run row27929Orientation.signs 5 0x2190b273917332707130) = box27929_12_gram40_run0 :=
  box27929_12_gram40_run0_eq

private def box27929_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram40_run0 0 0 3 7 (42763526122912) false).map Grid.toRows)
private def box27929_12_gram40_left : Option (Grid 12) := box27929_12_gram40_leftRows.map Grid.ofRows
private theorem box27929_12_gram40_left_eq : splitChild? row27929Orientation.signs box27929_12_gram40_run0 0 0 3 7 (42763526122912) false = box27929_12_gram40_left := by decide +kernel

private def box27929_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram40_run0 0 0 3 7 (42763526122912) true).map Grid.toRows)
private def box27929_12_gram40_right : Option (Grid 12) := box27929_12_gram40_rightRows.map Grid.ofRows
private theorem box27929_12_gram40_right_eq : splitChild? row27929Orientation.signs box27929_12_gram40_run0 0 0 3 7 (42763526122912) true = box27929_12_gram40_right := by decide +kernel

private def box27929_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram40_left.bind (run row27929Orientation.signs 32 0x61a991a6a196917661b571a4a174a793b673b1739173716363719761a3417631a196437661b5b67391737163b1326371219064a8b38761b597839083b6738673b273917361732173807397327632b13232707130))).map Grid.toRows)
private def box27929_12_gram41_run0 : Option (Grid 12) := box27929_12_gram41_run0Rows.map Grid.ofRows
private theorem box27929_12_gram41_run0_eq : (box27929_12_gram40_left.bind (run row27929Orientation.signs 32 0x61a991a6a196917661b571a4a174a793b673b1739173716363719761a3417631a196437661b5b67391737163b1326371219064a8b38761b597839083b6738673b273917361732173807397327632b13232707130)) = box27929_12_gram41_run0 := by decide +kernel

private def box27929_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram41_run0.bind (run row27929Orientation.signs 10 0x61a991a6a196917661b571a4a174a793b673b173))).map Grid.toRows)
private def box27929_12_gram41_run32 : Option (Grid 12) := box27929_12_gram41_run32Rows.map Grid.ofRows
private theorem box27929_12_gram41_run32_eq : (box27929_12_gram41_run0.bind (run row27929Orientation.signs 10 0x61a991a6a196917661b571a4a174a793b673b173)) = box27929_12_gram41_run32 := by decide +kernel

private theorem box27929_12_gram41_run : box27929_12_gram40_left.bind (run row27929Orientation.signs 42 0x61a991a6a196917661b571a4a174a793b673b1739173716363719761a3417631a196437661b5b67391737163b1326371219064a8b38761b597839083b6738673b273917361732173807397327632b13232707130) = box27929_12_gram41_run32 :=
  run_from_eq row27929Orientation.signs 32 10 0x61a991a6a196917661b571a4a174a793b673b1739173716363719761a3417631a196437661b5b67391737163b1326371219064a8b38761b597839083b6738673b273917361732173807397327632b13232707130 box27929_12_gram41_run0_eq (box27929_12_gram41_run32_eq)

def box27929_12_gram41 : Tree 12 := .close 42 0x61a991a6a196917661b571a4a174a793b673b1739173716363719761a3417631a196437661b5b67391737163b1326371219064a8b38761b597839083b6738673b273917361732173807397327632b13232707130
private theorem box27929_12_gram41_checked : box27929_12_gram41.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram41_run (by decide +kernel)

private def box27929_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram40_right.bind (run row27929Orientation.signs 21 0x917661b5716575b3b673917361737632b132219063973297b38797839083b27380739732763232707130))).map Grid.toRows)
private def box27929_12_gram42_run0 : Option (Grid 12) := box27929_12_gram42_run0Rows.map Grid.ofRows
private theorem box27929_12_gram42_run0_eq : (box27929_12_gram40_right.bind (run row27929Orientation.signs 21 0x917661b5716575b3b673917361737632b132219063973297b38797839083b27380739732763232707130)) = box27929_12_gram42_run0 := by decide +kernel

private theorem box27929_12_gram42_run : box27929_12_gram40_right.bind (run row27929Orientation.signs 21 0x917661b5716575b3b673917361737632b132219063973297b38797839083b27380739732763232707130) = box27929_12_gram42_run0 :=
  box27929_12_gram42_run0_eq

def box27929_12_gram42 : Tree 12 := .close 21 0x917661b5716575b3b673917361737632b132219063973297b38797839083b27380739732763232707130
private theorem box27929_12_gram42_checked : box27929_12_gram42.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram42_run (by decide +kernel)

def box27929_12_gram40 : Tree 12 := .split 5 0x2190b273917332707130 3 7 (42763526122912) box27929_12_gram41 box27929_12_gram42
private theorem box27929_12_gram40_checked : box27929_12_gram40.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram40_run box27929_12_gram40_left_eq box27929_12_gram40_right_eq box27929_12_gram41_checked box27929_12_gram42_checked

private def box27929_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram39_right.bind (run row27929Orientation.signs 19 0x106360727691603161b5b67361737632b132719021909130b398b987b973b273907232709720))).map Grid.toRows)
private def box27929_12_gram43_run0 : Option (Grid 12) := box27929_12_gram43_run0Rows.map Grid.ofRows
private theorem box27929_12_gram43_run0_eq : (box27929_12_gram39_right.bind (run row27929Orientation.signs 19 0x106360727691603161b5b67361737632b132719021909130b398b987b973b273907232709720)) = box27929_12_gram43_run0 := by decide +kernel

private theorem box27929_12_gram43_run : box27929_12_gram39_right.bind (run row27929Orientation.signs 19 0x106360727691603161b5b67361737632b132719021909130b398b987b973b273907232709720) = box27929_12_gram43_run0 :=
  box27929_12_gram43_run0_eq

def box27929_12_gram43 : Tree 12 := .close 19 0x106360727691603161b5b67361737632b132719021909130b398b987b973b273907232709720
private theorem box27929_12_gram43_checked : box27929_12_gram43.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram43_run (by decide +kernel)

def box27929_12_gram39 : Tree 12 := .split 0 0x0 0 7 (142971667077796) box27929_12_gram40 box27929_12_gram43
private theorem box27929_12_gram39_checked : box27929_12_gram39.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram39_run box27929_12_gram39_left_eq box27929_12_gram39_right_eq box27929_12_gram40_checked box27929_12_gram43_checked

private def box27929_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram38_right.bind (run row27929Orientation.signs 7 0x9083807370929072978390838073))).map Grid.toRows)
private def box27929_12_gram44_run0 : Option (Grid 12) := box27929_12_gram44_run0Rows.map Grid.ofRows
private theorem box27929_12_gram44_run0_eq : (box27929_12_gram38_right.bind (run row27929Orientation.signs 7 0x9083807370929072978390838073)) = box27929_12_gram44_run0 := by decide +kernel

private theorem box27929_12_gram44_run : box27929_12_gram38_right.bind (run row27929Orientation.signs 7 0x9083807370929072978390838073) = box27929_12_gram44_run0 :=
  box27929_12_gram44_run0_eq

def box27929_12_gram44 : Tree 12 := .close 7 0x9083807370929072978390838073
private theorem box27929_12_gram44_checked : box27929_12_gram44.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram44_run (by decide +kernel)

def box27929_12_gram38 : Tree 12 := .split 3 0x809380739072 3 7 (53843290103756) box27929_12_gram39 box27929_12_gram44
private theorem box27929_12_gram38_checked : box27929_12_gram38.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram38_run box27929_12_gram38_left_eq box27929_12_gram38_right_eq box27929_12_gram39_checked box27929_12_gram44_checked

def box27929_12_gram22 : Tree 12 := .split 3 0x9175957375b3 0 7 (127855054605375) box27929_12_gram23 box27929_12_gram38
private theorem box27929_12_gram22_checked : box27929_12_gram22.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram22_run box27929_12_gram22_left_eq box27929_12_gram22_right_eq box27929_12_gram23_checked box27929_12_gram38_checked

private def box27929_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram21_right.bind (run row27929Orientation.signs 11 0x90737092907370929073709290737092b38797837653))).map Grid.toRows)
private def box27929_12_gram45_run0 : Option (Grid 12) := box27929_12_gram45_run0Rows.map Grid.ofRows
private theorem box27929_12_gram45_run0_eq : (box27929_12_gram21_right.bind (run row27929Orientation.signs 11 0x90737092907370929073709290737092b38797837653)) = box27929_12_gram45_run0 := by decide +kernel

private theorem box27929_12_gram45_run : box27929_12_gram21_right.bind (run row27929Orientation.signs 11 0x90737092907370929073709290737092b38797837653) = box27929_12_gram45_run0 :=
  box27929_12_gram45_run0_eq

private def box27929_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram45_run0 0 0 0 7 (121968374748823) false).map Grid.toRows)
private def box27929_12_gram45_left : Option (Grid 12) := box27929_12_gram45_leftRows.map Grid.ofRows
private theorem box27929_12_gram45_left_eq : splitChild? row27929Orientation.signs box27929_12_gram45_run0 0 0 0 7 (121968374748823) false = box27929_12_gram45_left := by decide +kernel

private def box27929_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram45_run0 0 0 0 7 (121968374748823) true).map Grid.toRows)
private def box27929_12_gram45_right : Option (Grid 12) := box27929_12_gram45_rightRows.map Grid.ofRows
private theorem box27929_12_gram45_right_eq : splitChild? row27929Orientation.signs box27929_12_gram45_run0 0 0 0 7 (121968374748823) true = box27929_12_gram45_right := by decide +kernel

private theorem box27929_12_gram46_run : box27929_12_gram45_left.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram45_left :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram45_left

private def box27929_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram45_left 0 0 3 7 (98162346027132) false).map Grid.toRows)
private def box27929_12_gram46_left : Option (Grid 12) := box27929_12_gram46_leftRows.map Grid.ofRows
private theorem box27929_12_gram46_left_eq : splitChild? row27929Orientation.signs box27929_12_gram45_left 0 0 3 7 (98162346027132) false = box27929_12_gram46_left := by decide +kernel

private def box27929_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram45_left 0 0 3 7 (98162346027132) true).map Grid.toRows)
private def box27929_12_gram46_right : Option (Grid 12) := box27929_12_gram46_rightRows.map Grid.ofRows
private theorem box27929_12_gram46_right_eq : splitChild? row27929Orientation.signs box27929_12_gram45_left 0 0 3 7 (98162346027132) true = box27929_12_gram46_right := by decide +kernel

private def box27929_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram46_left.bind (run row27929Orientation.signs 32 0x71a5a174a75475b3547153217130213054a885b7a796a596957675b352b395738573b273709276215321927032707130617575b352b3b2739073709276215321927021303297b387617575b352b3978361739073763232707130))).map Grid.toRows)
private def box27929_12_gram47_run0 : Option (Grid 12) := box27929_12_gram47_run0Rows.map Grid.ofRows
private theorem box27929_12_gram47_run0_eq : (box27929_12_gram46_left.bind (run row27929Orientation.signs 32 0x71a5a174a75475b3547153217130213054a885b7a796a596957675b352b395738573b273709276215321927032707130617575b352b3b2739073709276215321927021303297b387617575b352b3978361739073763232707130)) = box27929_12_gram47_run0 := by decide +kernel

private def box27929_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram47_run0.bind (run row27929Orientation.signs 13 0x71a5a174a75475b3547153217130213054a885b7a796a5969576))).map Grid.toRows)
private def box27929_12_gram47_run32 : Option (Grid 12) := box27929_12_gram47_run32Rows.map Grid.ofRows
private theorem box27929_12_gram47_run32_eq : (box27929_12_gram47_run0.bind (run row27929Orientation.signs 13 0x71a5a174a75475b3547153217130213054a885b7a796a5969576)) = box27929_12_gram47_run32 := by decide +kernel

private theorem box27929_12_gram47_run : box27929_12_gram46_left.bind (run row27929Orientation.signs 45 0x71a5a174a75475b3547153217130213054a885b7a796a596957675b352b395738573b273709276215321927032707130617575b352b3b2739073709276215321927021303297b387617575b352b3978361739073763232707130) = box27929_12_gram47_run32 :=
  run_from_eq row27929Orientation.signs 32 13 0x71a5a174a75475b3547153217130213054a885b7a796a596957675b352b395738573b273709276215321927032707130617575b352b3b2739073709276215321927021303297b387617575b352b3978361739073763232707130 box27929_12_gram47_run0_eq (box27929_12_gram47_run32_eq)

def box27929_12_gram47 : Tree 12 := .close 45 0x71a5a174a75475b3547153217130213054a885b7a796a596957675b352b395738573b273709276215321927032707130617575b352b3b2739073709276215321927021303297b387617575b352b3978361739073763232707130
private theorem box27929_12_gram47_checked : box27929_12_gram47.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram47_run (by decide +kernel)

private def box27929_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram46_right.bind (run row27929Orientation.signs 26 0x51b0b150b1305097b087b095957350737092b9829571918092708270713075b38093b973b0739073807370929072b38797839073))).map Grid.toRows)
private def box27929_12_gram48_run0 : Option (Grid 12) := box27929_12_gram48_run0Rows.map Grid.ofRows
private theorem box27929_12_gram48_run0_eq : (box27929_12_gram46_right.bind (run row27929Orientation.signs 26 0x51b0b150b1305097b087b095957350737092b9829571918092708270713075b38093b973b0739073807370929072b38797839073)) = box27929_12_gram48_run0 := by decide +kernel

private theorem box27929_12_gram48_run : box27929_12_gram46_right.bind (run row27929Orientation.signs 26 0x51b0b150b1305097b087b095957350737092b9829571918092708270713075b38093b973b0739073807370929072b38797839073) = box27929_12_gram48_run0 :=
  box27929_12_gram48_run0_eq

def box27929_12_gram48 : Tree 12 := .close 26 0x51b0b150b1305097b087b095957350737092b9829571918092708270713075b38093b973b0739073807370929072b38797839073
private theorem box27929_12_gram48_checked : box27929_12_gram48.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram48_run (by decide +kernel)

def box27929_12_gram46 : Tree 12 := .split 0 0x0 3 7 (98162346027132) box27929_12_gram47 box27929_12_gram48
private theorem box27929_12_gram46_checked : box27929_12_gram46.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram46_run box27929_12_gram46_left_eq box27929_12_gram46_right_eq box27929_12_gram47_checked box27929_12_gram48_checked

private def box27929_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram45_right.bind (run row27929Orientation.signs 8 0x80938073709273909270907370929072))).map Grid.toRows)
private def box27929_12_gram49_run0 : Option (Grid 12) := box27929_12_gram49_run0Rows.map Grid.ofRows
private theorem box27929_12_gram49_run0_eq : (box27929_12_gram45_right.bind (run row27929Orientation.signs 8 0x80938073709273909270907370929072)) = box27929_12_gram49_run0 := by decide +kernel

private theorem box27929_12_gram49_run : box27929_12_gram45_right.bind (run row27929Orientation.signs 8 0x80938073709273909270907370929072) = box27929_12_gram49_run0 :=
  box27929_12_gram49_run0_eq

def box27929_12_gram49 : Tree 12 := .close 8 0x80938073709273909270907370929072
private theorem box27929_12_gram49_checked : box27929_12_gram49.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram49_run (by decide +kernel)

def box27929_12_gram45 : Tree 12 := .split 11 0x90737092907370929073709290737092b38797837653 0 7 (121968374748823) box27929_12_gram46 box27929_12_gram49
private theorem box27929_12_gram45_checked : box27929_12_gram45.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram45_run box27929_12_gram45_left_eq box27929_12_gram45_right_eq box27929_12_gram46_checked box27929_12_gram49_checked

def box27929_12_gram21 : Tree 12 := .split 0 0x0 3 7 (76002818065444) box27929_12_gram22 box27929_12_gram45
theorem box27929_12_gram21_checked : box27929_12_gram21.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram21_run box27929_12_gram21_left_eq box27929_12_gram21_right_eq box27929_12_gram22_checked box27929_12_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
