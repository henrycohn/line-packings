module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds

/-! # Gram checks for row 27929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_13_gram27_run : box27929_13_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram1_right

private def box27929_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram1_right 0 0 3 7 (76870494558632) false).map Grid.toRows)
private def box27929_13_gram27_left : Option (Grid 12) := box27929_13_gram27_leftRows.map Grid.ofRows
private theorem box27929_13_gram27_left_eq : splitChild? row27929Orientation.signs box27929_13_gram1_right 0 0 3 7 (76870494558632) false = box27929_13_gram27_left := by decide +kernel

private def box27929_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram1_right 0 0 3 7 (76870494558632) true).map Grid.toRows)
private def box27929_13_gram27_right : Option (Grid 12) := box27929_13_gram27_rightRows.map Grid.ofRows
private theorem box27929_13_gram27_right_eq : splitChild? row27929Orientation.signs box27929_13_gram1_right 0 0 3 7 (76870494558632) true = box27929_13_gram27_right := by decide +kernel

private def box27929_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram27_left.bind (run row27929Orientation.signs 3 0x9175719075b3))).map Grid.toRows)
private def box27929_13_gram28_run0 : Option (Grid 12) := box27929_13_gram28_run0Rows.map Grid.ofRows
private theorem box27929_13_gram28_run0_eq : (box27929_13_gram27_left.bind (run row27929Orientation.signs 3 0x9175719075b3)) = box27929_13_gram28_run0 := by decide +kernel

private theorem box27929_13_gram28_run : box27929_13_gram27_left.bind (run row27929Orientation.signs 3 0x9175719075b3) = box27929_13_gram28_run0 :=
  box27929_13_gram28_run0_eq

private def box27929_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram28_run0 0 0 0 7 (132240418603173) false).map Grid.toRows)
private def box27929_13_gram28_left : Option (Grid 12) := box27929_13_gram28_leftRows.map Grid.ofRows
private theorem box27929_13_gram28_left_eq : splitChild? row27929Orientation.signs box27929_13_gram28_run0 0 0 0 7 (132240418603173) false = box27929_13_gram28_left := by decide +kernel

private def box27929_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram28_run0 0 0 0 7 (132240418603173) true).map Grid.toRows)
private def box27929_13_gram28_right : Option (Grid 12) := box27929_13_gram28_rightRows.map Grid.ofRows
private theorem box27929_13_gram28_right_eq : splitChild? row27929Orientation.signs box27929_13_gram28_run0 0 0 0 7 (132240418603173) true = box27929_13_gram28_right := by decide +kernel

private def box27929_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram28_left.bind (run row27929Orientation.signs 1 0x7681))).map Grid.toRows)
private def box27929_13_gram29_run0 : Option (Grid 12) := box27929_13_gram29_run0Rows.map Grid.ofRows
private theorem box27929_13_gram29_run0_eq : (box27929_13_gram28_left.bind (run row27929Orientation.signs 1 0x7681)) = box27929_13_gram29_run0 := by decide +kernel

private theorem box27929_13_gram29_run : box27929_13_gram28_left.bind (run row27929Orientation.signs 1 0x7681) = box27929_13_gram29_run0 :=
  box27929_13_gram29_run0_eq

private def box27929_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram29_run0 0 0 3 7 (54794006694653) false).map Grid.toRows)
private def box27929_13_gram29_left : Option (Grid 12) := box27929_13_gram29_leftRows.map Grid.ofRows
private theorem box27929_13_gram29_left_eq : splitChild? row27929Orientation.signs box27929_13_gram29_run0 0 0 3 7 (54794006694653) false = box27929_13_gram29_left := by decide +kernel

private def box27929_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram29_run0 0 0 3 7 (54794006694653) true).map Grid.toRows)
private def box27929_13_gram29_right : Option (Grid 12) := box27929_13_gram29_rightRows.map Grid.ofRows
private theorem box27929_13_gram29_right_eq : splitChild? row27929Orientation.signs box27929_13_gram29_run0 0 0 3 7 (54794006694653) true = box27929_13_gram29_right := by decide +kernel

private def box27929_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram29_left.bind (run row27929Orientation.signs 1 0xb087))).map Grid.toRows)
private def box27929_13_gram30_run0 : Option (Grid 12) := box27929_13_gram30_run0Rows.map Grid.ofRows
private theorem box27929_13_gram30_run0_eq : (box27929_13_gram29_left.bind (run row27929Orientation.signs 1 0xb087)) = box27929_13_gram30_run0 := by decide +kernel

private theorem box27929_13_gram30_run : box27929_13_gram29_left.bind (run row27929Orientation.signs 1 0xb087) = box27929_13_gram30_run0 :=
  box27929_13_gram30_run0_eq

private def box27929_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram30_run0 0 0 0 7 (116804087164257) false).map Grid.toRows)
private def box27929_13_gram30_left : Option (Grid 12) := box27929_13_gram30_leftRows.map Grid.ofRows
private theorem box27929_13_gram30_left_eq : splitChild? row27929Orientation.signs box27929_13_gram30_run0 0 0 0 7 (116804087164257) false = box27929_13_gram30_left := by decide +kernel

private def box27929_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram30_run0 0 0 0 7 (116804087164257) true).map Grid.toRows)
private def box27929_13_gram30_right : Option (Grid 12) := box27929_13_gram30_rightRows.map Grid.ofRows
private theorem box27929_13_gram30_right_eq : splitChild? row27929Orientation.signs box27929_13_gram30_run0 0 0 0 7 (116804087164257) true = box27929_13_gram30_right := by decide +kernel

private def box27929_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram30_left.bind (run row27929Orientation.signs 3 0x43b7b470b073))).map Grid.toRows)
private def box27929_13_gram31_run0 : Option (Grid 12) := box27929_13_gram31_run0Rows.map Grid.ofRows
private theorem box27929_13_gram31_run0_eq : (box27929_13_gram30_left.bind (run row27929Orientation.signs 3 0x43b7b470b073)) = box27929_13_gram31_run0 := by decide +kernel

private theorem box27929_13_gram31_run : box27929_13_gram30_left.bind (run row27929Orientation.signs 3 0x43b7b470b073) = box27929_13_gram31_run0 :=
  box27929_13_gram31_run0_eq

private def box27929_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram31_run0 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27929_13_gram31_left : Option (Grid 12) := box27929_13_gram31_leftRows.map Grid.ofRows
private theorem box27929_13_gram31_left_eq : splitChild? row27929Orientation.signs box27929_13_gram31_run0 0 0 3 7 (43755762762663) false = box27929_13_gram31_left := by decide +kernel

private def box27929_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram31_run0 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27929_13_gram31_right : Option (Grid 12) := box27929_13_gram31_rightRows.map Grid.ofRows
private theorem box27929_13_gram31_right_eq : splitChild? row27929Orientation.signs box27929_13_gram31_run0 0 0 3 7 (43755762762663) true = box27929_13_gram31_right := by decide +kernel

private def box27929_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram31_left.bind (run row27929Orientation.signs 6 0xb387a79675b3978376323270))).map Grid.toRows)
private def box27929_13_gram32_run0 : Option (Grid 12) := box27929_13_gram32_run0Rows.map Grid.ofRows
private theorem box27929_13_gram32_run0_eq : (box27929_13_gram31_left.bind (run row27929Orientation.signs 6 0xb387a79675b3978376323270)) = box27929_13_gram32_run0 := by decide +kernel

private theorem box27929_13_gram32_run : box27929_13_gram31_left.bind (run row27929Orientation.signs 6 0xb387a79675b3978376323270) = box27929_13_gram32_run0 :=
  box27929_13_gram32_run0_eq

private def box27929_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram32_run0 0 0 0 7 (109085921444799) false).map Grid.toRows)
private def box27929_13_gram32_left : Option (Grid 12) := box27929_13_gram32_leftRows.map Grid.ofRows
private theorem box27929_13_gram32_left_eq : splitChild? row27929Orientation.signs box27929_13_gram32_run0 0 0 0 7 (109085921444799) false = box27929_13_gram32_left := by decide +kernel

private def box27929_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram32_run0 0 0 0 7 (109085921444799) true).map Grid.toRows)
private def box27929_13_gram32_right : Option (Grid 12) := box27929_13_gram32_rightRows.map Grid.ofRows
private theorem box27929_13_gram32_right_eq : splitChild? row27929Orientation.signs box27929_13_gram32_run0 0 0 0 7 (109085921444799) true = box27929_13_gram32_right := by decide +kernel

private def box27929_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram32_left.bind (run row27929Orientation.signs 20 0x71a575a4a174a754a7935471a341a596a196957661b5b6739573b173917375637632437132707130))).map Grid.toRows)
private def box27929_13_gram33_run0 : Option (Grid 12) := box27929_13_gram33_run0Rows.map Grid.ofRows
private theorem box27929_13_gram33_run0_eq : (box27929_13_gram32_left.bind (run row27929Orientation.signs 20 0x71a575a4a174a754a7935471a341a596a196957661b5b6739573b173917375637632437132707130)) = box27929_13_gram33_run0 := by decide +kernel

private theorem box27929_13_gram33_run : box27929_13_gram32_left.bind (run row27929Orientation.signs 20 0x71a575a4a174a754a7935471a341a596a196957661b5b6739573b173917375637632437132707130) = box27929_13_gram33_run0 :=
  box27929_13_gram33_run0_eq

def box27929_13_gram33 : Tree 12 := .close 20 0x71a575a4a174a754a7935471a341a596a196957661b5b6739573b173917375637632437132707130
private theorem box27929_13_gram33_checked : box27929_13_gram33.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram33_run (by decide +kernel)

private def box27929_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram32_right.bind (run row27929Orientation.signs 24 0x71a671a5a174a754a7935471a34161a954a8a596a196957661b5a174b67395738573b173917375637632437132707130))).map Grid.toRows)
private def box27929_13_gram34_run0 : Option (Grid 12) := box27929_13_gram34_run0Rows.map Grid.ofRows
private theorem box27929_13_gram34_run0_eq : (box27929_13_gram32_right.bind (run row27929Orientation.signs 24 0x71a671a5a174a754a7935471a34161a954a8a596a196957661b5a174b67395738573b173917375637632437132707130)) = box27929_13_gram34_run0 := by decide +kernel

private theorem box27929_13_gram34_run : box27929_13_gram32_right.bind (run row27929Orientation.signs 24 0x71a671a5a174a754a7935471a34161a954a8a596a196957661b5a174b67395738573b173917375637632437132707130) = box27929_13_gram34_run0 :=
  box27929_13_gram34_run0_eq

def box27929_13_gram34 : Tree 12 := .close 24 0x71a671a5a174a754a7935471a34161a954a8a596a196957661b5a174b67395738573b173917375637632437132707130
private theorem box27929_13_gram34_checked : box27929_13_gram34.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram34_run (by decide +kernel)

def box27929_13_gram32 : Tree 12 := .split 6 0xb387a79675b3978376323270 0 7 (109085921444799) box27929_13_gram33 box27929_13_gram34
private theorem box27929_13_gram32_checked : box27929_13_gram32.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram32_run box27929_13_gram32_left_eq box27929_13_gram32_right_eq box27929_13_gram33_checked box27929_13_gram34_checked

private def box27929_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram31_right.bind (run row27929Orientation.signs 28 0x731071a5a174a7545471a751a741a596a196957661b5a17475b3b6739573b1322190b387a79675b397839083b27391738073763232707130))).map Grid.toRows)
private def box27929_13_gram35_run0 : Option (Grid 12) := box27929_13_gram35_run0Rows.map Grid.ofRows
private theorem box27929_13_gram35_run0_eq : (box27929_13_gram31_right.bind (run row27929Orientation.signs 28 0x731071a5a174a7545471a751a741a596a196957661b5a17475b3b6739573b1322190b387a79675b397839083b27391738073763232707130)) = box27929_13_gram35_run0 := by decide +kernel

private theorem box27929_13_gram35_run : box27929_13_gram31_right.bind (run row27929Orientation.signs 28 0x731071a5a174a7545471a751a741a596a196957661b5a17475b3b6739573b1322190b387a79675b397839083b27391738073763232707130) = box27929_13_gram35_run0 :=
  box27929_13_gram35_run0_eq

def box27929_13_gram35 : Tree 12 := .close 28 0x731071a5a174a7545471a751a741a596a196957661b5a17475b3b6739573b1322190b387a79675b397839083b27391738073763232707130
private theorem box27929_13_gram35_checked : box27929_13_gram35.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram35_run (by decide +kernel)

def box27929_13_gram31 : Tree 12 := .split 3 0x43b7b470b073 3 7 (43755762762663) box27929_13_gram32 box27929_13_gram35
private theorem box27929_13_gram31_checked : box27929_13_gram31.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram31_run box27929_13_gram31_left_eq box27929_13_gram31_right_eq box27929_13_gram32_checked box27929_13_gram35_checked

private theorem box27929_13_gram36_run : box27929_13_gram30_right.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram30_right :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram30_right

private def box27929_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram30_right 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27929_13_gram36_left : Option (Grid 12) := box27929_13_gram36_leftRows.map Grid.ofRows
private theorem box27929_13_gram36_left_eq : splitChild? row27929Orientation.signs box27929_13_gram30_right 0 0 3 7 (43755762762663) false = box27929_13_gram36_left := by decide +kernel

private def box27929_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram30_right 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27929_13_gram36_right : Option (Grid 12) := box27929_13_gram36_rightRows.map Grid.ofRows
private theorem box27929_13_gram36_right_eq : splitChild? row27929Orientation.signs box27929_13_gram30_right 0 0 3 7 (43755762762663) true = box27929_13_gram36_right := by decide +kernel

private def box27929_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram36_left.bind (run row27929Orientation.signs 5 0x43b7b470b387b0879783))).map Grid.toRows)
private def box27929_13_gram37_run0 : Option (Grid 12) := box27929_13_gram37_run0Rows.map Grid.ofRows
private theorem box27929_13_gram37_run0_eq : (box27929_13_gram36_left.bind (run row27929Orientation.signs 5 0x43b7b470b387b0879783)) = box27929_13_gram37_run0 := by decide +kernel

private theorem box27929_13_gram37_run : box27929_13_gram36_left.bind (run row27929Orientation.signs 5 0x43b7b470b387b0879783) = box27929_13_gram37_run0 :=
  box27929_13_gram37_run0_eq

private def box27929_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram37_run0 0 0 0 7 (124522252883715) false).map Grid.toRows)
private def box27929_13_gram37_left : Option (Grid 12) := box27929_13_gram37_leftRows.map Grid.ofRows
private theorem box27929_13_gram37_left_eq : splitChild? row27929Orientation.signs box27929_13_gram37_run0 0 0 0 7 (124522252883715) false = box27929_13_gram37_left := by decide +kernel

private def box27929_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram37_run0 0 0 0 7 (124522252883715) true).map Grid.toRows)
private def box27929_13_gram37_right : Option (Grid 12) := box27929_13_gram37_rightRows.map Grid.ofRows
private theorem box27929_13_gram37_right_eq : splitChild? row27929Orientation.signs box27929_13_gram37_run0 0 0 0 7 (124522252883715) true = box27929_13_gram37_right := by decide +kernel

private def box27929_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram37_left.bind (run row27929Orientation.signs 15 0xa96161a9a174a793a341a19661b5b673b173917361737632437132707130))).map Grid.toRows)
private def box27929_13_gram38_run0 : Option (Grid 12) := box27929_13_gram38_run0Rows.map Grid.ofRows
private theorem box27929_13_gram38_run0_eq : (box27929_13_gram37_left.bind (run row27929Orientation.signs 15 0xa96161a9a174a793a341a19661b5b673b173917361737632437132707130)) = box27929_13_gram38_run0 := by decide +kernel

private theorem box27929_13_gram38_run : box27929_13_gram37_left.bind (run row27929Orientation.signs 15 0xa96161a9a174a793a341a19661b5b673b173917361737632437132707130) = box27929_13_gram38_run0 :=
  box27929_13_gram38_run0_eq

def box27929_13_gram38 : Tree 12 := .close 15 0xa96161a9a174a793a341a19661b5b673b173917361737632437132707130
private theorem box27929_13_gram38_checked : box27929_13_gram38.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram38_run (by decide +kernel)

private def box27929_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram37_right.bind (run row27929Orientation.signs 30 0x91a6a196917661b571a4a174b6739173b13263719761a79661b571a4b673216376916371a796a19661b5b673b273b173917361732173763232707130))).map Grid.toRows)
private def box27929_13_gram39_run0 : Option (Grid 12) := box27929_13_gram39_run0Rows.map Grid.ofRows
private theorem box27929_13_gram39_run0_eq : (box27929_13_gram37_right.bind (run row27929Orientation.signs 30 0x91a6a196917661b571a4a174b6739173b13263719761a79661b571a4b673216376916371a796a19661b5b673b273b173917361732173763232707130)) = box27929_13_gram39_run0 := by decide +kernel

private theorem box27929_13_gram39_run : box27929_13_gram37_right.bind (run row27929Orientation.signs 30 0x91a6a196917661b571a4a174b6739173b13263719761a79661b571a4b673216376916371a796a19661b5b673b273b173917361732173763232707130) = box27929_13_gram39_run0 :=
  box27929_13_gram39_run0_eq

def box27929_13_gram39 : Tree 12 := .close 30 0x91a6a196917661b571a4a174b6739173b13263719761a79661b571a4b673216376916371a796a19661b5b673b273b173917361732173763232707130
private theorem box27929_13_gram39_checked : box27929_13_gram39.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram39_run (by decide +kernel)

def box27929_13_gram37 : Tree 12 := .split 5 0x43b7b470b387b0879783 0 7 (124522252883715) box27929_13_gram38 box27929_13_gram39
private theorem box27929_13_gram37_checked : box27929_13_gram37.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram37_run box27929_13_gram37_left_eq box27929_13_gram37_right_eq box27929_13_gram38_checked box27929_13_gram39_checked

private def box27929_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram36_right.bind (run row27929Orientation.signs 32 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397a796a19661b571a4b673763261a96397a796a19661b5a174b6737632b132219061a96397a796a174b273917376326397b387a796978390838073763232707130))).map Grid.toRows)
private def box27929_13_gram40_run0 : Option (Grid 12) := box27929_13_gram40_run0Rows.map Grid.ofRows
private theorem box27929_13_gram40_run0_eq : (box27929_13_gram36_right.bind (run row27929Orientation.signs 32 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397a796a19661b571a4b673763261a96397a796a19661b5a174b6737632b132219061a96397a796a174b273917376326397b387a796978390838073763232707130)) = box27929_13_gram40_run0 := by decide +kernel

private def box27929_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram40_run0.bind (run row27929Orientation.signs 27 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397))).map Grid.toRows)
private def box27929_13_gram40_run32 : Option (Grid 12) := box27929_13_gram40_run32Rows.map Grid.ofRows
private theorem box27929_13_gram40_run32_eq : (box27929_13_gram40_run0.bind (run row27929Orientation.signs 27 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397)) = box27929_13_gram40_run32 := by decide +kernel

private theorem box27929_13_gram40_run : box27929_13_gram36_right.bind (run row27929Orientation.signs 59 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397a796a19661b571a4b673763261a96397a796a19661b5a174b6737632b132219061a96397a796a174b273917376326397b387a796978390838073763232707130) = box27929_13_gram40_run32 :=
  run_from_eq row27929Orientation.signs 32 27 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397a796a19661b571a4b673763261a96397a796a19661b5a174b6737632b132219061a96397a796a174b273917376326397b387a796978390838073763232707130 box27929_13_gram40_run0_eq (box27929_13_gram40_run32_eq)

def box27929_13_gram40 : Tree 12 := .close 59 0xa96161a961b5a174b67391737632b132637121906397a796917661b571a4b673917376916371a19661b571a4b6739173763263716397a796a19661b571a4b673763261a96397a796a19661b5a174b6737632b132219061a96397a796a174b273917376326397b387a796978390838073763232707130
private theorem box27929_13_gram40_checked : box27929_13_gram40.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram40_run (by decide +kernel)

def box27929_13_gram36 : Tree 12 := .split 0 0x0 3 7 (43755762762663) box27929_13_gram37 box27929_13_gram40
private theorem box27929_13_gram36_checked : box27929_13_gram36.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram36_run box27929_13_gram36_left_eq box27929_13_gram36_right_eq box27929_13_gram37_checked box27929_13_gram40_checked

def box27929_13_gram30 : Tree 12 := .split 1 0xb087 0 7 (116804087164257) box27929_13_gram31 box27929_13_gram36
private theorem box27929_13_gram30_checked : box27929_13_gram30.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram30_run box27929_13_gram30_left_eq box27929_13_gram30_right_eq box27929_13_gram31_checked box27929_13_gram36_checked

private def box27929_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram29_right.bind (run row27929Orientation.signs 4 0x3297b38797836173))).map Grid.toRows)
private def box27929_13_gram41_run0 : Option (Grid 12) := box27929_13_gram41_run0Rows.map Grid.ofRows
private theorem box27929_13_gram41_run0_eq : (box27929_13_gram29_right.bind (run row27929Orientation.signs 4 0x3297b38797836173)) = box27929_13_gram41_run0 := by decide +kernel

private theorem box27929_13_gram41_run : box27929_13_gram29_right.bind (run row27929Orientation.signs 4 0x3297b38797836173) = box27929_13_gram41_run0 :=
  box27929_13_gram41_run0_eq

private def box27929_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram41_run0 0 0 0 7 (116804087164257) false).map Grid.toRows)
private def box27929_13_gram41_left : Option (Grid 12) := box27929_13_gram41_leftRows.map Grid.ofRows
private theorem box27929_13_gram41_left_eq : splitChild? row27929Orientation.signs box27929_13_gram41_run0 0 0 0 7 (116804087164257) false = box27929_13_gram41_left := by decide +kernel

private def box27929_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram41_run0 0 0 0 7 (116804087164257) true).map Grid.toRows)
private def box27929_13_gram41_right : Option (Grid 12) := box27929_13_gram41_rightRows.map Grid.ofRows
private theorem box27929_13_gram41_right_eq : splitChild? row27929Orientation.signs box27929_13_gram41_run0 0 0 0 7 (116804087164257) true = box27929_13_gram41_right := by decide +kernel

private def box27929_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram41_left.bind (run row27929Orientation.signs 5 0x75b3a281213082733270))).map Grid.toRows)
private def box27929_13_gram42_run0 : Option (Grid 12) := box27929_13_gram42_run0Rows.map Grid.ofRows
private theorem box27929_13_gram42_run0_eq : (box27929_13_gram41_left.bind (run row27929Orientation.signs 5 0x75b3a281213082733270)) = box27929_13_gram42_run0 := by decide +kernel

private theorem box27929_13_gram42_run : box27929_13_gram41_left.bind (run row27929Orientation.signs 5 0x75b3a281213082733270) = box27929_13_gram42_run0 :=
  box27929_13_gram42_run0_eq

private def box27929_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram42_run0 0 0 3 7 (65832250626642) false).map Grid.toRows)
private def box27929_13_gram42_left : Option (Grid 12) := box27929_13_gram42_leftRows.map Grid.ofRows
private theorem box27929_13_gram42_left_eq : splitChild? row27929Orientation.signs box27929_13_gram42_run0 0 0 3 7 (65832250626642) false = box27929_13_gram42_left := by decide +kernel

private def box27929_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram42_run0 0 0 3 7 (65832250626642) true).map Grid.toRows)
private def box27929_13_gram42_right : Option (Grid 12) := box27929_13_gram42_rightRows.map Grid.ofRows
private theorem box27929_13_gram42_right_eq : splitChild? row27929Orientation.signs box27929_13_gram42_run0 0 0 3 7 (65832250626642) true = box27929_13_gram42_right := by decide +kernel

private def box27929_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram42_left.bind (run row27929Orientation.signs 16 0x71a5a174a75475b354a8b387a796a59695769783957376328571547132707130))).map Grid.toRows)
private def box27929_13_gram43_run0 : Option (Grid 12) := box27929_13_gram43_run0Rows.map Grid.ofRows
private theorem box27929_13_gram43_run0_eq : (box27929_13_gram42_left.bind (run row27929Orientation.signs 16 0x71a5a174a75475b354a8b387a796a59695769783957376328571547132707130)) = box27929_13_gram43_run0 := by decide +kernel

private theorem box27929_13_gram43_run : box27929_13_gram42_left.bind (run row27929Orientation.signs 16 0x71a5a174a75475b354a8b387a796a59695769783957376328571547132707130) = box27929_13_gram43_run0 :=
  box27929_13_gram43_run0_eq

def box27929_13_gram43 : Tree 12 := .close 16 0x71a5a174a75475b354a8b387a796a59695769783957376328571547132707130
private theorem box27929_13_gram43_checked : box27929_13_gram43.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram43_run (by decide +kernel)

private def box27929_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram42_right.bind (run row27929Orientation.signs 30 0xa17571a4a174a75475b3a162753254715321213054a83297b387a796a596a29652969576617575b352b3978395738573b27392737632537132707130))).map Grid.toRows)
private def box27929_13_gram44_run0 : Option (Grid 12) := box27929_13_gram44_run0Rows.map Grid.ofRows
private theorem box27929_13_gram44_run0_eq : (box27929_13_gram42_right.bind (run row27929Orientation.signs 30 0xa17571a4a174a75475b3a162753254715321213054a83297b387a796a596a29652969576617575b352b3978395738573b27392737632537132707130)) = box27929_13_gram44_run0 := by decide +kernel

private theorem box27929_13_gram44_run : box27929_13_gram42_right.bind (run row27929Orientation.signs 30 0xa17571a4a174a75475b3a162753254715321213054a83297b387a796a596a29652969576617575b352b3978395738573b27392737632537132707130) = box27929_13_gram44_run0 :=
  box27929_13_gram44_run0_eq

def box27929_13_gram44 : Tree 12 := .close 30 0xa17571a4a174a75475b3a162753254715321213054a83297b387a796a596a29652969576617575b352b3978395738573b27392737632537132707130
private theorem box27929_13_gram44_checked : box27929_13_gram44.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram44_run (by decide +kernel)

def box27929_13_gram42 : Tree 12 := .split 5 0x75b3a281213082733270 3 7 (65832250626642) box27929_13_gram43 box27929_13_gram44
private theorem box27929_13_gram42_checked : box27929_13_gram42.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram42_run box27929_13_gram42_left_eq box27929_13_gram42_right_eq box27929_13_gram43_checked box27929_13_gram44_checked

private def box27929_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram41_right.bind (run row27929Orientation.signs 32 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b397839573b27370927632927032709720b398739863973297b98775b39083b973807370927632927097206397329790839720a276809390838073907276323270))).map Grid.toRows)
private def box27929_13_gram45_run0 : Option (Grid 12) := box27929_13_gram45_run0Rows.map Grid.ofRows
private theorem box27929_13_gram45_run0_eq : (box27929_13_gram41_right.bind (run row27929Orientation.signs 32 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b397839573b27370927632927032709720b398739863973297b98775b39083b973807370927632927097206397329790839720a276809390838073907276323270)) = box27929_13_gram45_run0 := by decide +kernel

private def box27929_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram45_run0.bind (run row27929Orientation.signs 27 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b3))).map Grid.toRows)
private def box27929_13_gram45_run32 : Option (Grid 12) := box27929_13_gram45_run32Rows.map Grid.ofRows
private theorem box27929_13_gram45_run32_eq : (box27929_13_gram45_run0.bind (run row27929Orientation.signs 27 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b3)) = box27929_13_gram45_run32 := by decide +kernel

private theorem box27929_13_gram45_run : box27929_13_gram41_right.bind (run row27929Orientation.signs 59 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b397839573b27370927632927032709720b398739863973297b98775b39083b973807370927632927097206397329790839720a276809390838073907276323270) = box27929_13_gram45_run32 :=
  run_from_eq row27929Orientation.signs 32 27 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b397839573b27370927632927032709720b398739863973297b98775b39083b973807370927632927097206397329790839720a276809390838073907276323270 box27929_13_gram45_run0_eq (box27929_13_gram45_run32_eq)

def box27929_13_gram45 : Tree 12 := .close 59 0xa265a57452b3a7939783b27353b2a372a3627532547132707130b398739863973297b987b387a796a5967596a2965296957675b352b397839573b27370927632927032709720b398739863973297b98775b39083b973807370927632927097206397329790839720a276809390838073907276323270
private theorem box27929_13_gram45_checked : box27929_13_gram45.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram45_run (by decide +kernel)

def box27929_13_gram41 : Tree 12 := .split 4 0x3297b38797836173 0 7 (116804087164257) box27929_13_gram42 box27929_13_gram45
private theorem box27929_13_gram41_checked : box27929_13_gram41.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram41_run box27929_13_gram41_left_eq box27929_13_gram41_right_eq box27929_13_gram42_checked box27929_13_gram45_checked

def box27929_13_gram29 : Tree 12 := .split 1 0x7681 3 7 (54794006694653) box27929_13_gram30 box27929_13_gram41
private theorem box27929_13_gram29_checked : box27929_13_gram29.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram29_run box27929_13_gram29_left_eq box27929_13_gram29_right_eq box27929_13_gram30_checked box27929_13_gram41_checked

private theorem box27929_13_gram46_run : box27929_13_gram28_right.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram28_right :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram28_right

private def box27929_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram28_right 0 0 3 7 (54794006694653) false).map Grid.toRows)
private def box27929_13_gram46_left : Option (Grid 12) := box27929_13_gram46_leftRows.map Grid.ofRows
private theorem box27929_13_gram46_left_eq : splitChild? row27929Orientation.signs box27929_13_gram28_right 0 0 3 7 (54794006694653) false = box27929_13_gram46_left := by decide +kernel

private def box27929_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram28_right 0 0 3 7 (54794006694653) true).map Grid.toRows)
private def box27929_13_gram46_right : Option (Grid 12) := box27929_13_gram46_rightRows.map Grid.ofRows
private theorem box27929_13_gram46_right_eq : splitChild? row27929Orientation.signs box27929_13_gram28_right 0 0 3 7 (54794006694653) true = box27929_13_gram46_right := by decide +kernel

private theorem box27929_13_gram47_run : box27929_13_gram46_left.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram46_left :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram46_left

private def box27929_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram46_left 0 0 0 7 (147676750042089) false).map Grid.toRows)
private def box27929_13_gram47_left : Option (Grid 12) := box27929_13_gram47_leftRows.map Grid.ofRows
private theorem box27929_13_gram47_left_eq : splitChild? row27929Orientation.signs box27929_13_gram46_left 0 0 0 7 (147676750042089) false = box27929_13_gram47_left := by decide +kernel

private def box27929_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram46_left 0 0 0 7 (147676750042089) true).map Grid.toRows)
private def box27929_13_gram47_right : Option (Grid 12) := box27929_13_gram47_rightRows.map Grid.ofRows
private theorem box27929_13_gram47_right_eq : splitChild? row27929Orientation.signs box27929_13_gram46_left 0 0 0 7 (147676750042089) true = box27929_13_gram47_right := by decide +kernel

private theorem box27929_13_gram48_run : box27929_13_gram47_left.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram47_left :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram47_left

private def box27929_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram47_left 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27929_13_gram48_left : Option (Grid 12) := box27929_13_gram48_leftRows.map Grid.ofRows
private theorem box27929_13_gram48_left_eq : splitChild? row27929Orientation.signs box27929_13_gram47_left 0 0 3 7 (43755762762663) false = box27929_13_gram48_left := by decide +kernel

private def box27929_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram47_left 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27929_13_gram48_right : Option (Grid 12) := box27929_13_gram48_rightRows.map Grid.ofRows
private theorem box27929_13_gram48_right_eq : splitChild? row27929Orientation.signs box27929_13_gram47_left 0 0 3 7 (43755762762663) true = box27929_13_gram48_right := by decide +kernel

private def box27929_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram48_left.bind (run row27929Orientation.signs 32 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371537161b575b3b6737563716363715371b19861b575b3b67391737563b132537121908130b38775b397839083b27391736173217380737563b932763232707130))).map Grid.toRows)
private def box27929_13_gram49_run0 : Option (Grid 12) := box27929_13_gram49_run0Rows.map Grid.ofRows
private theorem box27929_13_gram49_run0_eq : (box27929_13_gram48_left.bind (run row27929Orientation.signs 32 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371537161b575b3b6737563716363715371b19861b575b3b67391737563b132537121908130b38775b397839083b27391736173217380737563b932763232707130)) = box27929_13_gram49_run0 := by decide +kernel

private def box27929_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram49_run0.bind (run row27929Orientation.signs 31 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371))).map Grid.toRows)
private def box27929_13_gram49_run32 : Option (Grid 12) := box27929_13_gram49_run32Rows.map Grid.ofRows
private theorem box27929_13_gram49_run32_eq : (box27929_13_gram49_run0.bind (run row27929Orientation.signs 31 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371)) = box27929_13_gram49_run32 := by decide +kernel

private theorem box27929_13_gram49_run : box27929_13_gram48_left.bind (run row27929Orientation.signs 63 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371537161b575b3b6737563716363715371b19861b575b3b67391737563b132537121908130b38775b397839083b27391736173217380737563b932763232707130) = box27929_13_gram49_run32 :=
  run_from_eq row27929Orientation.signs 32 31 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371537161b575b3b6737563716363715371b19861b575b3b67391737563b132537121908130b38775b397839083b27391736173217380737563b932763232707130 box27929_13_gram49_run0_eq (box27929_13_gram49_run32_eq)

def box27929_13_gram49 : Tree 12 := .close 63 0x1063607276535371537661b575b37563716363715371b19881b7537661b5b16575b3b673917375637163765363715371537661b575b3b673756371636371537161b575b3b6737563716363715371b19861b575b3b67391737563b132537121908130b38775b397839083b27391736173217380737563b932763232707130
private theorem box27929_13_gram49_checked : box27929_13_gram49.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram49_run (by decide +kernel)

private def box27929_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram48_right.bind (run row27929Orientation.signs 23 0xb631b321219663b561b5b165b67392736173b6537632b13221906397b38797839083b27391738073763232707130))).map Grid.toRows)
private def box27929_13_gram50_run0 : Option (Grid 12) := box27929_13_gram50_run0Rows.map Grid.ofRows
private theorem box27929_13_gram50_run0_eq : (box27929_13_gram48_right.bind (run row27929Orientation.signs 23 0xb631b321219663b561b5b165b67392736173b6537632b13221906397b38797839083b27391738073763232707130)) = box27929_13_gram50_run0 := by decide +kernel

private theorem box27929_13_gram50_run : box27929_13_gram48_right.bind (run row27929Orientation.signs 23 0xb631b321219663b561b5b165b67392736173b6537632b13221906397b38797839083b27391738073763232707130) = box27929_13_gram50_run0 :=
  box27929_13_gram50_run0_eq

def box27929_13_gram50 : Tree 12 := .close 23 0xb631b321219663b561b5b165b67392736173b6537632b13221906397b38797839083b27391738073763232707130
private theorem box27929_13_gram50_checked : box27929_13_gram50.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram50_run (by decide +kernel)

def box27929_13_gram48 : Tree 12 := .split 0 0x0 3 7 (43755762762663) box27929_13_gram49 box27929_13_gram50
private theorem box27929_13_gram48_checked : box27929_13_gram48.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram48_run box27929_13_gram48_left_eq box27929_13_gram48_right_eq box27929_13_gram49_checked box27929_13_gram50_checked

private def box27929_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram47_right.bind (run row27929Orientation.signs 26 0x106360727691637161b5b673763232b0b398b198b987b28771908270913081309720b08782938093b97391738073907232707130))).map Grid.toRows)
private def box27929_13_gram51_run0 : Option (Grid 12) := box27929_13_gram51_run0Rows.map Grid.ofRows
private theorem box27929_13_gram51_run0_eq : (box27929_13_gram47_right.bind (run row27929Orientation.signs 26 0x106360727691637161b5b673763232b0b398b198b987b28771908270913081309720b08782938093b97391738073907232707130)) = box27929_13_gram51_run0 := by decide +kernel

private theorem box27929_13_gram51_run : box27929_13_gram47_right.bind (run row27929Orientation.signs 26 0x106360727691637161b5b673763232b0b398b198b987b28771908270913081309720b08782938093b97391738073907232707130) = box27929_13_gram51_run0 :=
  box27929_13_gram51_run0_eq

def box27929_13_gram51 : Tree 12 := .close 26 0x106360727691637161b5b673763232b0b398b198b987b28771908270913081309720b08782938093b97391738073907232707130
private theorem box27929_13_gram51_checked : box27929_13_gram51.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram51_run (by decide +kernel)

def box27929_13_gram47 : Tree 12 := .split 0 0x0 0 7 (147676750042089) box27929_13_gram48 box27929_13_gram51
private theorem box27929_13_gram47_checked : box27929_13_gram47.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram47_run box27929_13_gram47_left_eq box27929_13_gram47_right_eq box27929_13_gram48_checked box27929_13_gram51_checked

private def box27929_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram46_right.bind (run row27929Orientation.signs 8 0x80737092809390838073709290729783))).map Grid.toRows)
private def box27929_13_gram52_run0 : Option (Grid 12) := box27929_13_gram52_run0Rows.map Grid.ofRows
private theorem box27929_13_gram52_run0_eq : (box27929_13_gram46_right.bind (run row27929Orientation.signs 8 0x80737092809390838073709290729783)) = box27929_13_gram52_run0 := by decide +kernel

private theorem box27929_13_gram52_run : box27929_13_gram46_right.bind (run row27929Orientation.signs 8 0x80737092809390838073709290729783) = box27929_13_gram52_run0 :=
  box27929_13_gram52_run0_eq

def box27929_13_gram52 : Tree 12 := .close 8 0x80737092809390838073709290729783
private theorem box27929_13_gram52_checked : box27929_13_gram52.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram52_run (by decide +kernel)

def box27929_13_gram46 : Tree 12 := .split 0 0x0 3 7 (54794006694653) box27929_13_gram47 box27929_13_gram52
private theorem box27929_13_gram46_checked : box27929_13_gram46.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram46_run box27929_13_gram46_left_eq box27929_13_gram46_right_eq box27929_13_gram47_checked box27929_13_gram52_checked

def box27929_13_gram28 : Tree 12 := .split 3 0x9175719075b3 0 7 (132240418603173) box27929_13_gram29 box27929_13_gram46
private theorem box27929_13_gram28_checked : box27929_13_gram28.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram28_run box27929_13_gram28_left_eq box27929_13_gram28_right_eq box27929_13_gram29_checked box27929_13_gram46_checked

private def box27929_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram27_right.bind (run row27929Orientation.signs 3 0xb38797837653))).map Grid.toRows)
private def box27929_13_gram53_run0 : Option (Grid 12) := box27929_13_gram53_run0Rows.map Grid.ofRows
private theorem box27929_13_gram53_run0_eq : (box27929_13_gram27_right.bind (run row27929Orientation.signs 3 0xb38797837653)) = box27929_13_gram53_run0 := by decide +kernel

private theorem box27929_13_gram53_run : box27929_13_gram27_right.bind (run row27929Orientation.signs 3 0xb38797837653) = box27929_13_gram53_run0 :=
  box27929_13_gram53_run0_eq

private def box27929_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram53_run0 0 0 0 7 (127602554325097) false).map Grid.toRows)
private def box27929_13_gram53_left : Option (Grid 12) := box27929_13_gram53_leftRows.map Grid.ofRows
private theorem box27929_13_gram53_left_eq : splitChild? row27929Orientation.signs box27929_13_gram53_run0 0 0 0 7 (127602554325097) false = box27929_13_gram53_left := by decide +kernel

private def box27929_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram53_run0 0 0 0 7 (127602554325097) true).map Grid.toRows)
private def box27929_13_gram53_right : Option (Grid 12) := box27929_13_gram53_rightRows.map Grid.ofRows
private theorem box27929_13_gram53_right_eq : splitChild? row27929Orientation.signs box27929_13_gram53_run0 0 0 0 7 (127602554325097) true = box27929_13_gram53_right := by decide +kernel

private theorem box27929_13_gram54_run : box27929_13_gram53_left.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram53_left :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram53_left

private def box27929_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram53_left 0 0 3 7 (98946982422611) false).map Grid.toRows)
private def box27929_13_gram54_left : Option (Grid 12) := box27929_13_gram54_leftRows.map Grid.ofRows
private theorem box27929_13_gram54_left_eq : splitChild? row27929Orientation.signs box27929_13_gram53_left 0 0 3 7 (98946982422611) false = box27929_13_gram54_left := by decide +kernel

private def box27929_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram53_left 0 0 3 7 (98946982422611) true).map Grid.toRows)
private def box27929_13_gram54_right : Option (Grid 12) := box27929_13_gram54_rightRows.map Grid.ofRows
private theorem box27929_13_gram54_right_eq : splitChild? row27929Orientation.signs box27929_13_gram53_left 0 0 3 7 (98946982422611) true = box27929_13_gram54_right := by decide +kernel

private def box27929_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram54_left.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a296617575b39073709276215321927032707130617575b352b3b973b2739073607370929072a28176215321927021303297b38752b39783b27382736173907332707130))).map Grid.toRows)
private def box27929_13_gram55_run0 : Option (Grid 12) := box27929_13_gram55_run0Rows.map Grid.ofRows
private theorem box27929_13_gram55_run0_eq : (box27929_13_gram54_left.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a296617575b39073709276215321927032707130617575b352b3b973b2739073607370929072a28176215321927021303297b38752b39783b27382736173907332707130)) = box27929_13_gram55_run0 := by decide +kernel

private def box27929_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram55_run0.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a2966175))).map Grid.toRows)
private def box27929_13_gram55_run32 : Option (Grid 12) := box27929_13_gram55_run32Rows.map Grid.ofRows
private theorem box27929_13_gram55_run32_eq : (box27929_13_gram55_run0.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a2966175)) = box27929_13_gram55_run32 := by decide +kernel

private def box27929_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram55_run32.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162))).map Grid.toRows)
private def box27929_13_gram55_run64 : Option (Grid 12) := box27929_13_gram55_run64Rows.map Grid.ofRows
private theorem box27929_13_gram55_run64_eq : (box27929_13_gram55_run32.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162)) = box27929_13_gram55_run64 := by decide +kernel

private def box27929_13_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram55_run64.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062))).map Grid.toRows)
private def box27929_13_gram55_run96 : Option (Grid 12) := box27929_13_gram55_run96Rows.map Grid.ofRows
private theorem box27929_13_gram55_run96_eq : (box27929_13_gram55_run64.bind (run row27929Orientation.signs 32 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062)) = box27929_13_gram55_run96 := by decide +kernel

private def box27929_13_gram55_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram55_run96.bind (run row27929Orientation.signs 16 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a751))).map Grid.toRows)
private def box27929_13_gram55_run128 : Option (Grid 12) := box27929_13_gram55_run128Rows.map Grid.ofRows
private theorem box27929_13_gram55_run128_eq : (box27929_13_gram55_run96.bind (run row27929Orientation.signs 16 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a751)) = box27929_13_gram55_run128 := by decide +kernel

private theorem box27929_13_gram55_run : box27929_13_gram54_left.bind (run row27929Orientation.signs 144 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a296617575b39073709276215321927032707130617575b352b3b973b2739073607370929072a28176215321927021303297b38752b39783b27382736173907332707130) = box27929_13_gram55_run128 :=
  run_from_eq row27929Orientation.signs 32 112 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a296617575b39073709276215321927032707130617575b352b3b973b2739073607370929072a28176215321927021303297b38752b39783b27382736173907332707130 box27929_13_gram55_run0_eq (run_from_eq row27929Orientation.signs 32 80 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a2966175 box27929_13_gram55_run32_eq (run_from_eq row27929Orientation.signs 32 48 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162 box27929_13_gram55_run64_eq (run_from_eq row27929Orientation.signs 32 16 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062 box27929_13_gram55_run96_eq (box27929_13_gram55_run128_eq))))

def box27929_13_gram55 : Tree 12 := .close 144 0x8031813081b780b7b1a571a5b0a5ba74a174a75475a1a081a571b4715471a75154a8a5969576b1a5a17571a4ba74a174a75475b39573547176215321a7907130213085baba96a5969576a175617571a4ba74a75475b352b395737092a162a062b132a0815471a74176215321a790b4709270327081307130213054a85097b087a596a29695766175a17475b352b395738573b27390738073b65370926092a162a062a08185717621532192703270813071302130a796a2966175a17475b352b3b2739073807370926092a162a062762153219270327071302130a796a296617575b39073709276215321927032707130617575b352b3b973b2739073607370929072a28176215321927021303297b38752b39783b27382736173907332707130
private theorem box27929_13_gram55_checked : box27929_13_gram55.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram55_run (by decide +kernel)

private def box27929_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram54_right.bind (run row27929Orientation.signs 32 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a0629132408195715471762153218290948091802180947084709270827032708130713063976097b0874087a296617575b352b380937093b973b27390738073b6537092609290729162a28176215321927021303297b38752b3978382736173907332707130))).map Grid.toRows)
private def box27929_13_gram56_run0 : Option (Grid 12) := box27929_13_gram56_run0Rows.map Grid.ofRows
private theorem box27929_13_gram56_run0_eq : (box27929_13_gram54_right.bind (run row27929Orientation.signs 32 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a0629132408195715471762153218290948091802180947084709270827032708130713063976097b0874087a296617575b352b380937093b973b27390738073b6537092609290729162a28176215321927021303297b38752b3978382736173907332707130)) = box27929_13_gram56_run0 := by decide +kernel

private def box27929_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram56_run0.bind (run row27929Orientation.signs 32 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a062913240819571547176215321829094809180218094708470927082703270813071306397))).map Grid.toRows)
private def box27929_13_gram56_run32 : Option (Grid 12) := box27929_13_gram56_run32Rows.map Grid.ofRows
private theorem box27929_13_gram56_run32_eq : (box27929_13_gram56_run0.bind (run row27929Orientation.signs 32 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a062913240819571547176215321829094809180218094708470927082703270813071306397)) = box27929_13_gram56_run32 := by decide +kernel

private def box27929_13_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram56_run32.bind (run row27929Orientation.signs 32 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a084))).map Grid.toRows)
private def box27929_13_gram56_run64 : Option (Grid 12) := box27929_13_gram56_run64Rows.map Grid.ofRows
private theorem box27929_13_gram56_run64_eq : (box27929_13_gram56_run32.bind (run row27929Orientation.signs 32 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a084)) = box27929_13_gram56_run64 := by decide +kernel

private def box27929_13_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram56_run64.bind (run row27929Orientation.signs 6 0x309880b790b5b0a5ba748093))).map Grid.toRows)
private def box27929_13_gram56_run96 : Option (Grid 12) := box27929_13_gram56_run96Rows.map Grid.ofRows
private theorem box27929_13_gram56_run96_eq : (box27929_13_gram56_run64.bind (run row27929Orientation.signs 6 0x309880b790b5b0a5ba748093)) = box27929_13_gram56_run96 := by decide +kernel

private theorem box27929_13_gram56_run : box27929_13_gram54_right.bind (run row27929Orientation.signs 102 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a0629132408195715471762153218290948091802180947084709270827032708130713063976097b0874087a296617575b352b380937093b973b27390738073b6537092609290729162a28176215321927021303297b38752b3978382736173907332707130) = box27929_13_gram56_run96 :=
  run_from_eq row27929Orientation.signs 32 70 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a0629132408195715471762153218290948091802180947084709270827032708130713063976097b0874087a296617575b352b380937093b973b27390738073b6537092609290729162a28176215321927021303297b38752b3978382736173907332707130 box27929_13_gram56_run0_eq (run_from_eq row27929Orientation.signs 32 38 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a062913240819571547176215321829094809180218094708470927082703270813071306397 box27929_13_gram56_run32_eq (run_from_eq row27929Orientation.signs 32 6 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a084 box27929_13_gram56_run64_eq (box27929_13_gram56_run96_eq)))

def box27929_13_gram56 : Tree 12 := .close 102 0x309880b790b5b0a5ba7480939073b463b953b6537092a0624391a08195714351a721b621532194a0a890a180218082709130713064a963975097b287b187b087a796a596a29660b5a184a08475b38293819380939283b673957390735073619270926092b182a0629132408195715471762153218290948091802180947084709270827032708130713063976097b0874087a296617575b352b380937093b973b27390738073b6537092609290729162a28176215321927021303297b38752b3978382736173907332707130
private theorem box27929_13_gram56_checked : box27929_13_gram56.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram56_run (by decide +kernel)

def box27929_13_gram54 : Tree 12 := .split 0 0x0 3 7 (98946982422611) box27929_13_gram55 box27929_13_gram56
private theorem box27929_13_gram54_checked : box27929_13_gram54.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram54_run box27929_13_gram54_left_eq box27929_13_gram54_right_eq box27929_13_gram55_checked box27929_13_gram56_checked

private def box27929_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram53_right.bind (run row27929Orientation.signs 6 0x807373808093807370929072))).map Grid.toRows)
private def box27929_13_gram57_run0 : Option (Grid 12) := box27929_13_gram57_run0Rows.map Grid.ofRows
private theorem box27929_13_gram57_run0_eq : (box27929_13_gram53_right.bind (run row27929Orientation.signs 6 0x807373808093807370929072)) = box27929_13_gram57_run0 := by decide +kernel

private theorem box27929_13_gram57_run : box27929_13_gram53_right.bind (run row27929Orientation.signs 6 0x807373808093807370929072) = box27929_13_gram57_run0 :=
  box27929_13_gram57_run0_eq

def box27929_13_gram57 : Tree 12 := .close 6 0x807373808093807370929072
private theorem box27929_13_gram57_checked : box27929_13_gram57.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram57_run (by decide +kernel)

def box27929_13_gram53 : Tree 12 := .split 3 0xb38797837653 0 7 (127602554325097) box27929_13_gram54 box27929_13_gram57
private theorem box27929_13_gram53_checked : box27929_13_gram53.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram53_run box27929_13_gram53_left_eq box27929_13_gram53_right_eq box27929_13_gram54_checked box27929_13_gram57_checked

def box27929_13_gram27 : Tree 12 := .split 0 0x0 3 7 (76870494558632) box27929_13_gram28 box27929_13_gram53
theorem box27929_13_gram27_checked : box27929_13_gram27.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram27_run box27929_13_gram27_left_eq box27929_13_gram27_right_eq box27929_13_gram28_checked box27929_13_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
