module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

/-! # Gram checks for row 27141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_14_gram13_run : box27141_14_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_14_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_14_gram1_right

private def box27141_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram1_right 0 0 1 6 (76870494558632) false).map Grid.toRows)
private def box27141_14_gram13_left : Option (Grid 12) := box27141_14_gram13_leftRows.map Grid.ofRows
private theorem box27141_14_gram13_left_eq : splitChild? row27141Orientation.signs box27141_14_gram1_right 0 0 1 6 (76870494558632) false = box27141_14_gram13_left := by decide +kernel

private def box27141_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram1_right 0 0 1 6 (76870494558632) true).map Grid.toRows)
private def box27141_14_gram13_right : Option (Grid 12) := box27141_14_gram13_rightRows.map Grid.ofRows
private theorem box27141_14_gram13_right_eq : splitChild? row27141Orientation.signs box27141_14_gram1_right 0 0 1 6 (76870494558632) true = box27141_14_gram13_right := by decide +kernel

private def box27141_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram13_left.bind (run row27141Orientation.signs 11 0xba61ba51ba41a1b6b1a6ba9661b5b165a164b691ba61))).map Grid.toRows)
private def box27141_14_gram14_run0 : Option (Grid 12) := box27141_14_gram14_run0Rows.map Grid.ofRows
private theorem box27141_14_gram14_run0_eq : (box27141_14_gram13_left.bind (run row27141Orientation.signs 11 0xba61ba51ba41a1b6b1a6ba9661b5b165a164b691ba61)) = box27141_14_gram14_run0 := by decide +kernel

private theorem box27141_14_gram14_run : box27141_14_gram13_left.bind (run row27141Orientation.signs 11 0xba61ba51ba41a1b6b1a6ba9661b5b165a164b691ba61) = box27141_14_gram14_run0 :=
  box27141_14_gram14_run0_eq

def box27141_14_gram14 : Tree 12 := .close 11 0xba61ba51ba41a1b6b1a6ba9661b5b165a164b691ba61
private theorem box27141_14_gram14_checked : box27141_14_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram14_run (by decide +kernel)

private def box27141_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram13_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_14_gram15_run0 : Option (Grid 12) := box27141_14_gram15_run0Rows.map Grid.ofRows
private theorem box27141_14_gram15_run0_eq : (box27141_14_gram13_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_14_gram15_run0 := by decide +kernel

private theorem box27141_14_gram15_run : box27141_14_gram13_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_14_gram15_run0 :=
  box27141_14_gram15_run0_eq

private def box27141_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram15_run0 0 0 4 6 (-55356397466415) false).map Grid.toRows)
private def box27141_14_gram15_left : Option (Grid 12) := box27141_14_gram15_leftRows.map Grid.ofRows
private theorem box27141_14_gram15_left_eq : splitChild? row27141Orientation.signs box27141_14_gram15_run0 0 0 4 6 (-55356397466415) false = box27141_14_gram15_left := by decide +kernel

private def box27141_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram15_run0 0 0 4 6 (-55356397466415) true).map Grid.toRows)
private def box27141_14_gram15_right : Option (Grid 12) := box27141_14_gram15_rightRows.map Grid.ofRows
private theorem box27141_14_gram15_right_eq : splitChild? row27141Orientation.signs box27141_14_gram15_run0 0 0 4 6 (-55356397466415) true = box27141_14_gram15_right := by decide +kernel

private def box27141_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram15_left.bind (run row27141Orientation.signs 6 0x6394a04193a463a4a194a964))).map Grid.toRows)
private def box27141_14_gram16_run0 : Option (Grid 12) := box27141_14_gram16_run0Rows.map Grid.ofRows
private theorem box27141_14_gram16_run0_eq : (box27141_14_gram15_left.bind (run row27141Orientation.signs 6 0x6394a04193a463a4a194a964)) = box27141_14_gram16_run0 := by decide +kernel

private theorem box27141_14_gram16_run : box27141_14_gram15_left.bind (run row27141Orientation.signs 6 0x6394a04193a463a4a194a964) = box27141_14_gram16_run0 :=
  box27141_14_gram16_run0_eq

private def box27141_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram16_run0 0 0 1 6 (98946982422611) false).map Grid.toRows)
private def box27141_14_gram16_left : Option (Grid 12) := box27141_14_gram16_leftRows.map Grid.ofRows
private theorem box27141_14_gram16_left_eq : splitChild? row27141Orientation.signs box27141_14_gram16_run0 0 0 1 6 (98946982422611) false = box27141_14_gram16_left := by decide +kernel

private def box27141_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram16_run0 0 0 1 6 (98946982422611) true).map Grid.toRows)
private def box27141_14_gram16_right : Option (Grid 12) := box27141_14_gram16_rightRows.map Grid.ofRows
private theorem box27141_14_gram16_right_eq : splitChild? row27141Orientation.signs box27141_14_gram16_run0 0 0 1 6 (98946982422611) true = box27141_14_gram16_right := by decide +kernel

private def box27141_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram16_left.bind (run row27141Orientation.signs 2 0x43616341))).map Grid.toRows)
private def box27141_14_gram17_run0 : Option (Grid 12) := box27141_14_gram17_run0Rows.map Grid.ofRows
private theorem box27141_14_gram17_run0_eq : (box27141_14_gram16_left.bind (run row27141Orientation.signs 2 0x43616341)) = box27141_14_gram17_run0 := by decide +kernel

private theorem box27141_14_gram17_run : box27141_14_gram16_left.bind (run row27141Orientation.signs 2 0x43616341) = box27141_14_gram17_run0 :=
  box27141_14_gram17_run0_eq

def box27141_14_gram17 : Tree 12 := .close 2 0x43616341
private theorem box27141_14_gram17_checked : box27141_14_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram17_run (by decide +kernel)

private def box27141_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram16_right.bind (run row27141Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27141_14_gram18_run0 : Option (Grid 12) := box27141_14_gram18_run0Rows.map Grid.ofRows
private theorem box27141_14_gram18_run0_eq : (box27141_14_gram16_right.bind (run row27141Orientation.signs 1 0x86b9)) = box27141_14_gram18_run0 := by decide +kernel

private theorem box27141_14_gram18_run : box27141_14_gram16_right.bind (run row27141Orientation.signs 1 0x86b9) = box27141_14_gram18_run0 :=
  box27141_14_gram18_run0_eq

private def box27141_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram18_run0 0 0 4 6 (-68645415070268) false).map Grid.toRows)
private def box27141_14_gram18_left : Option (Grid 12) := box27141_14_gram18_leftRows.map Grid.ofRows
private theorem box27141_14_gram18_left_eq : splitChild? row27141Orientation.signs box27141_14_gram18_run0 0 0 4 6 (-68645415070268) false = box27141_14_gram18_left := by decide +kernel

private def box27141_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram18_run0 0 0 4 6 (-68645415070268) true).map Grid.toRows)
private def box27141_14_gram18_right : Option (Grid 12) := box27141_14_gram18_rightRows.map Grid.ofRows
private theorem box27141_14_gram18_right_eq : splitChild? row27141Orientation.signs box27141_14_gram18_run0 0 0 4 6 (-68645415070268) true = box27141_14_gram18_right := by decide +kernel

private def box27141_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram18_left.bind (run row27141Orientation.signs 7 0x849393a463a490a460a46394a964))).map Grid.toRows)
private def box27141_14_gram19_run0 : Option (Grid 12) := box27141_14_gram19_run0Rows.map Grid.ofRows
private theorem box27141_14_gram19_run0_eq : (box27141_14_gram18_left.bind (run row27141Orientation.signs 7 0x849393a463a490a460a46394a964)) = box27141_14_gram19_run0 := by decide +kernel

private theorem box27141_14_gram19_run : box27141_14_gram18_left.bind (run row27141Orientation.signs 7 0x849393a463a490a460a46394a964) = box27141_14_gram19_run0 :=
  box27141_14_gram19_run0_eq

private def box27141_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram19_run0 0 0 1 6 (109985226354600) false).map Grid.toRows)
private def box27141_14_gram19_left : Option (Grid 12) := box27141_14_gram19_leftRows.map Grid.ofRows
private theorem box27141_14_gram19_left_eq : splitChild? row27141Orientation.signs box27141_14_gram19_run0 0 0 1 6 (109985226354600) false = box27141_14_gram19_left := by decide +kernel

private def box27141_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram19_run0 0 0 1 6 (109985226354600) true).map Grid.toRows)
private def box27141_14_gram19_right : Option (Grid 12) := box27141_14_gram19_rightRows.map Grid.ofRows
private theorem box27141_14_gram19_right_eq : splitChild? row27141Orientation.signs box27141_14_gram19_run0 0 0 1 6 (109985226354600) true = box27141_14_gram19_right := by decide +kernel

private def box27141_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram19_left.bind (run row27141Orientation.signs 6 0x109660919140906460416031))).map Grid.toRows)
private def box27141_14_gram20_run0 : Option (Grid 12) := box27141_14_gram20_run0Rows.map Grid.ofRows
private theorem box27141_14_gram20_run0_eq : (box27141_14_gram19_left.bind (run row27141Orientation.signs 6 0x109660919140906460416031)) = box27141_14_gram20_run0 := by decide +kernel

private theorem box27141_14_gram20_run : box27141_14_gram19_left.bind (run row27141Orientation.signs 6 0x109660919140906460416031) = box27141_14_gram20_run0 :=
  box27141_14_gram20_run0_eq

def box27141_14_gram20 : Tree 12 := .close 6 0x109660919140906460416031
private theorem box27141_14_gram20_checked : box27141_14_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram20_run (by decide +kernel)

private def box27141_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram19_right.bind (run row27141Orientation.signs 5 0x86b9b065b69150616031))).map Grid.toRows)
private def box27141_14_gram21_run0 : Option (Grid 12) := box27141_14_gram21_run0Rows.map Grid.ofRows
private theorem box27141_14_gram21_run0_eq : (box27141_14_gram19_right.bind (run row27141Orientation.signs 5 0x86b9b065b69150616031)) = box27141_14_gram21_run0 := by decide +kernel

private theorem box27141_14_gram21_run : box27141_14_gram19_right.bind (run row27141Orientation.signs 5 0x86b9b065b69150616031) = box27141_14_gram21_run0 :=
  box27141_14_gram21_run0_eq

private def box27141_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram21_run0 0 0 4 6 (-75289923872194) false).map Grid.toRows)
private def box27141_14_gram21_left : Option (Grid 12) := box27141_14_gram21_leftRows.map Grid.ofRows
private theorem box27141_14_gram21_left_eq : splitChild? row27141Orientation.signs box27141_14_gram21_run0 0 0 4 6 (-75289923872194) false = box27141_14_gram21_left := by decide +kernel

private def box27141_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram21_run0 0 0 4 6 (-75289923872194) true).map Grid.toRows)
private def box27141_14_gram21_right : Option (Grid 12) := box27141_14_gram21_rightRows.map Grid.ofRows
private theorem box27141_14_gram21_right_eq : splitChild? row27141Orientation.signs box27141_14_gram21_run0 0 0 4 6 (-75289923872194) true = box27141_14_gram21_right := by decide +kernel

private def box27141_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram21_left.bind (run row27141Orientation.signs 20 0x846398b1b16586948463b69186948493984391438091a36493649064b0618631603163a460a46394))).map Grid.toRows)
private def box27141_14_gram22_run0 : Option (Grid 12) := box27141_14_gram22_run0Rows.map Grid.ofRows
private theorem box27141_14_gram22_run0_eq : (box27141_14_gram21_left.bind (run row27141Orientation.signs 20 0x846398b1b16586948463b69186948493984391438091a36493649064b0618631603163a460a46394)) = box27141_14_gram22_run0 := by decide +kernel

private theorem box27141_14_gram22_run : box27141_14_gram21_left.bind (run row27141Orientation.signs 20 0x846398b1b16586948463b69186948493984391438091a36493649064b0618631603163a460a46394) = box27141_14_gram22_run0 :=
  box27141_14_gram22_run0_eq

private def box27141_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram22_run0 0 0 1 6 (115504348320595) false).map Grid.toRows)
private def box27141_14_gram22_left : Option (Grid 12) := box27141_14_gram22_leftRows.map Grid.ofRows
private theorem box27141_14_gram22_left_eq : splitChild? row27141Orientation.signs box27141_14_gram22_run0 0 0 1 6 (115504348320595) false = box27141_14_gram22_left := by decide +kernel

private def box27141_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram22_run0 0 0 1 6 (115504348320595) true).map Grid.toRows)
private def box27141_14_gram22_right : Option (Grid 12) := box27141_14_gram22_rightRows.map Grid.ofRows
private theorem box27141_14_gram22_right_eq : splitChild? row27141Orientation.signs box27141_14_gram22_run0 0 0 1 6 (115504348320595) true = box27141_14_gram22_right := by decide +kernel

private def box27141_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram22_left.bind (run row27141Orientation.signs 32 0x869484636382863298b186b1b691826181b982a7b16586b4b6849164a8638463a26386b1b691b4903250984086409140b165b06580949064b654846354635263a65353615261506163416041603121608640))).map Grid.toRows)
private def box27141_14_gram23_run0 : Option (Grid 12) := box27141_14_gram23_run0Rows.map Grid.ofRows
private theorem box27141_14_gram23_run0_eq : (box27141_14_gram22_left.bind (run row27141Orientation.signs 32 0x869484636382863298b186b1b691826181b982a7b16586b4b6849164a8638463a26386b1b691b4903250984086409140b165b06580949064b654846354635263a65353615261506163416041603121608640)) = box27141_14_gram23_run0 := by decide +kernel

private def box27141_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram23_run0.bind (run row27141Orientation.signs 9 0x869484636382863298b186b1b691826181b9))).map Grid.toRows)
private def box27141_14_gram23_run32 : Option (Grid 12) := box27141_14_gram23_run32Rows.map Grid.ofRows
private theorem box27141_14_gram23_run32_eq : (box27141_14_gram23_run0.bind (run row27141Orientation.signs 9 0x869484636382863298b186b1b691826181b9)) = box27141_14_gram23_run32 := by decide +kernel

private theorem box27141_14_gram23_run : box27141_14_gram22_left.bind (run row27141Orientation.signs 41 0x869484636382863298b186b1b691826181b982a7b16586b4b6849164a8638463a26386b1b691b4903250984086409140b165b06580949064b654846354635263a65353615261506163416041603121608640) = box27141_14_gram23_run32 :=
  run_from_eq row27141Orientation.signs 32 9 0x869484636382863298b186b1b691826181b982a7b16586b4b6849164a8638463a26386b1b691b4903250984086409140b165b06580949064b654846354635263a65353615261506163416041603121608640 box27141_14_gram23_run0_eq (box27141_14_gram23_run32_eq)

def box27141_14_gram23 : Tree 12 := .close 41 0x869484636382863298b186b1b691826181b982a7b16586b4b6849164a8638463a26386b1b691b4903250984086409140b165b06580949064b654846354635263a65353615261506163416041603121608640
private theorem box27141_14_gram23_checked : box27141_14_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram23_run (by decide +kernel)

private def box27141_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram22_right.bind (run row27141Orientation.signs 14 0x8640869484638640869498b1b09150413250b165b691546152615061))).map Grid.toRows)
private def box27141_14_gram24_run0 : Option (Grid 12) := box27141_14_gram24_run0Rows.map Grid.ofRows
private theorem box27141_14_gram24_run0_eq : (box27141_14_gram22_right.bind (run row27141Orientation.signs 14 0x8640869484638640869498b1b09150413250b165b691546152615061)) = box27141_14_gram24_run0 := by decide +kernel

private theorem box27141_14_gram24_run : box27141_14_gram22_right.bind (run row27141Orientation.signs 14 0x8640869484638640869498b1b09150413250b165b691546152615061) = box27141_14_gram24_run0 :=
  box27141_14_gram24_run0_eq

private def box27141_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram24_run0 0 0 4 6 (-78612178273157) false).map Grid.toRows)
private def box27141_14_gram24_left : Option (Grid 12) := box27141_14_gram24_leftRows.map Grid.ofRows
private theorem box27141_14_gram24_left_eq : splitChild? row27141Orientation.signs box27141_14_gram24_run0 0 0 4 6 (-78612178273157) false = box27141_14_gram24_left := by decide +kernel

private def box27141_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram24_run0 0 0 4 6 (-78612178273157) true).map Grid.toRows)
private def box27141_14_gram24_right : Option (Grid 12) := box27141_14_gram24_rightRows.map Grid.ofRows
private theorem box27141_14_gram24_right_eq : splitChild? row27141Orientation.signs box27141_14_gram24_run0 0 0 4 6 (-78612178273157) true = box27141_14_gram24_right := by decide +kernel

private def box27141_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram24_left.bind (run row27141Orientation.signs 32 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba9082a7a28773a68694b084a9649064a86384637632b091a2618261a651b49021603250864073a663a460a486948094b084a364a164a0649064846363416041b490))).map Grid.toRows)
private def box27141_14_gram25_run0 : Option (Grid 12) := box27141_14_gram25_run0Rows.map Grid.ofRows
private theorem box27141_14_gram25_run0_eq : (box27141_14_gram24_left.bind (run row27141Orientation.signs 32 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba9082a7a28773a68694b084a9649064a86384637632b091a2618261a651b49021603250864073a663a460a486948094b084a364a164a0649064846363416041b490)) = box27141_14_gram25_run0 := by decide +kernel

private def box27141_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram25_run0.bind (run row27141Orientation.signs 26 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba90))).map Grid.toRows)
private def box27141_14_gram25_run32 : Option (Grid 12) := box27141_14_gram25_run32Rows.map Grid.ofRows
private theorem box27141_14_gram25_run32_eq : (box27141_14_gram25_run0.bind (run row27141Orientation.signs 26 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba90)) = box27141_14_gram25_run32 := by decide +kernel

private theorem box27141_14_gram25_run : box27141_14_gram24_left.bind (run row27141Orientation.signs 58 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba9082a7a28773a68694b084a9649064a86384637632b091a2618261a651b49021603250864073a663a460a486948094b084a364a164a0649064846363416041b490) = box27141_14_gram25_run32 :=
  run_from_eq row27141Orientation.signs 32 26 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba9082a7a28773a68694b084a9649064a86384637632b091a2618261a651b49021603250864073a663a460a486948094b084a364a164a0649064846363416041b490 box27141_14_gram25_run0_eq (box27141_14_gram25_run32_eq)

def box27141_14_gram25 : Tree 12 := .close 58 0xa29882a792a682a6a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a26376328261862132a0ba9082a7a28773a68694b084a9649064a86384637632b091a2618261a651b49021603250864073a663a460a486948094b084a364a164a0649064846363416041b490
private theorem box27141_14_gram25_checked : box27141_14_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram25_run (by decide +kernel)

private def box27141_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram24_right.bind (run row27141Orientation.signs 32 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694b684a364a8638463a653a2537632536182615261b49021603250864073a6b065869463948094b084a364a06490648064846352635361506163416041b4908640))).map Grid.toRows)
private def box27141_14_gram26_run0 : Option (Grid 12) := box27141_14_gram26_run0Rows.map Grid.ofRows
private theorem box27141_14_gram26_run0_eq : (box27141_14_gram24_right.bind (run row27141Orientation.signs 32 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694b684a364a8638463a653a2537632536182615261b49021603250864073a6b065869463948094b084a364a06490648064846352635361506163416041b4908640)) = box27141_14_gram26_run0 := by decide +kernel

private def box27141_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram26_run0.bind (run row27141Orientation.signs 19 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694))).map Grid.toRows)
private def box27141_14_gram26_run32 : Option (Grid 12) := box27141_14_gram26_run32Rows.map Grid.ofRows
private theorem box27141_14_gram26_run32_eq : (box27141_14_gram26_run0.bind (run row27141Orientation.signs 19 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694)) = box27141_14_gram26_run32 := by decide +kernel

private theorem box27141_14_gram26_run : box27141_14_gram24_right.bind (run row27141Orientation.signs 51 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694b684a364a8638463a653a2537632536182615261b49021603250864073a6b065869463948094b084a364a06490648064846352635361506163416041b4908640) = box27141_14_gram26_run32 :=
  run_from_eq row27141Orientation.signs 32 19 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694b684a364a8638463a653a2537632536182615261b49021603250864073a6b065869463948094b084a364a06490648064846352635361506163416041b4908640 box27141_14_gram26_run0_eq (box27141_14_gram26_run32_eq)

def box27141_14_gram26 : Tree 12 := .close 51 0xa86282a7a287a8768694a8638463a263a653763298b18261862132a082a7a2877386b1658694b684a364a8638463a653a2537632536182615261b49021603250864073a6b065869463948094b084a364a06490648064846352635361506163416041b4908640
private theorem box27141_14_gram26_checked : box27141_14_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram26_run (by decide +kernel)

def box27141_14_gram24 : Tree 12 := .split 14 0x8640869484638640869498b1b09150413250b165b691546152615061 4 6 (-78612178273157) box27141_14_gram25 box27141_14_gram26
private theorem box27141_14_gram24_checked : box27141_14_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram24_run box27141_14_gram24_left_eq box27141_14_gram24_right_eq box27141_14_gram25_checked box27141_14_gram26_checked

def box27141_14_gram22 : Tree 12 := .split 20 0x846398b1b16586948463b69186948493984391438091a36493649064b0618631603163a460a46394 1 6 (115504348320595) box27141_14_gram23 box27141_14_gram24
private theorem box27141_14_gram22_checked : box27141_14_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram22_run box27141_14_gram22_left_eq box27141_14_gram22_right_eq box27141_14_gram23_checked box27141_14_gram24_checked

private def box27141_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram21_right.bind (run row27141Orientation.signs 32 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640b16586b48094b084b654846398b1546152615061b4902160864073a6b165b0658694639480946094a3649064b654846354635263a65386535361506163416041))).map Grid.toRows)
private def box27141_14_gram27_run0 : Option (Grid 12) := box27141_14_gram27_run0Rows.map Grid.ofRows
private theorem box27141_14_gram27_run0_eq : (box27141_14_gram21_right.bind (run row27141Orientation.signs 32 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640b16586b48094b084b654846398b1546152615061b4902160864073a6b165b0658694639480946094a3649064b654846354635263a65386535361506163416041)) = box27141_14_gram27_run0 := by decide +kernel

private def box27141_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram27_run0.bind (run row27141Orientation.signs 25 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640))).map Grid.toRows)
private def box27141_14_gram27_run32 : Option (Grid 12) := box27141_14_gram27_run32Rows.map Grid.ofRows
private theorem box27141_14_gram27_run32_eq : (box27141_14_gram27_run0.bind (run row27141Orientation.signs 25 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640)) = box27141_14_gram27_run32 := by decide +kernel

private theorem box27141_14_gram27_run : box27141_14_gram21_right.bind (run row27141Orientation.signs 57 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640b16586b48094b084b654846398b1546152615061b4902160864073a6b165b0658694639480946094a3649064b654846354635263a65386535361506163416041) = box27141_14_gram27_run32 :=
  run_from_eq row27141Orientation.signs 32 25 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640b16586b48094b084b654846398b1546152615061b4902160864073a6b165b0658694639480946094a3649064b654846354635263a65386535361506163416041 box27141_14_gram27_run0_eq (box27141_14_gram27_run32_eq)

def box27141_14_gram27 : Tree 12 := .close 57 0xa386a8768694a86384638632763298b1325082a77386b1658694b684a8638463a263a653763298b153415041b49032508640b16586b48094b084b654846398b1546152615061b4902160864073a6b165b0658694639480946094a3649064b654846354635263a65386535361506163416041
private theorem box27141_14_gram27_checked : box27141_14_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram27_run (by decide +kernel)

def box27141_14_gram21 : Tree 12 := .split 5 0x86b9b065b69150616031 4 6 (-75289923872194) box27141_14_gram22 box27141_14_gram27
private theorem box27141_14_gram21_checked : box27141_14_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram21_run box27141_14_gram21_left_eq box27141_14_gram21_right_eq box27141_14_gram22_checked box27141_14_gram27_checked

def box27141_14_gram19 : Tree 12 := .split 7 0x849393a463a490a460a46394a964 1 6 (109985226354600) box27141_14_gram20 box27141_14_gram21
private theorem box27141_14_gram19_checked : box27141_14_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram19_run box27141_14_gram19_left_eq box27141_14_gram19_right_eq box27141_14_gram20_checked box27141_14_gram21_checked

private def box27141_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram18_right.bind (run row27141Orientation.signs 32 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b0648064846386b18641b490b640914086b9b496b165b06560949064846398439043b6408640b410b06586949364b6548463546353615061604193a66394a964865360436341))).map Grid.toRows)
private def box27141_14_gram28_run0 : Option (Grid 12) := box27141_14_gram28_run0Rows.map Grid.ofRows
private theorem box27141_14_gram28_run0_eq : (box27141_14_gram18_right.bind (run row27141Orientation.signs 32 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b0648064846386b18641b490b640914086b9b496b165b06560949064846398439043b6408640b410b06586949364b6548463546353615061604193a66394a964865360436341)) = box27141_14_gram28_run0 := by decide +kernel

private def box27141_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram28_run0.bind (run row27141Orientation.signs 22 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b06480648463))).map Grid.toRows)
private def box27141_14_gram28_run32 : Option (Grid 12) := box27141_14_gram28_run32Rows.map Grid.ofRows
private theorem box27141_14_gram28_run32_eq : (box27141_14_gram28_run0.bind (run row27141Orientation.signs 22 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b06480648463)) = box27141_14_gram28_run32 := by decide +kernel

private theorem box27141_14_gram28_run : box27141_14_gram18_right.bind (run row27141Orientation.signs 54 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b0648064846386b18641b490b640914086b9b496b165b06560949064846398439043b6408640b410b06586949364b6548463546353615061604193a66394a964865360436341) = box27141_14_gram28_run32 :=
  run_from_eq row27141Orientation.signs 32 22 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b0648064846386b18641b490b640914086b9b496b165b06560949064846398439043b6408640b410b06586949364b6548463546353615061604193a66394a964865360436341 box27141_14_gram28_run0_eq (box27141_14_gram28_run32_eq)

def box27141_14_gram28 : Tree 12 := .close 54 0x819661b5b165b684b1848164846398b1b691b48184618641b4908130b16586b480b4b684b084b0648064846386b18641b490b640914086b9b496b165b06560949064846398439043b6408640b410b06586949364b6548463546353615061604193a66394a964865360436341
private theorem box27141_14_gram28_checked : box27141_14_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram28_run (by decide +kernel)

def box27141_14_gram18 : Tree 12 := .split 1 0x86b9 4 6 (-68645415070268) box27141_14_gram19 box27141_14_gram28
private theorem box27141_14_gram18_checked : box27141_14_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram18_run box27141_14_gram18_left_eq box27141_14_gram18_right_eq box27141_14_gram19_checked box27141_14_gram28_checked

def box27141_14_gram16 : Tree 12 := .split 6 0x6394a04193a463a4a194a964 1 6 (98946982422611) box27141_14_gram17 box27141_14_gram18
private theorem box27141_14_gram16_checked : box27141_14_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram16_run box27141_14_gram16_left_eq box27141_14_gram16_right_eq box27141_14_gram17_checked box27141_14_gram18_checked

private def box27141_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram15_right.bind (run row27141Orientation.signs 29 0x86b48461864186408430b410b064806484b386b1b640b340b410b165b064b640b41086b9b061b610b0655061604160436341b3a563a1ba61a164))).map Grid.toRows)
private def box27141_14_gram29_run0 : Option (Grid 12) := box27141_14_gram29_run0Rows.map Grid.ofRows
private theorem box27141_14_gram29_run0_eq : (box27141_14_gram15_right.bind (run row27141Orientation.signs 29 0x86b48461864186408430b410b064806484b386b1b640b340b410b165b064b640b41086b9b061b610b0655061604160436341b3a563a1ba61a164)) = box27141_14_gram29_run0 := by decide +kernel

private theorem box27141_14_gram29_run : box27141_14_gram15_right.bind (run row27141Orientation.signs 29 0x86b48461864186408430b410b064806484b386b1b640b340b410b165b064b640b41086b9b061b610b0655061604160436341b3a563a1ba61a164) = box27141_14_gram29_run0 :=
  box27141_14_gram29_run0_eq

def box27141_14_gram29 : Tree 12 := .close 29 0x86b48461864186408430b410b064806484b386b1b640b340b410b165b064b640b41086b9b061b610b0655061604160436341b3a563a1ba61a164
private theorem box27141_14_gram29_checked : box27141_14_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram29_run (by decide +kernel)

def box27141_14_gram15 : Tree 12 := .split 1 0xb691 4 6 (-55356397466415) box27141_14_gram16 box27141_14_gram29
private theorem box27141_14_gram15_checked : box27141_14_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram15_run box27141_14_gram15_left_eq box27141_14_gram15_right_eq box27141_14_gram16_checked box27141_14_gram29_checked

def box27141_14_gram13 : Tree 12 := .split 0 0x0 1 6 (76870494558632) box27141_14_gram14 box27141_14_gram15
theorem box27141_14_gram13_checked : box27141_14_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram13_run box27141_14_gram13_left_eq box27141_14_gram13_right_eq box27141_14_gram14_checked box27141_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
