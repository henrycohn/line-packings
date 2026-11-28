module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

/-! # Gram checks for row 27141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram0_left.bind (run row27141Orientation.signs 1 0xa165))).map Grid.toRows)
private def box27141_10_gram1_run0 : Option (Grid 12) := box27141_10_gram1_run0Rows.map Grid.ofRows
private theorem box27141_10_gram1_run0_eq : (box27141_10_gram0_left.bind (run row27141Orientation.signs 1 0xa165)) = box27141_10_gram1_run0 := by decide +kernel

private theorem box27141_10_gram1_run : box27141_10_gram0_left.bind (run row27141Orientation.signs 1 0xa165) = box27141_10_gram1_run0 :=
  box27141_10_gram1_run0_eq

private def box27141_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram1_run0 0 0 4 6 (-80281126706611) false).map Grid.toRows)
private def box27141_10_gram1_left : Option (Grid 12) := box27141_10_gram1_leftRows.map Grid.ofRows
private theorem box27141_10_gram1_left_eq : splitChild? row27141Orientation.signs box27141_10_gram1_run0 0 0 4 6 (-80281126706611) false = box27141_10_gram1_left := by decide +kernel

private def box27141_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram1_run0 0 0 4 6 (-80281126706611) true).map Grid.toRows)
private def box27141_10_gram1_right : Option (Grid 12) := box27141_10_gram1_rightRows.map Grid.ofRows
private theorem box27141_10_gram1_right_eq : splitChild? row27141Orientation.signs box27141_10_gram1_run0 0 0 4 6 (-80281126706611) true = box27141_10_gram1_right := by decide +kernel

private def box27141_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram1_left.bind (run row27141Orientation.signs 4 0x93a463a4a694a964))).map Grid.toRows)
private def box27141_10_gram2_run0 : Option (Grid 12) := box27141_10_gram2_run0Rows.map Grid.ofRows
private theorem box27141_10_gram2_run0_eq : (box27141_10_gram1_left.bind (run row27141Orientation.signs 4 0x93a463a4a694a964)) = box27141_10_gram2_run0 := by decide +kernel

private theorem box27141_10_gram2_run : box27141_10_gram1_left.bind (run row27141Orientation.signs 4 0x93a463a4a694a964) = box27141_10_gram2_run0 :=
  box27141_10_gram2_run0_eq

private def box27141_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram2_run0 0 0 1 6 (73411554828950) false).map Grid.toRows)
private def box27141_10_gram2_left : Option (Grid 12) := box27141_10_gram2_leftRows.map Grid.ofRows
private theorem box27141_10_gram2_left_eq : splitChild? row27141Orientation.signs box27141_10_gram2_run0 0 0 1 6 (73411554828950) false = box27141_10_gram2_left := by decide +kernel

private def box27141_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram2_run0 0 0 1 6 (73411554828950) true).map Grid.toRows)
private def box27141_10_gram2_right : Option (Grid 12) := box27141_10_gram2_rightRows.map Grid.ofRows
private theorem box27141_10_gram2_right_eq : splitChild? row27141Orientation.signs box27141_10_gram2_run0 0 0 1 6 (73411554828950) true = box27141_10_gram2_right := by decide +kernel

private def box27141_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_10_gram3_run0 : Option (Grid 12) := box27141_10_gram3_run0Rows.map Grid.ofRows
private theorem box27141_10_gram3_run0_eq : (box27141_10_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_10_gram3_run0 := by decide +kernel

private theorem box27141_10_gram3_run : box27141_10_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_10_gram3_run0 :=
  box27141_10_gram3_run0_eq

def box27141_10_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_10_gram3_checked : box27141_10_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram3_run (by decide +kernel)

private def box27141_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164))).map Grid.toRows)
private def box27141_10_gram4_run0 : Option (Grid 12) := box27141_10_gram4_run0Rows.map Grid.ofRows
private theorem box27141_10_gram4_run0_eq : (box27141_10_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164)) = box27141_10_gram4_run0 := by decide +kernel

private theorem box27141_10_gram4_run : box27141_10_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164) = box27141_10_gram4_run0 :=
  box27141_10_gram4_run0_eq

private def box27141_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram4_run0 0 0 4 6 (-106180070247902) false).map Grid.toRows)
private def box27141_10_gram4_left : Option (Grid 12) := box27141_10_gram4_leftRows.map Grid.ofRows
private theorem box27141_10_gram4_left_eq : splitChild? row27141Orientation.signs box27141_10_gram4_run0 0 0 4 6 (-106180070247902) false = box27141_10_gram4_left := by decide +kernel

private def box27141_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram4_run0 0 0 4 6 (-106180070247902) true).map Grid.toRows)
private def box27141_10_gram4_right : Option (Grid 12) := box27141_10_gram4_rightRows.map Grid.ofRows
private theorem box27141_10_gram4_right_eq : splitChild? row27141Orientation.signs box27141_10_gram4_run0 0 0 4 6 (-106180070247902) true = box27141_10_gram4_right := by decide +kernel

private def box27141_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram4_left.bind (run row27141Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27141_10_gram5_run0 : Option (Grid 12) := box27141_10_gram5_run0Rows.map Grid.ofRows
private theorem box27141_10_gram5_run0_eq : (box27141_10_gram4_left.bind (run row27141Orientation.signs 1 0xa694)) = box27141_10_gram5_run0 := by decide +kernel

private theorem box27141_10_gram5_run : box27141_10_gram4_left.bind (run row27141Orientation.signs 1 0xa694) = box27141_10_gram5_run0 :=
  box27141_10_gram5_run0_eq

def box27141_10_gram5 : Tree 12 := .close 1 0xa694
private theorem box27141_10_gram5_checked : box27141_10_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram5_run (by decide +kernel)

private def box27141_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram4_right.bind (run row27141Orientation.signs 17 0xb0655061504160949064b65454a3849354639843904360436394936493a46394a964))).map Grid.toRows)
private def box27141_10_gram6_run0 : Option (Grid 12) := box27141_10_gram6_run0Rows.map Grid.ofRows
private theorem box27141_10_gram6_run0_eq : (box27141_10_gram4_right.bind (run row27141Orientation.signs 17 0xb0655061504160949064b65454a3849354639843904360436394936493a46394a964)) = box27141_10_gram6_run0 := by decide +kernel

private theorem box27141_10_gram6_run : box27141_10_gram4_right.bind (run row27141Orientation.signs 17 0xb0655061504160949064b65454a3849354639843904360436394936493a46394a964) = box27141_10_gram6_run0 :=
  box27141_10_gram6_run0_eq

private def box27141_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram6_run0 0 0 1 6 (95818242043254) false).map Grid.toRows)
private def box27141_10_gram6_left : Option (Grid 12) := box27141_10_gram6_leftRows.map Grid.ofRows
private theorem box27141_10_gram6_left_eq : splitChild? row27141Orientation.signs box27141_10_gram6_run0 0 0 1 6 (95818242043254) false = box27141_10_gram6_left := by decide +kernel

private def box27141_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram6_run0 0 0 1 6 (95818242043254) true).map Grid.toRows)
private def box27141_10_gram6_right : Option (Grid 12) := box27141_10_gram6_rightRows.map Grid.ofRows
private theorem box27141_10_gram6_right_eq : splitChild? row27141Orientation.signs box27141_10_gram6_run0 0 0 1 6 (95818242043254) true = box27141_10_gram6_right := by decide +kernel

private def box27141_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_10_gram7_run0 : Option (Grid 12) := box27141_10_gram7_run0Rows.map Grid.ofRows
private theorem box27141_10_gram7_run0_eq : (box27141_10_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_10_gram7_run0 := by decide +kernel

private theorem box27141_10_gram7_run : box27141_10_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_10_gram7_run0 :=
  box27141_10_gram7_run0_eq

def box27141_10_gram7 : Tree 12 := .close 2 0xa694a961
private theorem box27141_10_gram7_checked : box27141_10_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram7_run (by decide +kernel)

private def box27141_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram6_right.bind (run row27141Orientation.signs 19 0x86948463869484638694846386948463869484638694846332508694b0915261b06186312160))).map Grid.toRows)
private def box27141_10_gram8_run0 : Option (Grid 12) := box27141_10_gram8_run0Rows.map Grid.ofRows
private theorem box27141_10_gram8_run0_eq : (box27141_10_gram6_right.bind (run row27141Orientation.signs 19 0x86948463869484638694846386948463869484638694846332508694b0915261b06186312160)) = box27141_10_gram8_run0 := by decide +kernel

private theorem box27141_10_gram8_run : box27141_10_gram6_right.bind (run row27141Orientation.signs 19 0x86948463869484638694846386948463869484638694846332508694b0915261b06186312160) = box27141_10_gram8_run0 :=
  box27141_10_gram8_run0_eq

private def box27141_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram8_run0 0 0 4 6 (-93230598477257) false).map Grid.toRows)
private def box27141_10_gram8_left : Option (Grid 12) := box27141_10_gram8_leftRows.map Grid.ofRows
private theorem box27141_10_gram8_left_eq : splitChild? row27141Orientation.signs box27141_10_gram8_run0 0 0 4 6 (-93230598477257) false = box27141_10_gram8_left := by decide +kernel

private def box27141_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram8_run0 0 0 4 6 (-93230598477257) true).map Grid.toRows)
private def box27141_10_gram8_right : Option (Grid 12) := box27141_10_gram8_rightRows.map Grid.ofRows
private theorem box27141_10_gram8_right_eq : splitChild? row27141Orientation.signs box27141_10_gram8_run0 0 0 4 6 (-93230598477257) true = box27141_10_gram8_right := by decide +kernel

private def box27141_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram8_left.bind (run row27141Orientation.signs 15 0xa620a2876094a0649064a8638261863163a460a4a6948694639460949064))).map Grid.toRows)
private def box27141_10_gram9_run0 : Option (Grid 12) := box27141_10_gram9_run0Rows.map Grid.ofRows
private theorem box27141_10_gram9_run0_eq : (box27141_10_gram8_left.bind (run row27141Orientation.signs 15 0xa620a2876094a0649064a8638261863163a460a4a6948694639460949064)) = box27141_10_gram9_run0 := by decide +kernel

private theorem box27141_10_gram9_run : box27141_10_gram8_left.bind (run row27141Orientation.signs 15 0xa620a2876094a0649064a8638261863163a460a4a6948694639460949064) = box27141_10_gram9_run0 :=
  box27141_10_gram9_run0_eq

def box27141_10_gram9 : Tree 12 := .close 15 0xa620a2876094a0649064a8638261863163a460a4a6948694639460949064
private theorem box27141_10_gram9_checked : box27141_10_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram9_run (by decide +kernel)

private def box27141_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram8_right.bind (run row27141Orientation.signs 32 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632a8618261862132a0ba90b49082a7a28773a68694b084a364a0648463a26376a2a861826132a0b4902160a2878694639480946094a964a06490648463a8618261))).map Grid.toRows)
private def box27141_10_gram10_run0 : Option (Grid 12) := box27141_10_gram10_run0Rows.map Grid.ofRows
private theorem box27141_10_gram10_run0_eq : (box27141_10_gram8_right.bind (run row27141Orientation.signs 32 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632a8618261862132a0ba90b49082a7a28773a68694b084a364a0648463a26376a2a861826132a0b4902160a2878694639480946094a964a06490648463a8618261)) = box27141_10_gram10_run0 := by decide +kernel

private def box27141_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram10_run0.bind (run row27141Orientation.signs 32 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632))).map Grid.toRows)
private def box27141_10_gram10_run32 : Option (Grid 12) := box27141_10_gram10_run32Rows.map Grid.ofRows
private theorem box27141_10_gram10_run32_eq : (box27141_10_gram10_run0.bind (run row27141Orientation.signs 32 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632)) = box27141_10_gram10_run32 := by decide +kernel

private def box27141_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram10_run32.bind (run row27141Orientation.signs 8 0x86212130321021a921b8b2a892a882a7))).map Grid.toRows)
private def box27141_10_gram10_run64 : Option (Grid 12) := box27141_10_gram10_run64Rows.map Grid.ofRows
private theorem box27141_10_gram10_run64_eq : (box27141_10_gram10_run32.bind (run row27141Orientation.signs 8 0x86212130321021a921b8b2a892a882a7)) = box27141_10_gram10_run64 := by decide +kernel

private theorem box27141_10_gram10_run : box27141_10_gram8_right.bind (run row27141Orientation.signs 72 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632a8618261862132a0ba90b49082a7a28773a68694b084a364a0648463a26376a2a861826132a0b4902160a2878694639480946094a964a06490648463a8618261) = box27141_10_gram10_run64 :=
  run_from_eq row27141Orientation.signs 32 40 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632a8618261862132a0ba90b49082a7a28773a68694b084a364a0648463a26376a2a861826132a0b4902160a2878694639480946094a964a06490648463a8618261 box27141_10_gram10_run0_eq (run_from_eq row27141Orientation.signs 32 8 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632 box27141_10_gram10_run32_eq (box27141_10_gram10_run64_eq))

def box27141_10_gram10 : Tree 12 := .close 72 0x86212130321021a921b8b2a892a882a732a7a28792a6b2967386a876b1658694b684a8638463a263763298b18261862192a032a0b49082a7a28792a67386b1a58694b0848463a2632163a143a0437632a8618261862132a0ba90b49082a7a28773a68694b084a364a0648463a26376a2a861826132a0b4902160a2878694639480946094a964a06490648463a8618261
private theorem box27141_10_gram10_checked : box27141_10_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram10_run (by decide +kernel)

def box27141_10_gram8 : Tree 12 := .split 19 0x86948463869484638694846386948463869484638694846332508694b0915261b06186312160 4 6 (-93230598477257) box27141_10_gram9 box27141_10_gram10
private theorem box27141_10_gram8_checked : box27141_10_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram8_run box27141_10_gram8_left_eq box27141_10_gram8_right_eq box27141_10_gram9_checked box27141_10_gram10_checked

def box27141_10_gram6 : Tree 12 := .split 17 0xb0655061504160949064b65454a3849354639843904360436394936493a46394a964 1 6 (95818242043254) box27141_10_gram7 box27141_10_gram8
private theorem box27141_10_gram6_checked : box27141_10_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram6_run box27141_10_gram6_left_eq box27141_10_gram6_right_eq box27141_10_gram7_checked box27141_10_gram8_checked

def box27141_10_gram4 : Tree 12 := .split 3 0x60a4a041a164 4 6 (-106180070247902) box27141_10_gram5 box27141_10_gram6
private theorem box27141_10_gram4_checked : box27141_10_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram4_run box27141_10_gram4_left_eq box27141_10_gram4_right_eq box27141_10_gram5_checked box27141_10_gram6_checked

def box27141_10_gram2 : Tree 12 := .split 4 0x93a463a4a694a964 1 6 (73411554828950) box27141_10_gram3 box27141_10_gram4
private theorem box27141_10_gram2_checked : box27141_10_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram2_run box27141_10_gram2_left_eq box27141_10_gram2_right_eq box27141_10_gram3_checked box27141_10_gram4_checked

private theorem box27141_10_gram11_run : box27141_10_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_10_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_10_gram1_right

private def box27141_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram1_right 0 0 1 6 (73411554828950) false).map Grid.toRows)
private def box27141_10_gram11_left : Option (Grid 12) := box27141_10_gram11_leftRows.map Grid.ofRows
private theorem box27141_10_gram11_left_eq : splitChild? row27141Orientation.signs box27141_10_gram1_right 0 0 1 6 (73411554828950) false = box27141_10_gram11_left := by decide +kernel

private def box27141_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram1_right 0 0 1 6 (73411554828950) true).map Grid.toRows)
private def box27141_10_gram11_right : Option (Grid 12) := box27141_10_gram11_rightRows.map Grid.ofRows
private theorem box27141_10_gram11_right_eq : splitChild? row27141Orientation.signs box27141_10_gram1_right 0 0 1 6 (73411554828950) true = box27141_10_gram11_right := by decide +kernel

private def box27141_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691))).map Grid.toRows)
private def box27141_10_gram12_run0 : Option (Grid 12) := box27141_10_gram12_run0Rows.map Grid.ofRows
private theorem box27141_10_gram12_run0_eq : (box27141_10_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691)) = box27141_10_gram12_run0 := by decide +kernel

private theorem box27141_10_gram12_run : box27141_10_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691) = box27141_10_gram12_run0 :=
  box27141_10_gram12_run0_eq

def box27141_10_gram12 : Tree 12 := .close 5 0xb1a6ba96b165a164b691
private theorem box27141_10_gram12_checked : box27141_10_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram12_run (by decide +kernel)

private theorem box27141_10_gram13_run : box27141_10_gram11_right.bind (run row27141Orientation.signs 0 0x0) = box27141_10_gram11_right :=
  run_from_zero row27141Orientation.signs 0 box27141_10_gram11_right

private def box27141_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram11_right 0 0 4 6 (-52343422785431) false).map Grid.toRows)
private def box27141_10_gram13_left : Option (Grid 12) := box27141_10_gram13_leftRows.map Grid.ofRows
private theorem box27141_10_gram13_left_eq : splitChild? row27141Orientation.signs box27141_10_gram11_right 0 0 4 6 (-52343422785431) false = box27141_10_gram13_left := by decide +kernel

private def box27141_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram11_right 0 0 4 6 (-52343422785431) true).map Grid.toRows)
private def box27141_10_gram13_right : Option (Grid 12) := box27141_10_gram13_rightRows.map Grid.ofRows
private theorem box27141_10_gram13_right_eq : splitChild? row27141Orientation.signs box27141_10_gram11_right 0 0 4 6 (-52343422785431) true = box27141_10_gram13_right := by decide +kernel

private def box27141_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_10_gram14_run0 : Option (Grid 12) := box27141_10_gram14_run0Rows.map Grid.ofRows
private theorem box27141_10_gram14_run0_eq : (box27141_10_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_10_gram14_run0 := by decide +kernel

private theorem box27141_10_gram14_run : box27141_10_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_10_gram14_run0 :=
  box27141_10_gram14_run0_eq

private def box27141_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram14_run0 0 0 1 6 (95818242043254) false).map Grid.toRows)
private def box27141_10_gram14_left : Option (Grid 12) := box27141_10_gram14_leftRows.map Grid.ofRows
private theorem box27141_10_gram14_left_eq : splitChild? row27141Orientation.signs box27141_10_gram14_run0 0 0 1 6 (95818242043254) false = box27141_10_gram14_left := by decide +kernel

private def box27141_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram14_run0 0 0 1 6 (95818242043254) true).map Grid.toRows)
private def box27141_10_gram14_right : Option (Grid 12) := box27141_10_gram14_rightRows.map Grid.ofRows
private theorem box27141_10_gram14_right_eq : splitChild? row27141Orientation.signs box27141_10_gram14_run0 0 0 1 6 (95818242043254) true = box27141_10_gram14_right := by decide +kernel

private def box27141_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram14_left.bind (run row27141Orientation.signs 4 0x3061634160416031))).map Grid.toRows)
private def box27141_10_gram15_run0 : Option (Grid 12) := box27141_10_gram15_run0Rows.map Grid.ofRows
private theorem box27141_10_gram15_run0_eq : (box27141_10_gram14_left.bind (run row27141Orientation.signs 4 0x3061634160416031)) = box27141_10_gram15_run0 := by decide +kernel

private theorem box27141_10_gram15_run : box27141_10_gram14_left.bind (run row27141Orientation.signs 4 0x3061634160416031) = box27141_10_gram15_run0 :=
  box27141_10_gram15_run0_eq

def box27141_10_gram15 : Tree 12 := .close 4 0x3061634160416031
private theorem box27141_10_gram15_checked : box27141_10_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram15_run (by decide +kernel)

private def box27141_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram14_right.bind (run row27141Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27141_10_gram16_run0 : Option (Grid 12) := box27141_10_gram16_run0Rows.map Grid.ofRows
private theorem box27141_10_gram16_run0_eq : (box27141_10_gram14_right.bind (run row27141Orientation.signs 1 0x86b9)) = box27141_10_gram16_run0 := by decide +kernel

private theorem box27141_10_gram16_run : box27141_10_gram14_right.bind (run row27141Orientation.signs 1 0x86b9) = box27141_10_gram16_run0 :=
  box27141_10_gram16_run0_eq

private def box27141_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram16_run0 0 0 4 6 (-66312274746021) false).map Grid.toRows)
private def box27141_10_gram16_left : Option (Grid 12) := box27141_10_gram16_leftRows.map Grid.ofRows
private theorem box27141_10_gram16_left_eq : splitChild? row27141Orientation.signs box27141_10_gram16_run0 0 0 4 6 (-66312274746021) false = box27141_10_gram16_left := by decide +kernel

private def box27141_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram16_run0 0 0 4 6 (-66312274746021) true).map Grid.toRows)
private def box27141_10_gram16_right : Option (Grid 12) := box27141_10_gram16_rightRows.map Grid.ofRows
private theorem box27141_10_gram16_right_eq : splitChild? row27141Orientation.signs box27141_10_gram16_run0 0 0 4 6 (-66312274746021) true = box27141_10_gram16_right := by decide +kernel

private def box27141_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram16_left.bind (run row27141Orientation.signs 8 0x849386b993a463a490a46394a964b654))).map Grid.toRows)
private def box27141_10_gram17_run0 : Option (Grid 12) := box27141_10_gram17_run0Rows.map Grid.ofRows
private theorem box27141_10_gram17_run0_eq : (box27141_10_gram16_left.bind (run row27141Orientation.signs 8 0x849386b993a463a490a46394a964b654)) = box27141_10_gram17_run0 := by decide +kernel

private theorem box27141_10_gram17_run : box27141_10_gram16_left.bind (run row27141Orientation.signs 8 0x849386b993a463a490a46394a964b654) = box27141_10_gram17_run0 :=
  box27141_10_gram17_run0_eq

private def box27141_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram17_run0 0 0 1 6 (107021585650406) false).map Grid.toRows)
private def box27141_10_gram17_left : Option (Grid 12) := box27141_10_gram17_leftRows.map Grid.ofRows
private theorem box27141_10_gram17_left_eq : splitChild? row27141Orientation.signs box27141_10_gram17_run0 0 0 1 6 (107021585650406) false = box27141_10_gram17_left := by decide +kernel

private def box27141_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram17_run0 0 0 1 6 (107021585650406) true).map Grid.toRows)
private def box27141_10_gram17_right : Option (Grid 12) := box27141_10_gram17_rightRows.map Grid.ofRows
private theorem box27141_10_gram17_right_eq : splitChild? row27141Orientation.signs box27141_10_gram17_run0 0 0 1 6 (107021585650406) true = box27141_10_gram17_right := by decide +kernel

private def box27141_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram17_left.bind (run row27141Orientation.signs 2 0x60416031))).map Grid.toRows)
private def box27141_10_gram18_run0 : Option (Grid 12) := box27141_10_gram18_run0Rows.map Grid.ofRows
private theorem box27141_10_gram18_run0_eq : (box27141_10_gram17_left.bind (run row27141Orientation.signs 2 0x60416031)) = box27141_10_gram18_run0 := by decide +kernel

private theorem box27141_10_gram18_run : box27141_10_gram17_left.bind (run row27141Orientation.signs 2 0x60416031) = box27141_10_gram18_run0 :=
  box27141_10_gram18_run0_eq

def box27141_10_gram18 : Tree 12 := .close 2 0x60416031
private theorem box27141_10_gram18_checked : box27141_10_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram18_run (by decide +kernel)

private def box27141_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram17_right.bind (run row27141Orientation.signs 32 0x61b5b165b684b184846386b1b691b481b4908640b165b065b0849064b6548463b691546150616041b49086409140b065869480949064b65484635463865360435361506163416031))).map Grid.toRows)
private def box27141_10_gram19_run0 : Option (Grid 12) := box27141_10_gram19_run0Rows.map Grid.ofRows
private theorem box27141_10_gram19_run0_eq : (box27141_10_gram17_right.bind (run row27141Orientation.signs 32 0x61b5b165b684b184846386b1b691b481b4908640b165b065b0849064b6548463b691546150616041b49086409140b065869480949064b65484635463865360435361506163416031)) = box27141_10_gram19_run0 := by decide +kernel

private def box27141_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram19_run0.bind (run row27141Orientation.signs 4 0x61b5b165b684b184))).map Grid.toRows)
private def box27141_10_gram19_run32 : Option (Grid 12) := box27141_10_gram19_run32Rows.map Grid.ofRows
private theorem box27141_10_gram19_run32_eq : (box27141_10_gram19_run0.bind (run row27141Orientation.signs 4 0x61b5b165b684b184)) = box27141_10_gram19_run32 := by decide +kernel

private theorem box27141_10_gram19_run : box27141_10_gram17_right.bind (run row27141Orientation.signs 36 0x61b5b165b684b184846386b1b691b481b4908640b165b065b0849064b6548463b691546150616041b49086409140b065869480949064b65484635463865360435361506163416031) = box27141_10_gram19_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0x61b5b165b684b184846386b1b691b481b4908640b165b065b0849064b6548463b691546150616041b49086409140b065869480949064b65484635463865360435361506163416031 box27141_10_gram19_run0_eq (box27141_10_gram19_run32_eq)

def box27141_10_gram19 : Tree 12 := .close 36 0x61b5b165b684b184846386b1b691b481b4908640b165b065b0849064b6548463b691546150616041b49086409140b065869480949064b65484635463865360435361506163416031
private theorem box27141_10_gram19_checked : box27141_10_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram19_run (by decide +kernel)

def box27141_10_gram17 : Tree 12 := .split 8 0x849386b993a463a490a46394a964b654 1 6 (107021585650406) box27141_10_gram18 box27141_10_gram19
private theorem box27141_10_gram17_checked : box27141_10_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram17_run box27141_10_gram17_left_eq box27141_10_gram17_right_eq box27141_10_gram18_checked box27141_10_gram19_checked

private def box27141_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram16_right.bind (run row27141Orientation.signs 26 0x109691868694609498648164906484636143904398b186416041864093a6b16586946394b6548463546386536143604353616341))).map Grid.toRows)
private def box27141_10_gram20_run0 : Option (Grid 12) := box27141_10_gram20_run0Rows.map Grid.ofRows
private theorem box27141_10_gram20_run0_eq : (box27141_10_gram16_right.bind (run row27141Orientation.signs 26 0x109691868694609498648164906484636143904398b186416041864093a6b16586946394b6548463546386536143604353616341)) = box27141_10_gram20_run0 := by decide +kernel

private theorem box27141_10_gram20_run : box27141_10_gram16_right.bind (run row27141Orientation.signs 26 0x109691868694609498648164906484636143904398b186416041864093a6b16586946394b6548463546386536143604353616341) = box27141_10_gram20_run0 :=
  box27141_10_gram20_run0_eq

def box27141_10_gram20 : Tree 12 := .close 26 0x109691868694609498648164906484636143904398b186416041864093a6b16586946394b6548463546386536143604353616341
private theorem box27141_10_gram20_checked : box27141_10_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram20_run (by decide +kernel)

def box27141_10_gram16 : Tree 12 := .split 1 0x86b9 4 6 (-66312274746021) box27141_10_gram17 box27141_10_gram20
private theorem box27141_10_gram16_checked : box27141_10_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram16_run box27141_10_gram16_left_eq box27141_10_gram16_right_eq box27141_10_gram17_checked box27141_10_gram20_checked

def box27141_10_gram14 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (95818242043254) box27141_10_gram15 box27141_10_gram16
private theorem box27141_10_gram14_checked : box27141_10_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram14_run box27141_10_gram14_left_eq box27141_10_gram14_right_eq box27141_10_gram15_checked box27141_10_gram16_checked

private def box27141_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram13_right.bind (run row27141Orientation.signs 28 0xb186b1656184846386b18641b64086408430b410b06180616041b06584a36043a8616341504186b950a38653b6a154a163a1ba41a041a164))).map Grid.toRows)
private def box27141_10_gram21_run0 : Option (Grid 12) := box27141_10_gram21_run0Rows.map Grid.ofRows
private theorem box27141_10_gram21_run0_eq : (box27141_10_gram13_right.bind (run row27141Orientation.signs 28 0xb186b1656184846386b18641b64086408430b410b06180616041b06584a36043a8616341504186b950a38653b6a154a163a1ba41a041a164)) = box27141_10_gram21_run0 := by decide +kernel

private theorem box27141_10_gram21_run : box27141_10_gram13_right.bind (run row27141Orientation.signs 28 0xb186b1656184846386b18641b64086408430b410b06180616041b06584a36043a8616341504186b950a38653b6a154a163a1ba41a041a164) = box27141_10_gram21_run0 :=
  box27141_10_gram21_run0_eq

def box27141_10_gram21 : Tree 12 := .close 28 0xb186b1656184846386b18641b64086408430b410b06180616041b06584a36043a8616341504186b950a38653b6a154a163a1ba41a041a164
private theorem box27141_10_gram21_checked : box27141_10_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram21_run (by decide +kernel)

def box27141_10_gram13 : Tree 12 := .split 0 0x0 4 6 (-52343422785431) box27141_10_gram14 box27141_10_gram21
private theorem box27141_10_gram13_checked : box27141_10_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram13_run box27141_10_gram13_left_eq box27141_10_gram13_right_eq box27141_10_gram14_checked box27141_10_gram21_checked

def box27141_10_gram11 : Tree 12 := .split 0 0x0 1 6 (73411554828950) box27141_10_gram12 box27141_10_gram13
private theorem box27141_10_gram11_checked : box27141_10_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram11_run box27141_10_gram11_left_eq box27141_10_gram11_right_eq box27141_10_gram12_checked box27141_10_gram13_checked

def box27141_10_gram1 : Tree 12 := .split 1 0xa165 4 6 (-80281126706611) box27141_10_gram2 box27141_10_gram11
theorem box27141_10_gram1_checked : box27141_10_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram1_run box27141_10_gram1_left_eq box27141_10_gram1_right_eq box27141_10_gram2_checked box27141_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
