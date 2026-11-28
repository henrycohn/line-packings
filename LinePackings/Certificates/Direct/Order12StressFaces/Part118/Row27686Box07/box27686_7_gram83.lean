module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram83_run : box27686_7_gram82_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram82_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram82_left

private def box27686_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram82_left 0 0 1 10 (158290810099673) false).map Grid.toRows)
private def box27686_7_gram83_left : Option (Grid 12) := box27686_7_gram83_leftRows.map Grid.ofRows
private theorem box27686_7_gram83_left_eq : splitChild? row27686Orientation.signs box27686_7_gram82_left 0 0 1 10 (158290810099673) false = box27686_7_gram83_left := by decide +kernel

private def box27686_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram82_left 0 0 1 10 (158290810099673) true).map Grid.toRows)
private def box27686_7_gram83_right : Option (Grid 12) := box27686_7_gram83_rightRows.map Grid.ofRows
private theorem box27686_7_gram83_right_eq : splitChild? row27686Orientation.signs box27686_7_gram82_left 0 0 1 10 (158290810099673) true = box27686_7_gram83_right := by decide +kernel

private theorem box27686_7_gram84_run : box27686_7_gram83_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram83_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram83_left

private def box27686_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram83_left 0 0 1 7 (-158290810099674) false).map Grid.toRows)
private def box27686_7_gram84_left : Option (Grid 12) := box27686_7_gram84_leftRows.map Grid.ofRows
private theorem box27686_7_gram84_left_eq : splitChild? row27686Orientation.signs box27686_7_gram83_left 0 0 1 7 (-158290810099674) false = box27686_7_gram84_left := by decide +kernel

private def box27686_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram83_left 0 0 1 7 (-158290810099674) true).map Grid.toRows)
private def box27686_7_gram84_right : Option (Grid 12) := box27686_7_gram84_rightRows.map Grid.ofRows
private theorem box27686_7_gram84_right_eq : splitChild? row27686Orientation.signs box27686_7_gram83_left 0 0 1 7 (-158290810099674) true = box27686_7_gram84_right := by decide +kernel

private def box27686_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram84_left.bind (run row27686Orientation.signs 7 0x4351a9419740917454a1a4717031))).map Grid.toRows)
private def box27686_7_gram85_run0 : Option (Grid 12) := box27686_7_gram85_run0Rows.map Grid.ofRows
private theorem box27686_7_gram85_run0_eq : (box27686_7_gram84_left.bind (run row27686Orientation.signs 7 0x4351a9419740917454a1a4717031)) = box27686_7_gram85_run0 := by decide +kernel

private theorem box27686_7_gram85_run : box27686_7_gram84_left.bind (run row27686Orientation.signs 7 0x4351a9419740917454a1a4717031) = box27686_7_gram85_run0 :=
  box27686_7_gram85_run0_eq

private def box27686_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram85_run0 0 0 3 7 (-60117885212983) false).map Grid.toRows)
private def box27686_7_gram85_left : Option (Grid 12) := box27686_7_gram85_leftRows.map Grid.ofRows
private theorem box27686_7_gram85_left_eq : splitChild? row27686Orientation.signs box27686_7_gram85_run0 0 0 3 7 (-60117885212983) false = box27686_7_gram85_left := by decide +kernel

private def box27686_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram85_run0 0 0 3 7 (-60117885212983) true).map Grid.toRows)
private def box27686_7_gram85_right : Option (Grid 12) := box27686_7_gram85_rightRows.map Grid.ofRows
private theorem box27686_7_gram85_right_eq : splitChild? row27686Orientation.signs box27686_7_gram85_run0 0 0 3 7 (-60117885212983) true = box27686_7_gram85_right := by decide +kernel

private def box27686_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram85_left.bind (run row27686Orientation.signs 15 0x9173a0737341a04197407130734170314031713043717341439191737031))).map Grid.toRows)
private def box27686_7_gram86_run0 : Option (Grid 12) := box27686_7_gram86_run0Rows.map Grid.ofRows
private theorem box27686_7_gram86_run0_eq : (box27686_7_gram85_left.bind (run row27686Orientation.signs 15 0x9173a0737341a04197407130734170314031713043717341439191737031)) = box27686_7_gram86_run0 := by decide +kernel

private theorem box27686_7_gram86_run : box27686_7_gram85_left.bind (run row27686Orientation.signs 15 0x9173a0737341a04197407130734170314031713043717341439191737031) = box27686_7_gram86_run0 :=
  box27686_7_gram86_run0_eq

private def box27686_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram86_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram86_left : Option (Grid 12) := box27686_7_gram86_leftRows.map Grid.ofRows
private theorem box27686_7_gram86_left_eq : splitChild? row27686Orientation.signs box27686_7_gram86_run0 0 0 1 10 (134803401766387) false = box27686_7_gram86_left := by decide +kernel

private def box27686_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram86_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram86_right : Option (Grid 12) := box27686_7_gram86_rightRows.map Grid.ofRows
private theorem box27686_7_gram86_right_eq : splitChild? row27686Orientation.signs box27686_7_gram86_run0 0 0 1 10 (134803401766387) true = box27686_7_gram86_right := by decide +kernel

private def box27686_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram86_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130))).map Grid.toRows)
private def box27686_7_gram87_run0 : Option (Grid 12) := box27686_7_gram87_run0Rows.map Grid.ofRows
private theorem box27686_7_gram87_run0_eq : (box27686_7_gram86_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130)) = box27686_7_gram87_run0 := by decide +kernel

private theorem box27686_7_gram87_run : box27686_7_gram86_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130) = box27686_7_gram87_run0 :=
  box27686_7_gram87_run0_eq

def box27686_7_gram87 : Tree 12 := .close 7 0x73a88793a34173419831a4707130
private theorem box27686_7_gram87_checked : box27686_7_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram87_run (by decide +kernel)

private def box27686_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram86_right.bind (run row27686Orientation.signs 11 0x73a8879373419870713087a380a38091a351a041a470))).map Grid.toRows)
private def box27686_7_gram88_run0 : Option (Grid 12) := box27686_7_gram88_run0Rows.map Grid.ofRows
private theorem box27686_7_gram88_run0_eq : (box27686_7_gram86_right.bind (run row27686Orientation.signs 11 0x73a8879373419870713087a380a38091a351a041a470)) = box27686_7_gram88_run0 := by decide +kernel

private theorem box27686_7_gram88_run : box27686_7_gram86_right.bind (run row27686Orientation.signs 11 0x73a8879373419870713087a380a38091a351a041a470) = box27686_7_gram88_run0 :=
  box27686_7_gram88_run0_eq

def box27686_7_gram88 : Tree 12 := .close 11 0x73a8879373419870713087a380a38091a351a041a470
private theorem box27686_7_gram88_checked : box27686_7_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram88_run (by decide +kernel)

def box27686_7_gram86 : Tree 12 := .split 15 0x9173a0737341a04197407130734170314031713043717341439191737031 1 10 (134803401766387) box27686_7_gram87 box27686_7_gram88
private theorem box27686_7_gram86_checked : box27686_7_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram85_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram86_run box27686_7_gram86_left_eq box27686_7_gram86_right_eq box27686_7_gram87_checked box27686_7_gram88_checked

private def box27686_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram85_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_7_gram89_run0 : Option (Grid 12) := box27686_7_gram89_run0Rows.map Grid.ofRows
private theorem box27686_7_gram89_run0_eq : (box27686_7_gram85_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_7_gram89_run0 := by decide +kernel

private theorem box27686_7_gram89_run : box27686_7_gram85_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_7_gram89_run0 :=
  box27686_7_gram89_run0_eq

private def box27686_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram89_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram89_left : Option (Grid 12) := box27686_7_gram89_leftRows.map Grid.ofRows
private theorem box27686_7_gram89_left_eq : splitChild? row27686Orientation.signs box27686_7_gram89_run0 0 0 1 10 (134803401766387) false = box27686_7_gram89_left := by decide +kernel

private def box27686_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram89_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram89_right : Option (Grid 12) := box27686_7_gram89_rightRows.map Grid.ofRows
private theorem box27686_7_gram89_right_eq : splitChild? row27686Orientation.signs box27686_7_gram89_run0 0 0 1 10 (134803401766387) true = box27686_7_gram89_right := by decide +kernel

private theorem box27686_7_gram90_run : box27686_7_gram89_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram89_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram89_left

private def box27686_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram89_left 0 0 1 7 (-180782415013582) false).map Grid.toRows)
private def box27686_7_gram90_left : Option (Grid 12) := box27686_7_gram90_leftRows.map Grid.ofRows
private theorem box27686_7_gram90_left_eq : splitChild? row27686Orientation.signs box27686_7_gram89_left 0 0 1 7 (-180782415013582) false = box27686_7_gram90_left := by decide +kernel

private def box27686_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram89_left 0 0 1 7 (-180782415013582) true).map Grid.toRows)
private def box27686_7_gram90_right : Option (Grid 12) := box27686_7_gram90_rightRows.map Grid.ofRows
private theorem box27686_7_gram90_right_eq : splitChild? row27686Orientation.signs box27686_7_gram89_left 0 0 1 7 (-180782415013582) true = box27686_7_gram90_right := by decide +kernel

private def box27686_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram90_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_7_gram91_run0 : Option (Grid 12) := box27686_7_gram91_run0Rows.map Grid.ofRows
private theorem box27686_7_gram91_run0_eq : (box27686_7_gram90_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_7_gram91_run0 := by decide +kernel

private theorem box27686_7_gram91_run : box27686_7_gram90_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_7_gram91_run0 :=
  box27686_7_gram91_run0_eq

def box27686_7_gram91 : Tree 12 := .close 1 0x7210
private theorem box27686_7_gram91_checked : box27686_7_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram91_run (by decide +kernel)

private def box27686_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram90_right.bind (run row27686Orientation.signs 13 0xa097a094a983a08390738091a341a04198319173a47143717031))).map Grid.toRows)
private def box27686_7_gram92_run0 : Option (Grid 12) := box27686_7_gram92_run0Rows.map Grid.ofRows
private theorem box27686_7_gram92_run0_eq : (box27686_7_gram90_right.bind (run row27686Orientation.signs 13 0xa097a094a983a08390738091a341a04198319173a47143717031)) = box27686_7_gram92_run0 := by decide +kernel

private theorem box27686_7_gram92_run : box27686_7_gram90_right.bind (run row27686Orientation.signs 13 0xa097a094a983a08390738091a341a04198319173a47143717031) = box27686_7_gram92_run0 :=
  box27686_7_gram92_run0_eq

def box27686_7_gram92 : Tree 12 := .close 13 0xa097a094a983a08390738091a341a04198319173a47143717031
private theorem box27686_7_gram92_checked : box27686_7_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram90_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram92_run (by decide +kernel)

def box27686_7_gram90 : Tree 12 := .split 0 0x0 1 7 (-180782415013582) box27686_7_gram91 box27686_7_gram92
private theorem box27686_7_gram90_checked : box27686_7_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram89_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram90_run box27686_7_gram90_left_eq box27686_7_gram90_right_eq box27686_7_gram91_checked box27686_7_gram92_checked

private def box27686_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram89_right.bind (run row27686Orientation.signs 32 0x73a88793974073a887937031403198704370713073a8879380739870974080a787a380a38793a051a341a041504140319870a470437087a380a3907354a1a451a351a051a04150419740))).map Grid.toRows)
private def box27686_7_gram93_run0 : Option (Grid 12) := box27686_7_gram93_run0Rows.map Grid.ofRows
private theorem box27686_7_gram93_run0_eq : (box27686_7_gram89_right.bind (run row27686Orientation.signs 32 0x73a88793974073a887937031403198704370713073a8879380739870974080a787a380a38793a051a341a041504140319870a470437087a380a3907354a1a451a351a051a04150419740)) = box27686_7_gram93_run0 := by decide +kernel

private def box27686_7_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram93_run0.bind (run row27686Orientation.signs 5 0x73a88793974073a88793))).map Grid.toRows)
private def box27686_7_gram93_run32 : Option (Grid 12) := box27686_7_gram93_run32Rows.map Grid.ofRows
private theorem box27686_7_gram93_run32_eq : (box27686_7_gram93_run0.bind (run row27686Orientation.signs 5 0x73a88793974073a88793)) = box27686_7_gram93_run32 := by decide +kernel

private theorem box27686_7_gram93_run : box27686_7_gram89_right.bind (run row27686Orientation.signs 37 0x73a88793974073a887937031403198704370713073a8879380739870974080a787a380a38793a051a341a041504140319870a470437087a380a3907354a1a451a351a051a04150419740) = box27686_7_gram93_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x73a88793974073a887937031403198704370713073a8879380739870974080a787a380a38793a051a341a041504140319870a470437087a380a3907354a1a451a351a051a04150419740 box27686_7_gram93_run0_eq (box27686_7_gram93_run32_eq)

def box27686_7_gram93 : Tree 12 := .close 37 0x73a88793974073a887937031403198704370713073a8879380739870974080a787a380a38793a051a341a041504140319870a470437087a380a3907354a1a451a351a051a04150419740
private theorem box27686_7_gram93_checked : box27686_7_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram93_run (by decide +kernel)

def box27686_7_gram89 : Tree 12 := .split 1 0x7031 1 10 (134803401766387) box27686_7_gram90 box27686_7_gram93
private theorem box27686_7_gram89_checked : box27686_7_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram89_run box27686_7_gram89_left_eq box27686_7_gram89_right_eq box27686_7_gram90_checked box27686_7_gram93_checked

def box27686_7_gram85 : Tree 12 := .split 7 0x4351a9419740917454a1a4717031 3 7 (-60117885212983) box27686_7_gram86 box27686_7_gram89
private theorem box27686_7_gram85_checked : box27686_7_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram84_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram85_run box27686_7_gram85_left_eq box27686_7_gram85_right_eq box27686_7_gram86_checked box27686_7_gram89_checked

private def box27686_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram84_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_7_gram94_run0 : Option (Grid 12) := box27686_7_gram94_run0Rows.map Grid.ofRows
private theorem box27686_7_gram94_run0_eq : (box27686_7_gram84_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_7_gram94_run0 := by decide +kernel

private theorem box27686_7_gram94_run : box27686_7_gram84_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_7_gram94_run0 :=
  box27686_7_gram94_run0_eq

private def box27686_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram94_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram94_left : Option (Grid 12) := box27686_7_gram94_leftRows.map Grid.ofRows
private theorem box27686_7_gram94_left_eq : splitChild? row27686Orientation.signs box27686_7_gram94_run0 0 0 1 10 (134803401766387) false = box27686_7_gram94_left := by decide +kernel

private def box27686_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram94_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram94_right : Option (Grid 12) := box27686_7_gram94_rightRows.map Grid.ofRows
private theorem box27686_7_gram94_right_eq : splitChild? row27686Orientation.signs box27686_7_gram94_run0 0 0 1 10 (134803401766387) true = box27686_7_gram94_right := by decide +kernel

private def box27686_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram94_left.bind (run row27686Orientation.signs 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341))).map Grid.toRows)
private def box27686_7_gram95_run0 : Option (Grid 12) := box27686_7_gram95_run0Rows.map Grid.ofRows
private theorem box27686_7_gram95_run0_eq : (box27686_7_gram94_left.bind (run row27686Orientation.signs 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341)) = box27686_7_gram95_run0 := by decide +kernel

private theorem box27686_7_gram95_run : box27686_7_gram94_left.bind (run row27686Orientation.signs 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341) = box27686_7_gram95_run0 :=
  box27686_7_gram95_run0_eq

private def box27686_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram95_run0 0 0 1 7 (-138517055810801) false).map Grid.toRows)
private def box27686_7_gram95_left : Option (Grid 12) := box27686_7_gram95_leftRows.map Grid.ofRows
private theorem box27686_7_gram95_left_eq : splitChild? row27686Orientation.signs box27686_7_gram95_run0 0 0 1 7 (-138517055810801) false = box27686_7_gram95_left := by decide +kernel

private def box27686_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram95_run0 0 0 1 7 (-138517055810801) true).map Grid.toRows)
private def box27686_7_gram95_right : Option (Grid 12) := box27686_7_gram95_rightRows.map Grid.ofRows
private theorem box27686_7_gram95_right_eq : splitChild? row27686Orientation.signs box27686_7_gram95_run0 0 0 1 7 (-138517055810801) true = box27686_7_gram95_right := by decide +kernel

private def box27686_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram95_left.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_7_gram96_run0 : Option (Grid 12) := box27686_7_gram96_run0Rows.map Grid.ofRows
private theorem box27686_7_gram96_run0_eq : (box27686_7_gram95_left.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_7_gram96_run0 := by decide +kernel

private theorem box27686_7_gram96_run : box27686_7_gram95_left.bind (run row27686Orientation.signs 2 0x41737341) = box27686_7_gram96_run0 :=
  box27686_7_gram96_run0_eq

def box27686_7_gram96 : Tree 12 := .close 2 0x41737341
private theorem box27686_7_gram96_checked : box27686_7_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram96_run (by decide +kernel)

private def box27686_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram95_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_7_gram97_run0 : Option (Grid 12) := box27686_7_gram97_run0Rows.map Grid.ofRows
private theorem box27686_7_gram97_run0_eq : (box27686_7_gram95_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_7_gram97_run0 := by decide +kernel

private theorem box27686_7_gram97_run : box27686_7_gram95_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_7_gram97_run0 :=
  box27686_7_gram97_run0_eq

def box27686_7_gram97 : Tree 12 := .close 1 0x7341
private theorem box27686_7_gram97_checked : box27686_7_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram97_run (by decide +kernel)

def box27686_7_gram95 : Tree 12 := .split 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341 1 7 (-138517055810801) box27686_7_gram96 box27686_7_gram97
private theorem box27686_7_gram95_checked : box27686_7_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram95_run box27686_7_gram95_left_eq box27686_7_gram95_right_eq box27686_7_gram96_checked box27686_7_gram97_checked

private def box27686_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram94_right.bind (run row27686Orientation.signs 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341))).map Grid.toRows)
private def box27686_7_gram98_run0 : Option (Grid 12) := box27686_7_gram98_run0Rows.map Grid.ofRows
private theorem box27686_7_gram98_run0_eq : (box27686_7_gram94_right.bind (run row27686Orientation.signs 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341)) = box27686_7_gram98_run0 := by decide +kernel

private theorem box27686_7_gram98_run : box27686_7_gram94_right.bind (run row27686Orientation.signs 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341) = box27686_7_gram98_run0 :=
  box27686_7_gram98_run0_eq

private def box27686_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram98_run0 0 0 1 7 (-138517055810801) false).map Grid.toRows)
private def box27686_7_gram98_left : Option (Grid 12) := box27686_7_gram98_leftRows.map Grid.ofRows
private theorem box27686_7_gram98_left_eq : splitChild? row27686Orientation.signs box27686_7_gram98_run0 0 0 1 7 (-138517055810801) false = box27686_7_gram98_left := by decide +kernel

private def box27686_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram98_run0 0 0 1 7 (-138517055810801) true).map Grid.toRows)
private def box27686_7_gram98_right : Option (Grid 12) := box27686_7_gram98_rightRows.map Grid.ofRows
private theorem box27686_7_gram98_right_eq : splitChild? row27686Orientation.signs box27686_7_gram98_run0 0 0 1 7 (-138517055810801) true = box27686_7_gram98_right := by decide +kernel

private def box27686_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram98_left.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_7_gram99_run0 : Option (Grid 12) := box27686_7_gram99_run0Rows.map Grid.ofRows
private theorem box27686_7_gram99_run0_eq : (box27686_7_gram98_left.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_7_gram99_run0 := by decide +kernel

private theorem box27686_7_gram99_run : box27686_7_gram98_left.bind (run row27686Orientation.signs 2 0x41737341) = box27686_7_gram99_run0 :=
  box27686_7_gram99_run0_eq

def box27686_7_gram99 : Tree 12 := .close 2 0x41737341
private theorem box27686_7_gram99_checked : box27686_7_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram99_run (by decide +kernel)

private def box27686_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram98_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_7_gram100_run0 : Option (Grid 12) := box27686_7_gram100_run0Rows.map Grid.ofRows
private theorem box27686_7_gram100_run0_eq : (box27686_7_gram98_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_7_gram100_run0 := by decide +kernel

private theorem box27686_7_gram100_run : box27686_7_gram98_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_7_gram100_run0 :=
  box27686_7_gram100_run0_eq

def box27686_7_gram100 : Tree 12 := .close 1 0x7341
private theorem box27686_7_gram100_checked : box27686_7_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram100_run (by decide +kernel)

def box27686_7_gram98 : Tree 12 := .split 27 0x714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341714343717341 1 7 (-138517055810801) box27686_7_gram99 box27686_7_gram100
private theorem box27686_7_gram98_checked : box27686_7_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram98_run box27686_7_gram98_left_eq box27686_7_gram98_right_eq box27686_7_gram99_checked box27686_7_gram100_checked

def box27686_7_gram94 : Tree 12 := .split 4 0x437575a154a1a471 1 10 (134803401766387) box27686_7_gram95 box27686_7_gram98
private theorem box27686_7_gram94_checked : box27686_7_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram94_run box27686_7_gram94_left_eq box27686_7_gram94_right_eq box27686_7_gram95_checked box27686_7_gram98_checked

def box27686_7_gram84 : Tree 12 := .split 0 0x0 1 7 (-158290810099674) box27686_7_gram85 box27686_7_gram94
private theorem box27686_7_gram84_checked : box27686_7_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram84_run box27686_7_gram84_left_eq box27686_7_gram84_right_eq box27686_7_gram85_checked box27686_7_gram94_checked

private def box27686_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram83_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_7_gram101_run0 : Option (Grid 12) := box27686_7_gram101_run0Rows.map Grid.ofRows
private theorem box27686_7_gram101_run0_eq : (box27686_7_gram83_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_7_gram101_run0 := by decide +kernel

private theorem box27686_7_gram101_run : box27686_7_gram83_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_7_gram101_run0 :=
  box27686_7_gram101_run0_eq

private def box27686_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram101_run0 0 0 1 7 (-158290810099674) false).map Grid.toRows)
private def box27686_7_gram101_left : Option (Grid 12) := box27686_7_gram101_leftRows.map Grid.ofRows
private theorem box27686_7_gram101_left_eq : splitChild? row27686Orientation.signs box27686_7_gram101_run0 0 0 1 7 (-158290810099674) false = box27686_7_gram101_left := by decide +kernel

private def box27686_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram101_run0 0 0 1 7 (-158290810099674) true).map Grid.toRows)
private def box27686_7_gram101_right : Option (Grid 12) := box27686_7_gram101_rightRows.map Grid.ofRows
private theorem box27686_7_gram101_right_eq : splitChild? row27686Orientation.signs box27686_7_gram101_run0 0 0 1 7 (-158290810099674) true = box27686_7_gram101_right := by decide +kernel

private def box27686_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram101_left.bind (run row27686Orientation.signs 2 0x95417541))).map Grid.toRows)
private def box27686_7_gram102_run0 : Option (Grid 12) := box27686_7_gram102_run0Rows.map Grid.ofRows
private theorem box27686_7_gram102_run0_eq : (box27686_7_gram101_left.bind (run row27686Orientation.signs 2 0x95417541)) = box27686_7_gram102_run0 := by decide +kernel

private theorem box27686_7_gram102_run : box27686_7_gram101_left.bind (run row27686Orientation.signs 2 0x95417541) = box27686_7_gram102_run0 :=
  box27686_7_gram102_run0_eq

private def box27686_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram102_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram102_left : Option (Grid 12) := box27686_7_gram102_leftRows.map Grid.ofRows
private theorem box27686_7_gram102_left_eq : splitChild? row27686Orientation.signs box27686_7_gram102_run0 0 0 1 10 (181778218432959) false = box27686_7_gram102_left := by decide +kernel

private def box27686_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram102_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram102_right : Option (Grid 12) := box27686_7_gram102_rightRows.map Grid.ofRows
private theorem box27686_7_gram102_right_eq : splitChild? row27686Orientation.signs box27686_7_gram102_run0 0 0 1 10 (181778218432959) true = box27686_7_gram102_right := by decide +kernel

private def box27686_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram102_left.bind (run row27686Orientation.signs 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451))).map Grid.toRows)
private def box27686_7_gram103_run0 : Option (Grid 12) := box27686_7_gram103_run0Rows.map Grid.ofRows
private theorem box27686_7_gram103_run0_eq : (box27686_7_gram102_left.bind (run row27686Orientation.signs 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451)) = box27686_7_gram103_run0 := by decide +kernel

private theorem box27686_7_gram103_run : box27686_7_gram102_left.bind (run row27686Orientation.signs 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451) = box27686_7_gram103_run0 :=
  box27686_7_gram103_run0_eq

private def box27686_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram103_run0 0 0 1 7 (-181778218432960) false).map Grid.toRows)
private def box27686_7_gram103_left : Option (Grid 12) := box27686_7_gram103_leftRows.map Grid.ofRows
private theorem box27686_7_gram103_left_eq : splitChild? row27686Orientation.signs box27686_7_gram103_run0 0 0 1 7 (-181778218432960) false = box27686_7_gram103_left := by decide +kernel

private def box27686_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram103_run0 0 0 1 7 (-181778218432960) true).map Grid.toRows)
private def box27686_7_gram103_right : Option (Grid 12) := box27686_7_gram103_rightRows.map Grid.ofRows
private theorem box27686_7_gram103_right_eq : splitChild? row27686Orientation.signs box27686_7_gram103_run0 0 0 1 7 (-181778218432960) true = box27686_7_gram103_right := by decide +kernel

private def box27686_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram103_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_7_gram104_run0 : Option (Grid 12) := box27686_7_gram104_run0Rows.map Grid.ofRows
private theorem box27686_7_gram104_run0_eq : (box27686_7_gram103_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_7_gram104_run0 := by decide +kernel

private theorem box27686_7_gram104_run : box27686_7_gram103_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_7_gram104_run0 :=
  box27686_7_gram104_run0_eq

def box27686_7_gram104 : Tree 12 := .close 1 0x7210
private theorem box27686_7_gram104_checked : box27686_7_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram104_run (by decide +kernel)

private def box27686_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram103_right.bind (run row27686Orientation.signs 18 0x95b885a787a38793987395738573974073a8537487a38793907375a14371754173417031))).map Grid.toRows)
private def box27686_7_gram105_run0 : Option (Grid 12) := box27686_7_gram105_run0Rows.map Grid.ofRows
private theorem box27686_7_gram105_run0_eq : (box27686_7_gram103_right.bind (run row27686Orientation.signs 18 0x95b885a787a38793987395738573974073a8537487a38793907375a14371754173417031)) = box27686_7_gram105_run0 := by decide +kernel

private theorem box27686_7_gram105_run : box27686_7_gram103_right.bind (run row27686Orientation.signs 18 0x95b885a787a38793987395738573974073a8537487a38793907375a14371754173417031) = box27686_7_gram105_run0 :=
  box27686_7_gram105_run0_eq

def box27686_7_gram105 : Tree 12 := .close 18 0x95b885a787a38793987395738573974073a8537487a38793907375a14371754173417031
private theorem box27686_7_gram105_checked : box27686_7_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram103_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram105_run (by decide +kernel)

def box27686_7_gram103 : Tree 12 := .split 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451 1 7 (-181778218432960) box27686_7_gram104 box27686_7_gram105
private theorem box27686_7_gram103_checked : box27686_7_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram103_run box27686_7_gram103_left_eq box27686_7_gram103_right_eq box27686_7_gram104_checked box27686_7_gram105_checked

private def box27686_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram102_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram106_run0 : Option (Grid 12) := box27686_7_gram106_run0Rows.map Grid.ofRows
private theorem box27686_7_gram106_run0_eq : (box27686_7_gram102_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram106_run0 := by decide +kernel

private theorem box27686_7_gram106_run : box27686_7_gram102_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram106_run0 :=
  box27686_7_gram106_run0_eq

def box27686_7_gram106 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram106_checked : box27686_7_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram106_run (by decide +kernel)

def box27686_7_gram102 : Tree 12 := .split 2 0x95417541 1 10 (181778218432959) box27686_7_gram103 box27686_7_gram106
private theorem box27686_7_gram102_checked : box27686_7_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram102_run box27686_7_gram102_left_eq box27686_7_gram102_right_eq box27686_7_gram103_checked box27686_7_gram106_checked

private def box27686_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram101_right.bind (run row27686Orientation.signs 19 0x71434371734171434371734171435471437173419740714375a1974173419143437173417031))).map Grid.toRows)
private def box27686_7_gram107_run0 : Option (Grid 12) := box27686_7_gram107_run0Rows.map Grid.ofRows
private theorem box27686_7_gram107_run0_eq : (box27686_7_gram101_right.bind (run row27686Orientation.signs 19 0x71434371734171434371734171435471437173419740714375a1974173419143437173417031)) = box27686_7_gram107_run0 := by decide +kernel

private theorem box27686_7_gram107_run : box27686_7_gram101_right.bind (run row27686Orientation.signs 19 0x71434371734171434371734171435471437173419740714375a1974173419143437173417031) = box27686_7_gram107_run0 :=
  box27686_7_gram107_run0_eq

private def box27686_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram107_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram107_left : Option (Grid 12) := box27686_7_gram107_leftRows.map Grid.ofRows
private theorem box27686_7_gram107_left_eq : splitChild? row27686Orientation.signs box27686_7_gram107_run0 0 0 1 10 (181778218432959) false = box27686_7_gram107_left := by decide +kernel

private def box27686_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram107_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram107_right : Option (Grid 12) := box27686_7_gram107_rightRows.map Grid.ofRows
private theorem box27686_7_gram107_right_eq : splitChild? row27686Orientation.signs box27686_7_gram107_run0 0 0 1 10 (181778218432959) true = box27686_7_gram107_right := by decide +kernel

private def box27686_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram107_left.bind (run row27686Orientation.signs 31 0x9374978397434371734171a587a37543a351734198104375537480a3547391737543714375a14371a051734150315374714375a154a1a471437173415041))).map Grid.toRows)
private def box27686_7_gram108_run0 : Option (Grid 12) := box27686_7_gram108_run0Rows.map Grid.ofRows
private theorem box27686_7_gram108_run0_eq : (box27686_7_gram107_left.bind (run row27686Orientation.signs 31 0x9374978397434371734171a587a37543a351734198104375537480a3547391737543714375a14371a051734150315374714375a154a1a471437173415041)) = box27686_7_gram108_run0 := by decide +kernel

private theorem box27686_7_gram108_run : box27686_7_gram107_left.bind (run row27686Orientation.signs 31 0x9374978397434371734171a587a37543a351734198104375537480a3547391737543714375a14371a051734150315374714375a154a1a471437173415041) = box27686_7_gram108_run0 :=
  box27686_7_gram108_run0_eq

def box27686_7_gram108 : Tree 12 := .close 31 0x9374978397434371734171a587a37543a351734198104375537480a3547391737543714375a14371a051734150315374714375a154a1a471437173415041
private theorem box27686_7_gram108_checked : box27686_7_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram108_run (by decide +kernel)

private def box27686_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram107_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram109_run0 : Option (Grid 12) := box27686_7_gram109_run0Rows.map Grid.ofRows
private theorem box27686_7_gram109_run0_eq : (box27686_7_gram107_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram109_run0 := by decide +kernel

private theorem box27686_7_gram109_run : box27686_7_gram107_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram109_run0 :=
  box27686_7_gram109_run0_eq

def box27686_7_gram109 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram109_checked : box27686_7_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram107_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram109_run (by decide +kernel)

def box27686_7_gram107 : Tree 12 := .split 19 0x71434371734171434371734171435471437173419740714375a1974173419143437173417031 1 10 (181778218432959) box27686_7_gram108 box27686_7_gram109
private theorem box27686_7_gram107_checked : box27686_7_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram107_run box27686_7_gram107_left_eq box27686_7_gram107_right_eq box27686_7_gram108_checked box27686_7_gram109_checked

def box27686_7_gram101 : Tree 12 := .split 5 0x437575a354a1a451a351 1 7 (-158290810099674) box27686_7_gram102 box27686_7_gram107
private theorem box27686_7_gram101_checked : box27686_7_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram101_run box27686_7_gram101_left_eq box27686_7_gram101_right_eq box27686_7_gram102_checked box27686_7_gram107_checked

def box27686_7_gram83 : Tree 12 := .split 0 0x0 1 10 (158290810099673) box27686_7_gram84 box27686_7_gram101
theorem box27686_7_gram83_checked : box27686_7_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram83_run box27686_7_gram83_left_eq box27686_7_gram83_right_eq box27686_7_gram84_checked box27686_7_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
