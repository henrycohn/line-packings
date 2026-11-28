module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

/-! # Gram checks for row 29512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_12_gram1_run : box29512_12_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram0_left

private def box29512_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram0_left 0 0 0 8 (119621583717204) false).map Grid.toRows)
private def box29512_12_gram1_left : Option (Grid 12) := box29512_12_gram1_leftRows.map Grid.ofRows
private theorem box29512_12_gram1_left_eq : splitChild? row29512Orientation.signs box29512_12_gram0_left 0 0 0 8 (119621583717204) false = box29512_12_gram1_left := by decide +kernel

private def box29512_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram0_left 0 0 0 8 (119621583717204) true).map Grid.toRows)
private def box29512_12_gram1_right : Option (Grid 12) := box29512_12_gram1_rightRows.map Grid.ofRows
private theorem box29512_12_gram1_right_eq : splitChild? row29512Orientation.signs box29512_12_gram0_left 0 0 0 8 (119621583717204) true = box29512_12_gram1_right := by decide +kernel

private def box29512_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram1_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_12_gram2_run0 : Option (Grid 12) := box29512_12_gram2_run0Rows.map Grid.ofRows
private theorem box29512_12_gram2_run0_eq : (box29512_12_gram1_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_12_gram2_run0 := by decide +kernel

private theorem box29512_12_gram2_run : box29512_12_gram1_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_12_gram2_run0 :=
  box29512_12_gram2_run0_eq

private def box29512_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram2_run0 0 0 4 8 (-163089952817595) false).map Grid.toRows)
private def box29512_12_gram2_left : Option (Grid 12) := box29512_12_gram2_leftRows.map Grid.ofRows
private theorem box29512_12_gram2_left_eq : splitChild? row29512Orientation.signs box29512_12_gram2_run0 0 0 4 8 (-163089952817595) false = box29512_12_gram2_left := by decide +kernel

private def box29512_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram2_run0 0 0 4 8 (-163089952817595) true).map Grid.toRows)
private def box29512_12_gram2_right : Option (Grid 12) := box29512_12_gram2_rightRows.map Grid.ofRows
private theorem box29512_12_gram2_right_eq : splitChild? row29512Orientation.signs box29512_12_gram2_run0 0 0 4 8 (-163089952817595) true = box29512_12_gram2_right := by decide +kernel

private def box29512_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram2_left.bind (run row29512Orientation.signs 9 0xa083a3808340a098a9849084948380438340))).map Grid.toRows)
private def box29512_12_gram3_run0 : Option (Grid 12) := box29512_12_gram3_run0Rows.map Grid.ofRows
private theorem box29512_12_gram3_run0_eq : (box29512_12_gram2_left.bind (run row29512Orientation.signs 9 0xa083a3808340a098a9849084948380438340)) = box29512_12_gram3_run0 := by decide +kernel

private theorem box29512_12_gram3_run : box29512_12_gram2_left.bind (run row29512Orientation.signs 9 0xa083a3808340a098a9849084948380438340) = box29512_12_gram3_run0 :=
  box29512_12_gram3_run0_eq

def box29512_12_gram3 : Tree 12 := .close 9 0xa083a3808340a098a9849084948380438340
private theorem box29512_12_gram3_checked : box29512_12_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram3_run (by decide +kernel)

private def box29512_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram2_right.bind (run row29512Orientation.signs 1 0x81a4))).map Grid.toRows)
private def box29512_12_gram4_run0 : Option (Grid 12) := box29512_12_gram4_run0Rows.map Grid.ofRows
private theorem box29512_12_gram4_run0_eq : (box29512_12_gram2_right.bind (run row29512Orientation.signs 1 0x81a4)) = box29512_12_gram4_run0 := by decide +kernel

private theorem box29512_12_gram4_run : box29512_12_gram2_right.bind (run row29512Orientation.signs 1 0x81a4) = box29512_12_gram4_run0 :=
  box29512_12_gram4_run0_eq

private def box29512_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram4_run0 0 0 0 8 (75137100611486) false).map Grid.toRows)
private def box29512_12_gram4_left : Option (Grid 12) := box29512_12_gram4_leftRows.map Grid.ofRows
private theorem box29512_12_gram4_left_eq : splitChild? row29512Orientation.signs box29512_12_gram4_run0 0 0 0 8 (75137100611486) false = box29512_12_gram4_left := by decide +kernel

private def box29512_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram4_run0 0 0 0 8 (75137100611486) true).map Grid.toRows)
private def box29512_12_gram4_right : Option (Grid 12) := box29512_12_gram4_rightRows.map Grid.ofRows
private theorem box29512_12_gram4_right_eq : splitChild? row29512Orientation.signs box29512_12_gram4_run0 0 0 0 8 (75137100611486) true = box29512_12_gram4_right := by decide +kernel

private def box29512_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720))).map Grid.toRows)
private def box29512_12_gram5_run0 : Option (Grid 12) := box29512_12_gram5_run0Rows.map Grid.ofRows
private theorem box29512_12_gram5_run0_eq : (box29512_12_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720)) = box29512_12_gram5_run0 := by decide +kernel

private theorem box29512_12_gram5_run : box29512_12_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720) = box29512_12_gram5_run0 :=
  box29512_12_gram5_run0_eq

def box29512_12_gram5 : Tree 12 := .close 3 0x847087408720
private theorem box29512_12_gram5_checked : box29512_12_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram5_run (by decide +kernel)

private def box29512_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720))).map Grid.toRows)
private def box29512_12_gram6_run0 : Option (Grid 12) := box29512_12_gram6_run0Rows.map Grid.ofRows
private theorem box29512_12_gram6_run0_eq : (box29512_12_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720)) = box29512_12_gram6_run0 := by decide +kernel

private theorem box29512_12_gram6_run : box29512_12_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720) = box29512_12_gram6_run0 :=
  box29512_12_gram6_run0_eq

private def box29512_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram6_run0 0 0 4 8 (-140339654262072) false).map Grid.toRows)
private def box29512_12_gram6_left : Option (Grid 12) := box29512_12_gram6_leftRows.map Grid.ofRows
private theorem box29512_12_gram6_left_eq : splitChild? row29512Orientation.signs box29512_12_gram6_run0 0 0 4 8 (-140339654262072) false = box29512_12_gram6_left := by decide +kernel

private def box29512_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram6_run0 0 0 4 8 (-140339654262072) true).map Grid.toRows)
private def box29512_12_gram6_right : Option (Grid 12) := box29512_12_gram6_rightRows.map Grid.ofRows
private theorem box29512_12_gram6_right_eq : splitChild? row29512Orientation.signs box29512_12_gram6_run0 0 0 4 8 (-140339654262072) true = box29512_12_gram6_right := by decide +kernel

private def box29512_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_12_gram7_run0 : Option (Grid 12) := box29512_12_gram7_run0Rows.map Grid.ofRows
private theorem box29512_12_gram7_run0_eq : (box29512_12_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_12_gram7_run0 := by decide +kernel

private theorem box29512_12_gram7_run : box29512_12_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_12_gram7_run0 :=
  box29512_12_gram7_run0_eq

def box29512_12_gram7 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_12_gram7_checked : box29512_12_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram7_run (by decide +kernel)

private def box29512_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_12_gram8_run0 : Option (Grid 12) := box29512_12_gram8_run0Rows.map Grid.ofRows
private theorem box29512_12_gram8_run0_eq : (box29512_12_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_12_gram8_run0 := by decide +kernel

private theorem box29512_12_gram8_run : box29512_12_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_12_gram8_run0 :=
  box29512_12_gram8_run0_eq

def box29512_12_gram8 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_12_gram8_checked : box29512_12_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram8_run (by decide +kernel)

def box29512_12_gram6 : Tree 12 := .split 6 0xa098a7848791814081308720 4 8 (-140339654262072) box29512_12_gram7 box29512_12_gram8
private theorem box29512_12_gram6_checked : box29512_12_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram6_run box29512_12_gram6_left_eq box29512_12_gram6_right_eq box29512_12_gram7_checked box29512_12_gram8_checked

def box29512_12_gram4 : Tree 12 := .split 1 0x81a4 0 8 (75137100611486) box29512_12_gram5 box29512_12_gram6
private theorem box29512_12_gram4_checked : box29512_12_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram4_run box29512_12_gram4_left_eq box29512_12_gram4_right_eq box29512_12_gram5_checked box29512_12_gram6_checked

def box29512_12_gram2 : Tree 12 := .split 1 0x8340 4 8 (-163089952817595) box29512_12_gram3 box29512_12_gram4
private theorem box29512_12_gram2_checked : box29512_12_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram2_run box29512_12_gram2_left_eq box29512_12_gram2_right_eq box29512_12_gram3_checked box29512_12_gram4_checked

private theorem box29512_12_gram9_run : box29512_12_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram1_right

private def box29512_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram1_right 0 0 4 8 (-163089952817595) false).map Grid.toRows)
private def box29512_12_gram9_left : Option (Grid 12) := box29512_12_gram9_leftRows.map Grid.ofRows
private theorem box29512_12_gram9_left_eq : splitChild? row29512Orientation.signs box29512_12_gram1_right 0 0 4 8 (-163089952817595) false = box29512_12_gram9_left := by decide +kernel

private def box29512_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram1_right 0 0 4 8 (-163089952817595) true).map Grid.toRows)
private def box29512_12_gram9_right : Option (Grid 12) := box29512_12_gram9_rightRows.map Grid.ofRows
private theorem box29512_12_gram9_right_eq : splitChild? row29512Orientation.signs box29512_12_gram1_right 0 0 4 8 (-163089952817595) true = box29512_12_gram9_right := by decide +kernel

private def box29512_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram9_left.bind (run row29512Orientation.signs 32 0x647264704270764064b964984298b4979286708260828672769160919781968196718761974071408130618581a48794819461948094a17485a3708264728032968194309130813076b842a8649887a48194a78490848374948387408340))).map Grid.toRows)
private def box29512_12_gram10_run0 : Option (Grid 12) := box29512_12_gram10_run0Rows.map Grid.ofRows
private theorem box29512_12_gram10_run0_eq : (box29512_12_gram9_left.bind (run row29512Orientation.signs 32 0x647264704270764064b964984298b4979286708260828672769160919781968196718761974071408130618581a48794819461948094a17485a3708264728032968194309130813076b842a8649887a48194a78490848374948387408340)) = box29512_12_gram10_run0 := by decide +kernel

private def box29512_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram10_run0.bind (run row29512Orientation.signs 15 0x647264704270764064b964984298b4979286708260828672769160919781))).map Grid.toRows)
private def box29512_12_gram10_run32 : Option (Grid 12) := box29512_12_gram10_run32Rows.map Grid.ofRows
private theorem box29512_12_gram10_run32_eq : (box29512_12_gram10_run0.bind (run row29512Orientation.signs 15 0x647264704270764064b964984298b4979286708260828672769160919781)) = box29512_12_gram10_run32 := by decide +kernel

private theorem box29512_12_gram10_run : box29512_12_gram9_left.bind (run row29512Orientation.signs 47 0x647264704270764064b964984298b4979286708260828672769160919781968196718761974071408130618581a48794819461948094a17485a3708264728032968194309130813076b842a8649887a48194a78490848374948387408340) = box29512_12_gram10_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x647264704270764064b964984298b4979286708260828672769160919781968196718761974071408130618581a48794819461948094a17485a3708264728032968194309130813076b842a8649887a48194a78490848374948387408340 box29512_12_gram10_run0_eq (box29512_12_gram10_run32_eq)

def box29512_12_gram10 : Tree 12 := .close 47 0x647264704270764064b964984298b4979286708260828672769160919781968196718761974071408130618581a48794819461948094a17485a3708264728032968194309130813076b842a8649887a48194a78490848374948387408340
private theorem box29512_12_gram10_checked : box29512_12_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram10_run (by decide +kernel)

private theorem box29512_12_gram11_run : box29512_12_gram9_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram9_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram9_right

private def box29512_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram9_right 0 0 0 8 (164106066822922) false).map Grid.toRows)
private def box29512_12_gram11_left : Option (Grid 12) := box29512_12_gram11_leftRows.map Grid.ofRows
private theorem box29512_12_gram11_left_eq : splitChild? row29512Orientation.signs box29512_12_gram9_right 0 0 0 8 (164106066822922) false = box29512_12_gram11_left := by decide +kernel

private def box29512_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram9_right 0 0 0 8 (164106066822922) true).map Grid.toRows)
private def box29512_12_gram11_right : Option (Grid 12) := box29512_12_gram11_rightRows.map Grid.ofRows
private theorem box29512_12_gram11_right_eq : splitChild? row29512Orientation.signs box29512_12_gram9_right 0 0 0 8 (164106066822922) true = box29512_12_gram11_right := by decide +kernel

private def box29512_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram11_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_12_gram12_run0 : Option (Grid 12) := box29512_12_gram12_run0Rows.map Grid.ofRows
private theorem box29512_12_gram12_run0_eq : (box29512_12_gram11_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_12_gram12_run0 := by decide +kernel

private theorem box29512_12_gram12_run : box29512_12_gram11_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_12_gram12_run0 :=
  box29512_12_gram12_run0_eq

private def box29512_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram12_run0 0 0 4 8 (-140339654262072) false).map Grid.toRows)
private def box29512_12_gram12_left : Option (Grid 12) := box29512_12_gram12_leftRows.map Grid.ofRows
private theorem box29512_12_gram12_left_eq : splitChild? row29512Orientation.signs box29512_12_gram12_run0 0 0 4 8 (-140339654262072) false = box29512_12_gram12_left := by decide +kernel

private def box29512_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram12_run0 0 0 4 8 (-140339654262072) true).map Grid.toRows)
private def box29512_12_gram12_right : Option (Grid 12) := box29512_12_gram12_rightRows.map Grid.ofRows
private theorem box29512_12_gram12_right_eq : splitChild? row29512Orientation.signs box29512_12_gram12_run0 0 0 4 8 (-140339654262072) true = box29512_12_gram12_right := by decide +kernel

private def box29512_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram12_left.bind (run row29512Orientation.signs 4 0xa283a28432808340))).map Grid.toRows)
private def box29512_12_gram13_run0 : Option (Grid 12) := box29512_12_gram13_run0Rows.map Grid.ofRows
private theorem box29512_12_gram13_run0_eq : (box29512_12_gram12_left.bind (run row29512Orientation.signs 4 0xa283a28432808340)) = box29512_12_gram13_run0 := by decide +kernel

private theorem box29512_12_gram13_run : box29512_12_gram12_left.bind (run row29512Orientation.signs 4 0xa283a28432808340) = box29512_12_gram13_run0 :=
  box29512_12_gram13_run0_eq

private def box29512_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram13_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box29512_12_gram13_left : Option (Grid 12) := box29512_12_gram13_leftRows.map Grid.ofRows
private theorem box29512_12_gram13_left_eq : splitChild? row29512Orientation.signs box29512_12_gram13_run0 0 0 0 8 (141863825270063) false = box29512_12_gram13_left := by decide +kernel

private def box29512_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram13_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box29512_12_gram13_right : Option (Grid 12) := box29512_12_gram13_rightRows.map Grid.ofRows
private theorem box29512_12_gram13_right_eq : splitChild? row29512Orientation.signs box29512_12_gram13_run0 0 0 0 8 (141863825270063) true = box29512_12_gram13_right := by decide +kernel

private def box29512_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram13_left.bind (run row29512Orientation.signs 3 0x80a4a084a082))).map Grid.toRows)
private def box29512_12_gram14_run0 : Option (Grid 12) := box29512_12_gram14_run0Rows.map Grid.ofRows
private theorem box29512_12_gram14_run0_eq : (box29512_12_gram13_left.bind (run row29512Orientation.signs 3 0x80a4a084a082)) = box29512_12_gram14_run0 := by decide +kernel

private theorem box29512_12_gram14_run : box29512_12_gram13_left.bind (run row29512Orientation.signs 3 0x80a4a084a082) = box29512_12_gram14_run0 :=
  box29512_12_gram14_run0_eq

def box29512_12_gram14 : Tree 12 := .close 3 0x80a4a084a082
private theorem box29512_12_gram14_checked : box29512_12_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram14_run (by decide +kernel)

private def box29512_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram13_right.bind (run row29512Orientation.signs 31 0x86718740714061a57082a6728791876161a5a283a672768132a0a740a1406185a084a04161a581a4a184a1322130a68585a3a28385323280834081408130))).map Grid.toRows)
private def box29512_12_gram15_run0 : Option (Grid 12) := box29512_12_gram15_run0Rows.map Grid.ofRows
private theorem box29512_12_gram15_run0_eq : (box29512_12_gram13_right.bind (run row29512Orientation.signs 31 0x86718740714061a57082a6728791876161a5a283a672768132a0a740a1406185a084a04161a581a4a184a1322130a68585a3a28385323280834081408130)) = box29512_12_gram15_run0 := by decide +kernel

private theorem box29512_12_gram15_run : box29512_12_gram13_right.bind (run row29512Orientation.signs 31 0x86718740714061a57082a6728791876161a5a283a672768132a0a740a1406185a084a04161a581a4a184a1322130a68585a3a28385323280834081408130) = box29512_12_gram15_run0 :=
  box29512_12_gram15_run0_eq

def box29512_12_gram15 : Tree 12 := .close 31 0x86718740714061a57082a6728791876161a5a283a672768132a0a740a1406185a084a04161a581a4a184a1322130a68585a3a28385323280834081408130
private theorem box29512_12_gram15_checked : box29512_12_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram15_run (by decide +kernel)

def box29512_12_gram13 : Tree 12 := .split 4 0xa283a28432808340 0 8 (141863825270063) box29512_12_gram14 box29512_12_gram15
private theorem box29512_12_gram13_checked : box29512_12_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram13_run box29512_12_gram13_left_eq box29512_12_gram13_right_eq box29512_12_gram14_checked box29512_12_gram15_checked

private def box29512_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram12_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_12_gram16_run0 : Option (Grid 12) := box29512_12_gram16_run0Rows.map Grid.ofRows
private theorem box29512_12_gram16_run0_eq : (box29512_12_gram12_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_12_gram16_run0 := by decide +kernel

private theorem box29512_12_gram16_run : box29512_12_gram12_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_12_gram16_run0 :=
  box29512_12_gram16_run0_eq

private def box29512_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram16_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box29512_12_gram16_left : Option (Grid 12) := box29512_12_gram16_leftRows.map Grid.ofRows
private theorem box29512_12_gram16_left_eq : splitChild? row29512Orientation.signs box29512_12_gram16_run0 0 0 0 8 (141863825270063) false = box29512_12_gram16_left := by decide +kernel

private def box29512_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram16_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box29512_12_gram16_right : Option (Grid 12) := box29512_12_gram16_rightRows.map Grid.ofRows
private theorem box29512_12_gram16_right_eq : splitChild? row29512Orientation.signs box29512_12_gram16_run0 0 0 0 8 (141863825270063) true = box29512_12_gram16_right := by decide +kernel

private def box29512_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram16_left.bind (run row29512Orientation.signs 5 0x40a8a087a784a0828740))).map Grid.toRows)
private def box29512_12_gram17_run0 : Option (Grid 12) := box29512_12_gram17_run0Rows.map Grid.ofRows
private theorem box29512_12_gram17_run0_eq : (box29512_12_gram16_left.bind (run row29512Orientation.signs 5 0x40a8a087a784a0828740)) = box29512_12_gram17_run0 := by decide +kernel

private theorem box29512_12_gram17_run : box29512_12_gram16_left.bind (run row29512Orientation.signs 5 0x40a8a087a784a0828740) = box29512_12_gram17_run0 :=
  box29512_12_gram17_run0_eq

def box29512_12_gram17 : Tree 12 := .close 5 0x40a8a087a784a0828740
private theorem box29512_12_gram17_checked : box29512_12_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram17_run (by decide +kernel)

private def box29512_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram16_right.bind (run row29512Orientation.signs 17 0xa34085a480a4a08454a3a04161a581a4a18481a4a1322130a2833280834081408130))).map Grid.toRows)
private def box29512_12_gram18_run0 : Option (Grid 12) := box29512_12_gram18_run0Rows.map Grid.ofRows
private theorem box29512_12_gram18_run0_eq : (box29512_12_gram16_right.bind (run row29512Orientation.signs 17 0xa34085a480a4a08454a3a04161a581a4a18481a4a1322130a2833280834081408130)) = box29512_12_gram18_run0 := by decide +kernel

private theorem box29512_12_gram18_run : box29512_12_gram16_right.bind (run row29512Orientation.signs 17 0xa34085a480a4a08454a3a04161a581a4a18481a4a1322130a2833280834081408130) = box29512_12_gram18_run0 :=
  box29512_12_gram18_run0_eq

private def box29512_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram18_run0 0 0 4 8 (-128964504984311) false).map Grid.toRows)
private def box29512_12_gram18_left : Option (Grid 12) := box29512_12_gram18_leftRows.map Grid.ofRows
private theorem box29512_12_gram18_left_eq : splitChild? row29512Orientation.signs box29512_12_gram18_run0 0 0 4 8 (-128964504984311) false = box29512_12_gram18_left := by decide +kernel

private def box29512_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram18_run0 0 0 4 8 (-128964504984311) true).map Grid.toRows)
private def box29512_12_gram18_right : Option (Grid 12) := box29512_12_gram18_rightRows.map Grid.ofRows
private theorem box29512_12_gram18_right_eq : splitChild? row29512Orientation.signs box29512_12_gram18_run0 0 0 4 8 (-128964504984311) true = box29512_12_gram18_right := by decide +kernel

private def box29512_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram18_left.bind (run row29512Orientation.signs 26 0x8764865485a354a3647254a1768164815381867187614280a1408140618581a480a46184a08485a3647276814280874083408140))).map Grid.toRows)
private def box29512_12_gram19_run0 : Option (Grid 12) := box29512_12_gram19_run0Rows.map Grid.ofRows
private theorem box29512_12_gram19_run0_eq : (box29512_12_gram18_left.bind (run row29512Orientation.signs 26 0x8764865485a354a3647254a1768164815381867187614280a1408140618581a480a46184a08485a3647276814280874083408140)) = box29512_12_gram19_run0 := by decide +kernel

private theorem box29512_12_gram19_run : box29512_12_gram18_left.bind (run row29512Orientation.signs 26 0x8764865485a354a3647254a1768164815381867187614280a1408140618581a480a46184a08485a3647276814280874083408140) = box29512_12_gram19_run0 :=
  box29512_12_gram19_run0_eq

def box29512_12_gram19 : Tree 12 := .close 26 0x8764865485a354a3647254a1768164815381867187614280a1408140618581a480a46184a08485a3647276814280874083408140
private theorem box29512_12_gram19_checked : box29512_12_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram19_run (by decide +kernel)

private def box29512_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram18_right.bind (run row29512Orientation.signs 19 0xa1656184a672647264814280a74080a4a284a1846184a084a283647276814280874083408140))).map Grid.toRows)
private def box29512_12_gram20_run0 : Option (Grid 12) := box29512_12_gram20_run0Rows.map Grid.ofRows
private theorem box29512_12_gram20_run0_eq : (box29512_12_gram18_right.bind (run row29512Orientation.signs 19 0xa1656184a672647264814280a74080a4a284a1846184a084a283647276814280874083408140)) = box29512_12_gram20_run0 := by decide +kernel

private theorem box29512_12_gram20_run : box29512_12_gram18_right.bind (run row29512Orientation.signs 19 0xa1656184a672647264814280a74080a4a284a1846184a084a283647276814280874083408140) = box29512_12_gram20_run0 :=
  box29512_12_gram20_run0_eq

def box29512_12_gram20 : Tree 12 := .close 19 0xa1656184a672647264814280a74080a4a284a1846184a084a283647276814280874083408140
private theorem box29512_12_gram20_checked : box29512_12_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram20_run (by decide +kernel)

def box29512_12_gram18 : Tree 12 := .split 17 0xa34085a480a4a08454a3a04161a581a4a18481a4a1322130a2833280834081408130 4 8 (-128964504984311) box29512_12_gram19 box29512_12_gram20
private theorem box29512_12_gram18_checked : box29512_12_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram18_run box29512_12_gram18_left_eq box29512_12_gram18_right_eq box29512_12_gram19_checked box29512_12_gram20_checked

def box29512_12_gram16 : Tree 12 := .split 1 0xa284 0 8 (141863825270063) box29512_12_gram17 box29512_12_gram18
private theorem box29512_12_gram16_checked : box29512_12_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram16_run box29512_12_gram16_left_eq box29512_12_gram16_right_eq box29512_12_gram17_checked box29512_12_gram18_checked

def box29512_12_gram12 : Tree 12 := .split 1 0x8340 4 8 (-140339654262072) box29512_12_gram13 box29512_12_gram16
private theorem box29512_12_gram12_checked : box29512_12_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram12_run box29512_12_gram12_left_eq box29512_12_gram12_right_eq box29512_12_gram13_checked box29512_12_gram16_checked

private theorem box29512_12_gram21_run : box29512_12_gram11_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram11_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram11_right

private def box29512_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram11_right 0 0 4 8 (-140339654262072) false).map Grid.toRows)
private def box29512_12_gram21_left : Option (Grid 12) := box29512_12_gram21_leftRows.map Grid.ofRows
private theorem box29512_12_gram21_left_eq : splitChild? row29512Orientation.signs box29512_12_gram11_right 0 0 4 8 (-140339654262072) false = box29512_12_gram21_left := by decide +kernel

private def box29512_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram11_right 0 0 4 8 (-140339654262072) true).map Grid.toRows)
private def box29512_12_gram21_right : Option (Grid 12) := box29512_12_gram21_rightRows.map Grid.ofRows
private theorem box29512_12_gram21_right_eq : splitChild? row29512Orientation.signs box29512_12_gram11_right 0 0 4 8 (-140339654262072) true = box29512_12_gram21_right := by decide +kernel

private def box29512_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram21_left.bind (run row29512Orientation.signs 7 0x81949430a2849084948187408140))).map Grid.toRows)
private def box29512_12_gram22_run0 : Option (Grid 12) := box29512_12_gram22_run0Rows.map Grid.ofRows
private theorem box29512_12_gram22_run0_eq : (box29512_12_gram21_left.bind (run row29512Orientation.signs 7 0x81949430a2849084948187408140)) = box29512_12_gram22_run0 := by decide +kernel

private theorem box29512_12_gram22_run : box29512_12_gram21_left.bind (run row29512Orientation.signs 7 0x81949430a2849084948187408140) = box29512_12_gram22_run0 :=
  box29512_12_gram22_run0_eq

private def box29512_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram22_run0 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box29512_12_gram22_left : Option (Grid 12) := box29512_12_gram22_leftRows.map Grid.ofRows
private theorem box29512_12_gram22_left_eq : splitChild? row29512Orientation.signs box29512_12_gram22_run0 0 0 0 8 (186348308375781) false = box29512_12_gram22_left := by decide +kernel

private def box29512_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram22_run0 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box29512_12_gram22_right : Option (Grid 12) := box29512_12_gram22_rightRows.map Grid.ofRows
private theorem box29512_12_gram22_right_eq : splitChild? row29512Orientation.signs box29512_12_gram22_run0 0 0 0 8 (186348308375781) true = box29512_12_gram22_right := by decide +kernel

private def box29512_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram22_left.bind (run row29512Orientation.signs 9 0xa13221306398a68585a3a283853232808340))).map Grid.toRows)
private def box29512_12_gram23_run0 : Option (Grid 12) := box29512_12_gram23_run0Rows.map Grid.ofRows
private theorem box29512_12_gram23_run0_eq : (box29512_12_gram22_left.bind (run row29512Orientation.signs 9 0xa13221306398a68585a3a283853232808340)) = box29512_12_gram23_run0 := by decide +kernel

private theorem box29512_12_gram23_run : box29512_12_gram22_left.bind (run row29512Orientation.signs 9 0xa13221306398a68585a3a283853232808340) = box29512_12_gram23_run0 :=
  box29512_12_gram23_run0_eq

private def box29512_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram23_run0 0 0 4 8 (-151714803539834) false).map Grid.toRows)
private def box29512_12_gram23_left : Option (Grid 12) := box29512_12_gram23_leftRows.map Grid.ofRows
private theorem box29512_12_gram23_left_eq : splitChild? row29512Orientation.signs box29512_12_gram23_run0 0 0 4 8 (-151714803539834) false = box29512_12_gram23_left := by decide +kernel

private def box29512_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram23_run0 0 0 4 8 (-151714803539834) true).map Grid.toRows)
private def box29512_12_gram23_right : Option (Grid 12) := box29512_12_gram23_rightRows.map Grid.ofRows
private theorem box29512_12_gram23_right_eq : splitChild? row29512Orientation.signs box29512_12_gram23_run0 0 0 4 8 (-151714803539834) true = box29512_12_gram23_right := by decide +kernel

private def box29512_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram23_left.bind (run row29512Orientation.signs 21 0x817661858794819471948672879176919681974071409430618581949184908485a37082874083408140))).map Grid.toRows)
private def box29512_12_gram24_run0 : Option (Grid 12) := box29512_12_gram24_run0Rows.map Grid.ofRows
private theorem box29512_12_gram24_run0_eq : (box29512_12_gram23_left.bind (run row29512Orientation.signs 21 0x817661858794819471948672879176919681974071409430618581949184908485a37082874083408140)) = box29512_12_gram24_run0 := by decide +kernel

private theorem box29512_12_gram24_run : box29512_12_gram23_left.bind (run row29512Orientation.signs 21 0x817661858794819471948672879176919681974071409430618581949184908485a37082874083408140) = box29512_12_gram24_run0 :=
  box29512_12_gram24_run0_eq

def box29512_12_gram24 : Tree 12 := .close 21 0x817661858794819471948672879176919681974071409430618581949184908485a37082874083408140
private theorem box29512_12_gram24_checked : box29512_12_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram24_run (by decide +kernel)

private def box29512_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram23_right.bind (run row29512Orientation.signs 19 0x714061a5a6727681a740974061a5a2837082879132a097407140a08470828791a041a1848140))).map Grid.toRows)
private def box29512_12_gram25_run0 : Option (Grid 12) := box29512_12_gram25_run0Rows.map Grid.ofRows
private theorem box29512_12_gram25_run0_eq : (box29512_12_gram23_right.bind (run row29512Orientation.signs 19 0x714061a5a6727681a740974061a5a2837082879132a097407140a08470828791a041a1848140)) = box29512_12_gram25_run0 := by decide +kernel

private theorem box29512_12_gram25_run : box29512_12_gram23_right.bind (run row29512Orientation.signs 19 0x714061a5a6727681a740974061a5a2837082879132a097407140a08470828791a041a1848140) = box29512_12_gram25_run0 :=
  box29512_12_gram25_run0_eq

private def box29512_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram25_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box29512_12_gram25_left : Option (Grid 12) := box29512_12_gram25_leftRows.map Grid.ofRows
private theorem box29512_12_gram25_left_eq : splitChild? row29512Orientation.signs box29512_12_gram25_run0 0 0 0 8 (175227187599351) false = box29512_12_gram25_left := by decide +kernel

private def box29512_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram25_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box29512_12_gram25_right : Option (Grid 12) := box29512_12_gram25_rightRows.map Grid.ofRows
private theorem box29512_12_gram25_right_eq : splitChild? row29512Orientation.signs box29512_12_gram25_run0 0 0 0 8 (175227187599351) true = box29512_12_gram25_right := by decide +kernel

private def box29512_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram25_left.bind (run row29512Orientation.signs 23 0x816585a3614363826481638186718740a340714061856184a08485a3708286726472768153814280874083408140))).map Grid.toRows)
private def box29512_12_gram26_run0 : Option (Grid 12) := box29512_12_gram26_run0Rows.map Grid.ofRows
private theorem box29512_12_gram26_run0_eq : (box29512_12_gram25_left.bind (run row29512Orientation.signs 23 0x816585a3614363826481638186718740a340714061856184a08485a3708286726472768153814280874083408140)) = box29512_12_gram26_run0 := by decide +kernel

private theorem box29512_12_gram26_run : box29512_12_gram25_left.bind (run row29512Orientation.signs 23 0x816585a3614363826481638186718740a340714061856184a08485a3708286726472768153814280874083408140) = box29512_12_gram26_run0 :=
  box29512_12_gram26_run0_eq

def box29512_12_gram26 : Tree 12 := .close 23 0x816585a3614363826481638186718740a340714061856184a08485a3708286726472768153814280874083408140
private theorem box29512_12_gram26_checked : box29512_12_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram26_run (by decide +kernel)

private def box29512_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram25_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a1658194a184a6726172768186718721a74071409430213061858194908485a3a283218370828672879176819481538132808740834081408320))).map Grid.toRows)
private def box29512_12_gram27_run0 : Option (Grid 12) := box29512_12_gram27_run0Rows.map Grid.ofRows
private theorem box29512_12_gram27_run0_eq : (box29512_12_gram25_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a1658194a184a6726172768186718721a74071409430213061858194908485a3a283218370828672879176819481538132808740834081408320)) = box29512_12_gram27_run0 := by decide +kernel

private theorem box29512_12_gram27_run : box29512_12_gram25_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a1658194a184a6726172768186718721a74071409430213061858194908485a3a283218370828672879176819481538132808740834081408320) = box29512_12_gram27_run0 :=
  box29512_12_gram27_run0_eq

def box29512_12_gram27 : Tree 12 := .close 32 0x41a8817661a5a1658194a184a6726172768186718721a74071409430213061858194908485a3a283218370828672879176819481538132808740834081408320
private theorem box29512_12_gram27_checked : box29512_12_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram27_run (by decide +kernel)

def box29512_12_gram25 : Tree 12 := .split 19 0x714061a5a6727681a740974061a5a2837082879132a097407140a08470828791a041a1848140 0 8 (175227187599351) box29512_12_gram26 box29512_12_gram27
private theorem box29512_12_gram25_checked : box29512_12_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram25_run box29512_12_gram25_left_eq box29512_12_gram25_right_eq box29512_12_gram26_checked box29512_12_gram27_checked

def box29512_12_gram23 : Tree 12 := .split 9 0xa13221306398a68585a3a283853232808340 4 8 (-151714803539834) box29512_12_gram24 box29512_12_gram25
private theorem box29512_12_gram23_checked : box29512_12_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram23_run box29512_12_gram23_left_eq box29512_12_gram23_right_eq box29512_12_gram24_checked box29512_12_gram25_checked

private def box29512_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram22_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_12_gram28_run0 : Option (Grid 12) := box29512_12_gram28_run0Rows.map Grid.ofRows
private theorem box29512_12_gram28_run0_eq : (box29512_12_gram22_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_12_gram28_run0 := by decide +kernel

private theorem box29512_12_gram28_run : box29512_12_gram22_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_12_gram28_run0 :=
  box29512_12_gram28_run0_eq

def box29512_12_gram28 : Tree 12 := .close 2 0x80438320
private theorem box29512_12_gram28_checked : box29512_12_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram28_run (by decide +kernel)

def box29512_12_gram22 : Tree 12 := .split 7 0x81949430a2849084948187408140 0 8 (186348308375781) box29512_12_gram23 box29512_12_gram28
private theorem box29512_12_gram22_checked : box29512_12_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram22_run box29512_12_gram22_left_eq box29512_12_gram22_right_eq box29512_12_gram23_checked box29512_12_gram28_checked

private def box29512_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram21_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_12_gram29_run0 : Option (Grid 12) := box29512_12_gram29_run0Rows.map Grid.ofRows
private theorem box29512_12_gram29_run0_eq : (box29512_12_gram21_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_12_gram29_run0 := by decide +kernel

private theorem box29512_12_gram29_run : box29512_12_gram21_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_12_gram29_run0 :=
  box29512_12_gram29_run0_eq

private def box29512_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram29_run0 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box29512_12_gram29_left : Option (Grid 12) := box29512_12_gram29_leftRows.map Grid.ofRows
private theorem box29512_12_gram29_left_eq : splitChild? row29512Orientation.signs box29512_12_gram29_run0 0 0 0 8 (186348308375781) false = box29512_12_gram29_left := by decide +kernel

private def box29512_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram29_run0 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box29512_12_gram29_right : Option (Grid 12) := box29512_12_gram29_rightRows.map Grid.ofRows
private theorem box29512_12_gram29_right_eq : splitChild? row29512Orientation.signs box29512_12_gram29_run0 0 0 0 8 (186348308375781) true = box29512_12_gram29_right := by decide +kernel

private def box29512_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram29_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_12_gram30_run0 : Option (Grid 12) := box29512_12_gram30_run0Rows.map Grid.ofRows
private theorem box29512_12_gram30_run0_eq : (box29512_12_gram29_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_12_gram30_run0 := by decide +kernel

private theorem box29512_12_gram30_run : box29512_12_gram29_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_12_gram30_run0 :=
  box29512_12_gram30_run0_eq

private def box29512_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram30_run0 0 0 4 8 (-128964504984311) false).map Grid.toRows)
private def box29512_12_gram30_left : Option (Grid 12) := box29512_12_gram30_leftRows.map Grid.ofRows
private theorem box29512_12_gram30_left_eq : splitChild? row29512Orientation.signs box29512_12_gram30_run0 0 0 4 8 (-128964504984311) false = box29512_12_gram30_left := by decide +kernel

private def box29512_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram30_run0 0 0 4 8 (-128964504984311) true).map Grid.toRows)
private def box29512_12_gram30_right : Option (Grid 12) := box29512_12_gram30_rightRows.map Grid.ofRows
private theorem box29512_12_gram30_right_eq : splitChild? row29512Orientation.signs box29512_12_gram30_run0 0 0 4 8 (-128964504984311) true = box29512_12_gram30_right := by decide +kernel

private def box29512_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram30_left.bind (run row29512Orientation.signs 15 0x87a4a740a340a084a03161a5a685a184a132814081302130a28332808340))).map Grid.toRows)
private def box29512_12_gram31_run0 : Option (Grid 12) := box29512_12_gram31_run0Rows.map Grid.ofRows
private theorem box29512_12_gram31_run0_eq : (box29512_12_gram30_left.bind (run row29512Orientation.signs 15 0x87a4a740a340a084a03161a5a685a184a132814081302130a28332808340)) = box29512_12_gram31_run0 := by decide +kernel

private theorem box29512_12_gram31_run : box29512_12_gram30_left.bind (run row29512Orientation.signs 15 0x87a4a740a340a084a03161a5a685a184a132814081302130a28332808340) = box29512_12_gram31_run0 :=
  box29512_12_gram31_run0_eq

private def box29512_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram31_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box29512_12_gram31_left : Option (Grid 12) := box29512_12_gram31_leftRows.map Grid.ofRows
private theorem box29512_12_gram31_left_eq : splitChild? row29512Orientation.signs box29512_12_gram31_run0 0 0 0 8 (175227187599351) false = box29512_12_gram31_left := by decide +kernel

private def box29512_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram31_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box29512_12_gram31_right : Option (Grid 12) := box29512_12_gram31_rightRows.map Grid.ofRows
private theorem box29512_12_gram31_right_eq : splitChild? row29512Orientation.signs box29512_12_gram31_run0 0 0 0 8 (175227187599351) true = box29512_12_gram31_right := by decide +kernel

private def box29512_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram31_left.bind (run row29512Orientation.signs 16 0xa1656184a6726481a740a1406184a084a2837082647276814280874083408140))).map Grid.toRows)
private def box29512_12_gram32_run0 : Option (Grid 12) := box29512_12_gram32_run0Rows.map Grid.ofRows
private theorem box29512_12_gram32_run0_eq : (box29512_12_gram31_left.bind (run row29512Orientation.signs 16 0xa1656184a6726481a740a1406184a084a2837082647276814280874083408140)) = box29512_12_gram32_run0 := by decide +kernel

private theorem box29512_12_gram32_run : box29512_12_gram31_left.bind (run row29512Orientation.signs 16 0xa1656184a6726481a740a1406184a084a2837082647276814280874083408140) = box29512_12_gram32_run0 :=
  box29512_12_gram32_run0_eq

def box29512_12_gram32 : Tree 12 := .close 16 0xa1656184a6726481a740a1406184a084a2837082647276814280874083408140
private theorem box29512_12_gram32_checked : box29512_12_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram32_run (by decide +kernel)

private def box29512_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram31_right.bind (run row29512Orientation.signs 32 0x6074604370826082768164816381867187618740714063b761a5a1657082a67261727681a7408740734071402130a084a2832183708264727681428032808740834081408320))).map Grid.toRows)
private def box29512_12_gram33_run0 : Option (Grid 12) := box29512_12_gram33_run0Rows.map Grid.ofRows
private theorem box29512_12_gram33_run0_eq : (box29512_12_gram31_right.bind (run row29512Orientation.signs 32 0x6074604370826082768164816381867187618740714063b761a5a1657082a67261727681a7408740734071402130a084a2832183708264727681428032808740834081408320)) = box29512_12_gram33_run0 := by decide +kernel

private def box29512_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram33_run0.bind (run row29512Orientation.signs 3 0x607460437082))).map Grid.toRows)
private def box29512_12_gram33_run32 : Option (Grid 12) := box29512_12_gram33_run32Rows.map Grid.ofRows
private theorem box29512_12_gram33_run32_eq : (box29512_12_gram33_run0.bind (run row29512Orientation.signs 3 0x607460437082)) = box29512_12_gram33_run32 := by decide +kernel

private theorem box29512_12_gram33_run : box29512_12_gram31_right.bind (run row29512Orientation.signs 35 0x6074604370826082768164816381867187618740714063b761a5a1657082a67261727681a7408740734071402130a084a2832183708264727681428032808740834081408320) = box29512_12_gram33_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x6074604370826082768164816381867187618740714063b761a5a1657082a67261727681a7408740734071402130a084a2832183708264727681428032808740834081408320 box29512_12_gram33_run0_eq (box29512_12_gram33_run32_eq)

def box29512_12_gram33 : Tree 12 := .close 35 0x6074604370826082768164816381867187618740714063b761a5a1657082a67261727681a7408740734071402130a084a2832183708264727681428032808740834081408320
private theorem box29512_12_gram33_checked : box29512_12_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram33_run (by decide +kernel)

def box29512_12_gram31 : Tree 12 := .split 15 0x87a4a740a340a084a03161a5a685a184a132814081302130a28332808340 0 8 (175227187599351) box29512_12_gram32 box29512_12_gram33
private theorem box29512_12_gram31_checked : box29512_12_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram31_run box29512_12_gram31_left_eq box29512_12_gram31_right_eq box29512_12_gram32_checked box29512_12_gram33_checked

private def box29512_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram30_right.bind (run row29512Orientation.signs 21 0x6187874064a561a5a68587a485a3a740a34085a4a08454a354a1a041a184a1322130a283328083408140))).map Grid.toRows)
private def box29512_12_gram34_run0 : Option (Grid 12) := box29512_12_gram34_run0Rows.map Grid.ofRows
private theorem box29512_12_gram34_run0_eq : (box29512_12_gram30_right.bind (run row29512Orientation.signs 21 0x6187874064a561a5a68587a485a3a740a34085a4a08454a354a1a041a184a1322130a283328083408140)) = box29512_12_gram34_run0 := by decide +kernel

private theorem box29512_12_gram34_run : box29512_12_gram30_right.bind (run row29512Orientation.signs 21 0x6187874064a561a5a68587a485a3a740a34085a4a08454a354a1a041a184a1322130a283328083408140) = box29512_12_gram34_run0 :=
  box29512_12_gram34_run0_eq

private def box29512_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram34_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box29512_12_gram34_left : Option (Grid 12) := box29512_12_gram34_leftRows.map Grid.ofRows
private theorem box29512_12_gram34_left_eq : splitChild? row29512Orientation.signs box29512_12_gram34_run0 0 0 0 8 (175227187599351) false = box29512_12_gram34_left := by decide +kernel

private def box29512_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram34_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box29512_12_gram34_right : Option (Grid 12) := box29512_12_gram34_rightRows.map Grid.ofRows
private theorem box29512_12_gram34_right_eq : splitChild? row29512Orientation.signs box29512_12_gram34_run0 0 0 0 8 (175227187599351) true = box29512_12_gram34_right := by decide +kernel

private def box29512_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram34_left.bind (run row29512Orientation.signs 29 0x706460a2708276816481608186718761a65161a5a165a672a651a740a1406185a2846184a084608485a3a2836472768164814280874083408140))).map Grid.toRows)
private def box29512_12_gram35_run0 : Option (Grid 12) := box29512_12_gram35_run0Rows.map Grid.ofRows
private theorem box29512_12_gram35_run0_eq : (box29512_12_gram34_left.bind (run row29512Orientation.signs 29 0x706460a2708276816481608186718761a65161a5a165a672a651a740a1406185a2846184a084608485a3a2836472768164814280874083408140)) = box29512_12_gram35_run0 := by decide +kernel

private theorem box29512_12_gram35_run : box29512_12_gram34_left.bind (run row29512Orientation.signs 29 0x706460a2708276816481608186718761a65161a5a165a672a651a740a1406185a2846184a084608485a3a2836472768164814280874083408140) = box29512_12_gram35_run0 :=
  box29512_12_gram35_run0_eq

def box29512_12_gram35 : Tree 12 := .close 29 0x706460a2708276816481608186718761a65161a5a165a672a651a740a1406185a2846184a084608485a3a2836472768164814280874083408140
private theorem box29512_12_gram35_checked : box29512_12_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram35_run (by decide +kernel)

private def box29512_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram34_right.bind (run row29512Orientation.signs 8 0x61a57082874070828740a340a140a084))).map Grid.toRows)
private def box29512_12_gram36_run0 : Option (Grid 12) := box29512_12_gram36_run0Rows.map Grid.ofRows
private theorem box29512_12_gram36_run0_eq : (box29512_12_gram34_right.bind (run row29512Orientation.signs 8 0x61a57082874070828740a340a140a084)) = box29512_12_gram36_run0 := by decide +kernel

private theorem box29512_12_gram36_run : box29512_12_gram34_right.bind (run row29512Orientation.signs 8 0x61a57082874070828740a340a140a084) = box29512_12_gram36_run0 :=
  box29512_12_gram36_run0_eq

private def box29512_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram36_run0 0 0 4 8 (-123276930345430) false).map Grid.toRows)
private def box29512_12_gram36_left : Option (Grid 12) := box29512_12_gram36_leftRows.map Grid.ofRows
private theorem box29512_12_gram36_left_eq : splitChild? row29512Orientation.signs box29512_12_gram36_run0 0 0 4 8 (-123276930345430) false = box29512_12_gram36_left := by decide +kernel

private def box29512_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram36_run0 0 0 4 8 (-123276930345430) true).map Grid.toRows)
private def box29512_12_gram36_right : Option (Grid 12) := box29512_12_gram36_rightRows.map Grid.ofRows
private theorem box29512_12_gram36_right_eq : splitChild? row29512Orientation.signs box29512_12_gram36_run0 0 0 4 8 (-123276930345430) true = box29512_12_gram36_right := by decide +kernel

private def box29512_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram36_left.bind (run row29512Orientation.signs 15 0xa165a672a740a1846184a084a28370826472768164814280874083408140))).map Grid.toRows)
private def box29512_12_gram37_run0 : Option (Grid 12) := box29512_12_gram37_run0Rows.map Grid.ofRows
private theorem box29512_12_gram37_run0_eq : (box29512_12_gram36_left.bind (run row29512Orientation.signs 15 0xa165a672a740a1846184a084a28370826472768164814280874083408140)) = box29512_12_gram37_run0 := by decide +kernel

private theorem box29512_12_gram37_run : box29512_12_gram36_left.bind (run row29512Orientation.signs 15 0xa165a672a740a1846184a084a28370826472768164814280874083408140) = box29512_12_gram37_run0 :=
  box29512_12_gram37_run0_eq

def box29512_12_gram37 : Tree 12 := .close 15 0xa165a672a740a1846184a084a28370826472768164814280874083408140
private theorem box29512_12_gram37_checked : box29512_12_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram37_run (by decide +kernel)

private def box29512_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram36_right.bind (run row29512Orientation.signs 27 0x817661a5a1657684a6726481a651a7408740714061a5a685a684a284a1846184a08485a3a28370826472768164814280874083408140))).map Grid.toRows)
private def box29512_12_gram38_run0 : Option (Grid 12) := box29512_12_gram38_run0Rows.map Grid.ofRows
private theorem box29512_12_gram38_run0_eq : (box29512_12_gram36_right.bind (run row29512Orientation.signs 27 0x817661a5a1657684a6726481a651a7408740714061a5a685a684a284a1846184a08485a3a28370826472768164814280874083408140)) = box29512_12_gram38_run0 := by decide +kernel

private theorem box29512_12_gram38_run : box29512_12_gram36_right.bind (run row29512Orientation.signs 27 0x817661a5a1657684a6726481a651a7408740714061a5a685a684a284a1846184a08485a3a28370826472768164814280874083408140) = box29512_12_gram38_run0 :=
  box29512_12_gram38_run0_eq

def box29512_12_gram38 : Tree 12 := .close 27 0x817661a5a1657684a6726481a651a7408740714061a5a685a684a284a1846184a08485a3a28370826472768164814280874083408140
private theorem box29512_12_gram38_checked : box29512_12_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram38_run (by decide +kernel)

def box29512_12_gram36 : Tree 12 := .split 8 0x61a57082874070828740a340a140a084 4 8 (-123276930345430) box29512_12_gram37 box29512_12_gram38
private theorem box29512_12_gram36_checked : box29512_12_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram36_run box29512_12_gram36_left_eq box29512_12_gram36_right_eq box29512_12_gram37_checked box29512_12_gram38_checked

def box29512_12_gram34 : Tree 12 := .split 21 0x6187874064a561a5a68587a485a3a740a34085a4a08454a354a1a041a184a1322130a283328083408140 0 8 (175227187599351) box29512_12_gram35 box29512_12_gram36
private theorem box29512_12_gram34_checked : box29512_12_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram34_run box29512_12_gram34_left_eq box29512_12_gram34_right_eq box29512_12_gram35_checked box29512_12_gram36_checked

def box29512_12_gram30 : Tree 12 := .split 2 0x81308340 4 8 (-128964504984311) box29512_12_gram31 box29512_12_gram34
private theorem box29512_12_gram30_checked : box29512_12_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram30_run box29512_12_gram30_left_eq box29512_12_gram30_right_eq box29512_12_gram31_checked box29512_12_gram34_checked

private def box29512_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320))).map Grid.toRows)
private def box29512_12_gram39_run0 : Option (Grid 12) := box29512_12_gram39_run0Rows.map Grid.ofRows
private theorem box29512_12_gram39_run0_eq : (box29512_12_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320)) = box29512_12_gram39_run0 := by decide +kernel

private theorem box29512_12_gram39_run : box29512_12_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320) = box29512_12_gram39_run0 :=
  box29512_12_gram39_run0_eq

private def box29512_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram39_run0 0 0 4 8 (-128964504984311) false).map Grid.toRows)
private def box29512_12_gram39_left : Option (Grid 12) := box29512_12_gram39_leftRows.map Grid.ofRows
private theorem box29512_12_gram39_left_eq : splitChild? row29512Orientation.signs box29512_12_gram39_run0 0 0 4 8 (-128964504984311) false = box29512_12_gram39_left := by decide +kernel

private def box29512_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram39_run0 0 0 4 8 (-128964504984311) true).map Grid.toRows)
private def box29512_12_gram39_right : Option (Grid 12) := box29512_12_gram39_rightRows.map Grid.ofRows
private theorem box29512_12_gram39_right_eq : splitChild? row29512Orientation.signs box29512_12_gram39_run0 0 0 4 8 (-128964504984311) true = box29512_12_gram39_right := by decide +kernel

private def box29512_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram39_left.bind (run row29512Orientation.signs 32 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a740834081407140213032106185819485a3218370828032879183408140943091302130321061a5a184a0849084b874218381438532a132803294813280874083408140))).map Grid.toRows)
private def box29512_12_gram40_run0 : Option (Grid 12) := box29512_12_gram40_run0Rows.map Grid.ofRows
private theorem box29512_12_gram40_run0_eq : (box29512_12_gram39_left.bind (run row29512Orientation.signs 32 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a740834081407140213032106185819485a3218370828032879183408140943091302130321061a5a184a0849084b874218381438532a132803294813280874083408140)) = box29512_12_gram40_run0 := by decide +kernel

private def box29512_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram40_run0.bind (run row29512Orientation.signs 32 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a7408340))).map Grid.toRows)
private def box29512_12_gram40_run32 : Option (Grid 12) := box29512_12_gram40_run32Rows.map Grid.ofRows
private theorem box29512_12_gram40_run32_eq : (box29512_12_gram40_run0.bind (run row29512Orientation.signs 32 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a7408340)) = box29512_12_gram40_run32 := by decide +kernel

private def box29512_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram40_run32.bind (run row29512Orientation.signs 16 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210))).map Grid.toRows)
private def box29512_12_gram40_run64 : Option (Grid 12) := box29512_12_gram40_run64Rows.map Grid.ofRows
private theorem box29512_12_gram40_run64_eq : (box29512_12_gram40_run32.bind (run row29512Orientation.signs 16 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210)) = box29512_12_gram40_run64 := by decide +kernel

private theorem box29512_12_gram40_run : box29512_12_gram39_left.bind (run row29512Orientation.signs 80 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a740834081407140213032106185819485a3218370828032879183408140943091302130321061a5a184a0849084b874218381438532a132803294813280874083408140) = box29512_12_gram40_run64 :=
  run_from_eq row29512Orientation.signs 32 48 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a740834081407140213032106185819485a3218370828032879183408140943091302130321061a5a184a0849084b874218381438532a132803294813280874083408140 box29512_12_gram40_run0_eq (run_from_eq row29512Orientation.signs 32 16 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a7408340 box29512_12_gram40_run32_eq (box29512_12_gram40_run64_eq))

def box29512_12_gram40 : Tree 12 := .close 80 0x71b6b18661a5a165a184b183a67261728132b891b381b8718140813021303210b1866185b165a784837485a3b583a283218386726172803276815381b8718721834073408140714021303210b1866185708286726172803276818721a740834081407140213032106185819485a3218370828032879183408140943091302130321061a5a184a0849084b874218381438532a132803294813280874083408140
private theorem box29512_12_gram40_checked : box29512_12_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram40_run (by decide +kernel)

private theorem box29512_12_gram41_run : box29512_12_gram39_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram39_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram39_right

private def box29512_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram39_right 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram41_left : Option (Grid 12) := box29512_12_gram41_leftRows.map Grid.ofRows
private theorem box29512_12_gram41_left_eq : splitChild? row29512Orientation.signs box29512_12_gram39_right 0 0 0 8 (197469429152210) false = box29512_12_gram41_left := by decide +kernel

private def box29512_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram39_right 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram41_right : Option (Grid 12) := box29512_12_gram41_rightRows.map Grid.ofRows
private theorem box29512_12_gram41_right_eq : splitChild? row29512Orientation.signs box29512_12_gram39_right 0 0 0 8 (197469429152210) true = box29512_12_gram41_right := by decide +kernel

private def box29512_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram41_left.bind (run row29512Orientation.signs 32 0x7082867276818740714070828740708287407082874070828721714070828721714070828721714085a370828721874061a5a68587a4a740a140a084a0412130a184a2838532a1323280834081408130))).map Grid.toRows)
private def box29512_12_gram42_run0 : Option (Grid 12) := box29512_12_gram42_run0Rows.map Grid.ofRows
private theorem box29512_12_gram42_run0_eq : (box29512_12_gram41_left.bind (run row29512Orientation.signs 32 0x7082867276818740714070828740708287407082874070828721714070828721714070828721714085a370828721874061a5a68587a4a740a140a084a0412130a184a2838532a1323280834081408130)) = box29512_12_gram42_run0 := by decide +kernel

private def box29512_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram42_run0.bind (run row29512Orientation.signs 8 0x70828672768187407140708287407082))).map Grid.toRows)
private def box29512_12_gram42_run32 : Option (Grid 12) := box29512_12_gram42_run32Rows.map Grid.ofRows
private theorem box29512_12_gram42_run32_eq : (box29512_12_gram42_run0.bind (run row29512Orientation.signs 8 0x70828672768187407140708287407082)) = box29512_12_gram42_run32 := by decide +kernel

private theorem box29512_12_gram42_run : box29512_12_gram41_left.bind (run row29512Orientation.signs 40 0x7082867276818740714070828740708287407082874070828721714070828721714070828721714085a370828721874061a5a68587a4a740a140a084a0412130a184a2838532a1323280834081408130) = box29512_12_gram42_run32 :=
  run_from_eq row29512Orientation.signs 32 8 0x7082867276818740714070828740708287407082874070828721714070828721714070828721714085a370828721874061a5a68587a4a740a140a084a0412130a184a2838532a1323280834081408130 box29512_12_gram42_run0_eq (box29512_12_gram42_run32_eq)

private def box29512_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram42_run32 0 0 4 8 (-123276930345430) false).map Grid.toRows)
private def box29512_12_gram42_left : Option (Grid 12) := box29512_12_gram42_leftRows.map Grid.ofRows
private theorem box29512_12_gram42_left_eq : splitChild? row29512Orientation.signs box29512_12_gram42_run32 0 0 4 8 (-123276930345430) false = box29512_12_gram42_left := by decide +kernel

private def box29512_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram42_run32 0 0 4 8 (-123276930345430) true).map Grid.toRows)
private def box29512_12_gram42_right : Option (Grid 12) := box29512_12_gram42_rightRows.map Grid.ofRows
private theorem box29512_12_gram42_right_eq : splitChild? row29512Orientation.signs box29512_12_gram42_run32 0 0 4 8 (-123276930345430) true = box29512_12_gram42_right := by decide +kernel

private def box29512_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram42_left.bind (run row29512Orientation.signs 32 0x607470826082648186716071876187217621602171402130321061a5a685a1657082a67261728721a7407140213032106487a184a084a283218370828721874083408140))).map Grid.toRows)
private def box29512_12_gram43_run0 : Option (Grid 12) := box29512_12_gram43_run0Rows.map Grid.ofRows
private theorem box29512_12_gram43_run0_eq : (box29512_12_gram42_left.bind (run row29512Orientation.signs 32 0x607470826082648186716071876187217621602171402130321061a5a685a1657082a67261728721a7407140213032106487a184a084a283218370828721874083408140)) = box29512_12_gram43_run0 := by decide +kernel

private def box29512_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram43_run0.bind (run row29512Orientation.signs 2 0x60747082))).map Grid.toRows)
private def box29512_12_gram43_run32 : Option (Grid 12) := box29512_12_gram43_run32Rows.map Grid.ofRows
private theorem box29512_12_gram43_run32_eq : (box29512_12_gram43_run0.bind (run row29512Orientation.signs 2 0x60747082)) = box29512_12_gram43_run32 := by decide +kernel

private theorem box29512_12_gram43_run : box29512_12_gram42_left.bind (run row29512Orientation.signs 34 0x607470826082648186716071876187217621602171402130321061a5a685a1657082a67261728721a7407140213032106487a184a084a283218370828721874083408140) = box29512_12_gram43_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x607470826082648186716071876187217621602171402130321061a5a685a1657082a67261728721a7407140213032106487a184a084a283218370828721874083408140 box29512_12_gram43_run0_eq (box29512_12_gram43_run32_eq)

def box29512_12_gram43 : Tree 12 := .close 34 0x607470826082648186716071876187217621602171402130321061a5a685a1657082a67261728721a7407140213032106487a184a084a283218370828721874083408140
private theorem box29512_12_gram43_checked : box29512_12_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram43_run (by decide +kernel)

private def box29512_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram42_right.bind (run row29512Orientation.signs 32 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481a65187407140648761a5a68585a37082a67286726172768164815381a7408740a340714061a5a685a284a184a08485a321837082867276815381428087408140))).map Grid.toRows)
private def box29512_12_gram44_run0 : Option (Grid 12) := box29512_12_gram44_run0Rows.map Grid.ofRows
private theorem box29512_12_gram44_run0_eq : (box29512_12_gram42_right.bind (run row29512Orientation.signs 32 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481a65187407140648761a5a68585a37082a67286726172768164815381a7408740a340714061a5a685a284a184a08485a321837082867276815381428087408140)) = box29512_12_gram44_run0 := by decide +kernel

private def box29512_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram44_run0.bind (run row29512Orientation.signs 24 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481))).map Grid.toRows)
private def box29512_12_gram44_run32 : Option (Grid 12) := box29512_12_gram44_run32Rows.map Grid.ofRows
private theorem box29512_12_gram44_run32_eq : (box29512_12_gram44_run0.bind (run row29512Orientation.signs 24 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481)) = box29512_12_gram44_run32 := by decide +kernel

private theorem box29512_12_gram44_run : box29512_12_gram42_right.bind (run row29512Orientation.signs 56 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481a65187407140648761a5a68585a37082a67286726172768164815381a7408740a340714061a5a685a284a184a08485a321837082867276815381428087408140) = box29512_12_gram44_run32 :=
  run_from_eq row29512Orientation.signs 32 24 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481a65187407140648761a5a68585a37082a67286726172768164815381a7408740a340714061a5a685a284a184a08485a321837082867276815381428087408140 box29512_12_gram44_run0_eq (box29512_12_gram44_run32_eq)

def box29512_12_gram44 : Tree 12 := .close 56 0x82108176217661a5a165a684768461848672768164818761a65187407140648761a5a684768461847082867276816481a65187407140648761a5a68585a37082a67286726172768164815381a7408740a340714061a5a685a284a184a08485a321837082867276815381428087408140
private theorem box29512_12_gram44_checked : box29512_12_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram44_run (by decide +kernel)

def box29512_12_gram42 : Tree 12 := .split 40 0x7082867276818740714070828740708287407082874070828721714070828721714070828721714085a370828721874061a5a68587a4a740a140a084a0412130a184a2838532a1323280834081408130 4 8 (-123276930345430) box29512_12_gram43 box29512_12_gram44
private theorem box29512_12_gram42_checked : box29512_12_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram42_run box29512_12_gram42_left_eq box29512_12_gram42_right_eq box29512_12_gram43_checked box29512_12_gram44_checked

private def box29512_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram41_right.bind (run row29512Orientation.signs 2 0x30848320))).map Grid.toRows)
private def box29512_12_gram45_run0 : Option (Grid 12) := box29512_12_gram45_run0Rows.map Grid.ofRows
private theorem box29512_12_gram45_run0_eq : (box29512_12_gram41_right.bind (run row29512Orientation.signs 2 0x30848320)) = box29512_12_gram45_run0 := by decide +kernel

private theorem box29512_12_gram45_run : box29512_12_gram41_right.bind (run row29512Orientation.signs 2 0x30848320) = box29512_12_gram45_run0 :=
  box29512_12_gram45_run0_eq

def box29512_12_gram45 : Tree 12 := .close 2 0x30848320
private theorem box29512_12_gram45_checked : box29512_12_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram45_run (by decide +kernel)

def box29512_12_gram41 : Tree 12 := .split 0 0x0 0 8 (197469429152210) box29512_12_gram42 box29512_12_gram45
private theorem box29512_12_gram41_checked : box29512_12_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram41_run box29512_12_gram41_left_eq box29512_12_gram41_right_eq box29512_12_gram42_checked box29512_12_gram45_checked

def box29512_12_gram39 : Tree 12 := .split 5 0x2130a283328083408320 4 8 (-128964504984311) box29512_12_gram40 box29512_12_gram41
private theorem box29512_12_gram39_checked : box29512_12_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram39_run box29512_12_gram39_left_eq box29512_12_gram39_right_eq box29512_12_gram40_checked box29512_12_gram41_checked

def box29512_12_gram29 : Tree 12 := .split 1 0xa284 0 8 (186348308375781) box29512_12_gram30 box29512_12_gram39
private theorem box29512_12_gram29_checked : box29512_12_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram29_run box29512_12_gram29_left_eq box29512_12_gram29_right_eq box29512_12_gram30_checked box29512_12_gram39_checked

def box29512_12_gram21 : Tree 12 := .split 0 0x0 4 8 (-140339654262072) box29512_12_gram22 box29512_12_gram29
private theorem box29512_12_gram21_checked : box29512_12_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram21_run box29512_12_gram21_left_eq box29512_12_gram21_right_eq box29512_12_gram22_checked box29512_12_gram29_checked

def box29512_12_gram11 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box29512_12_gram12 box29512_12_gram21
private theorem box29512_12_gram11_checked : box29512_12_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram11_run box29512_12_gram11_left_eq box29512_12_gram11_right_eq box29512_12_gram12_checked box29512_12_gram21_checked

def box29512_12_gram9 : Tree 12 := .split 0 0x0 4 8 (-163089952817595) box29512_12_gram10 box29512_12_gram11
private theorem box29512_12_gram9_checked : box29512_12_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram9_run box29512_12_gram9_left_eq box29512_12_gram9_right_eq box29512_12_gram10_checked box29512_12_gram11_checked

def box29512_12_gram1 : Tree 12 := .split 0 0x0 0 8 (119621583717204) box29512_12_gram2 box29512_12_gram9
theorem box29512_12_gram1_checked : box29512_12_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram1_run box29512_12_gram1_left_eq box29512_12_gram1_right_eq box29512_12_gram2_checked box29512_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
