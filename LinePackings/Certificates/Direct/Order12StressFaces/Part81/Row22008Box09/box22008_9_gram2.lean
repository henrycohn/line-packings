module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.Bounds

/-! # Gram checks for row 22008 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram1_left.bind (run row22008Orientation.signs 1 0x7120))).map Grid.toRows)
private def box22008_9_gram2_run0 : Option (Grid 12) := box22008_9_gram2_run0Rows.map Grid.ofRows
private theorem box22008_9_gram2_run0_eq : (box22008_9_gram1_left.bind (run row22008Orientation.signs 1 0x7120)) = box22008_9_gram2_run0 := by decide +kernel

private theorem box22008_9_gram2_run : box22008_9_gram1_left.bind (run row22008Orientation.signs 1 0x7120) = box22008_9_gram2_run0 :=
  box22008_9_gram2_run0_eq

private def box22008_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram2_run0 0 0 1 11 (70230444435166) false).map Grid.toRows)
private def box22008_9_gram2_left : Option (Grid 12) := box22008_9_gram2_leftRows.map Grid.ofRows
private theorem box22008_9_gram2_left_eq : splitChild? row22008Orientation.signs box22008_9_gram2_run0 0 0 1 11 (70230444435166) false = box22008_9_gram2_left := by decide +kernel

private def box22008_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram2_run0 0 0 1 11 (70230444435166) true).map Grid.toRows)
private def box22008_9_gram2_right : Option (Grid 12) := box22008_9_gram2_rightRows.map Grid.ofRows
private theorem box22008_9_gram2_right_eq : splitChild? row22008Orientation.signs box22008_9_gram2_run0 0 0 1 11 (70230444435166) true = box22008_9_gram2_right := by decide +kernel

private theorem box22008_9_gram3_run : box22008_9_gram2_left.bind (run row22008Orientation.signs 0 0x0) = box22008_9_gram2_left :=
  run_from_zero row22008Orientation.signs 0 box22008_9_gram2_left

private def box22008_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram2_left 0 0 3 11 (-169750631066612) false).map Grid.toRows)
private def box22008_9_gram3_left : Option (Grid 12) := box22008_9_gram3_leftRows.map Grid.ofRows
private theorem box22008_9_gram3_left_eq : splitChild? row22008Orientation.signs box22008_9_gram2_left 0 0 3 11 (-169750631066612) false = box22008_9_gram3_left := by decide +kernel

private def box22008_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram2_left 0 0 3 11 (-169750631066612) true).map Grid.toRows)
private def box22008_9_gram3_right : Option (Grid 12) := box22008_9_gram3_rightRows.map Grid.ofRows
private theorem box22008_9_gram3_right_eq : splitChild? row22008Orientation.signs box22008_9_gram2_left 0 0 3 11 (-169750631066612) true = box22008_9_gram3_right := by decide +kernel

private def box22008_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram3_left.bind (run row22008Orientation.signs 6 0xb05353212130321021b3b253))).map Grid.toRows)
private def box22008_9_gram4_run0 : Option (Grid 12) := box22008_9_gram4_run0Rows.map Grid.ofRows
private theorem box22008_9_gram4_run0_eq : (box22008_9_gram3_left.bind (run row22008Orientation.signs 6 0xb05353212130321021b3b253)) = box22008_9_gram4_run0 := by decide +kernel

private theorem box22008_9_gram4_run : box22008_9_gram3_left.bind (run row22008Orientation.signs 6 0xb05353212130321021b3b253) = box22008_9_gram4_run0 :=
  box22008_9_gram4_run0_eq

def box22008_9_gram4 : Tree 12 := .close 6 0xb05353212130321021b3b253
private theorem box22008_9_gram4_checked : box22008_9_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram4_run (by decide +kernel)

private def box22008_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram3_right.bind (run row22008Orientation.signs 2 0xa5b3a3b8))).map Grid.toRows)
private def box22008_9_gram5_run0 : Option (Grid 12) := box22008_9_gram5_run0Rows.map Grid.ofRows
private theorem box22008_9_gram5_run0_eq : (box22008_9_gram3_right.bind (run row22008Orientation.signs 2 0xa5b3a3b8)) = box22008_9_gram5_run0 := by decide +kernel

private theorem box22008_9_gram5_run : box22008_9_gram3_right.bind (run row22008Orientation.signs 2 0xa5b3a3b8) = box22008_9_gram5_run0 :=
  box22008_9_gram5_run0_eq

private def box22008_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram5_run0 0 0 1 11 (47863207420132) false).map Grid.toRows)
private def box22008_9_gram5_left : Option (Grid 12) := box22008_9_gram5_leftRows.map Grid.ofRows
private theorem box22008_9_gram5_left_eq : splitChild? row22008Orientation.signs box22008_9_gram5_run0 0 0 1 11 (47863207420132) false = box22008_9_gram5_left := by decide +kernel

private def box22008_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram5_run0 0 0 1 11 (47863207420132) true).map Grid.toRows)
private def box22008_9_gram5_right : Option (Grid 12) := box22008_9_gram5_rightRows.map Grid.ofRows
private theorem box22008_9_gram5_right_eq : splitChild? row22008Orientation.signs box22008_9_gram5_run0 0 0 1 11 (47863207420132) true = box22008_9_gram5_right := by decide +kernel

private def box22008_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram5_left.bind (run row22008Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box22008_9_gram6_run0 : Option (Grid 12) := box22008_9_gram6_run0Rows.map Grid.ofRows
private theorem box22008_9_gram6_run0_eq : (box22008_9_gram5_left.bind (run row22008Orientation.signs 1 0xa1b5)) = box22008_9_gram6_run0 := by decide +kernel

private theorem box22008_9_gram6_run : box22008_9_gram5_left.bind (run row22008Orientation.signs 1 0xa1b5) = box22008_9_gram6_run0 :=
  box22008_9_gram6_run0_eq

private def box22008_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram6_run0 0 0 3 11 (-150515389589065) false).map Grid.toRows)
private def box22008_9_gram6_left : Option (Grid 12) := box22008_9_gram6_leftRows.map Grid.ofRows
private theorem box22008_9_gram6_left_eq : splitChild? row22008Orientation.signs box22008_9_gram6_run0 0 0 3 11 (-150515389589065) false = box22008_9_gram6_left := by decide +kernel

private def box22008_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram6_run0 0 0 3 11 (-150515389589065) true).map Grid.toRows)
private def box22008_9_gram6_right : Option (Grid 12) := box22008_9_gram6_rightRows.map Grid.ofRows
private theorem box22008_9_gram6_right_eq : splitChild? row22008Orientation.signs box22008_9_gram6_run0 0 0 3 11 (-150515389589065) true = box22008_9_gram6_right := by decide +kernel

private def box22008_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram6_left.bind (run row22008Orientation.signs 9 0xa9b8a09898a39183a3b843b898b3a0b3b083))).map Grid.toRows)
private def box22008_9_gram7_run0 : Option (Grid 12) := box22008_9_gram7_run0Rows.map Grid.ofRows
private theorem box22008_9_gram7_run0_eq : (box22008_9_gram6_left.bind (run row22008Orientation.signs 9 0xa9b8a09898a39183a3b843b898b3a0b3b083)) = box22008_9_gram7_run0 := by decide +kernel

private theorem box22008_9_gram7_run : box22008_9_gram6_left.bind (run row22008Orientation.signs 9 0xa9b8a09898a39183a3b843b898b3a0b3b083) = box22008_9_gram7_run0 :=
  box22008_9_gram7_run0_eq

private def box22008_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram7_run0 0 0 1 11 (36679588912615) false).map Grid.toRows)
private def box22008_9_gram7_left : Option (Grid 12) := box22008_9_gram7_leftRows.map Grid.ofRows
private theorem box22008_9_gram7_left_eq : splitChild? row22008Orientation.signs box22008_9_gram7_run0 0 0 1 11 (36679588912615) false = box22008_9_gram7_left := by decide +kernel

private def box22008_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram7_run0 0 0 1 11 (36679588912615) true).map Grid.toRows)
private def box22008_9_gram7_right : Option (Grid 12) := box22008_9_gram7_rightRows.map Grid.ofRows
private theorem box22008_9_gram7_right_eq : splitChild? row22008Orientation.signs box22008_9_gram7_run0 0 0 1 11 (36679588912615) true = box22008_9_gram7_right := by decide +kernel

private def box22008_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram7_left.bind (run row22008Orientation.signs 20 0xba41b490946090a3b083a083b05240b1b4a1b2518031502121303210a1b8a1b581b5215353b1b031))).map Grid.toRows)
private def box22008_9_gram8_run0 : Option (Grid 12) := box22008_9_gram8_run0Rows.map Grid.ofRows
private theorem box22008_9_gram8_run0_eq : (box22008_9_gram7_left.bind (run row22008Orientation.signs 20 0xba41b490946090a3b083a083b05240b1b4a1b2518031502121303210a1b8a1b581b5215353b1b031)) = box22008_9_gram8_run0 := by decide +kernel

private theorem box22008_9_gram8_run : box22008_9_gram7_left.bind (run row22008Orientation.signs 20 0xba41b490946090a3b083a083b05240b1b4a1b2518031502121303210a1b8a1b581b5215353b1b031) = box22008_9_gram8_run0 :=
  box22008_9_gram8_run0_eq

def box22008_9_gram8 : Tree 12 := .close 20 0xba41b490946090a3b083a083b05240b1b4a1b2518031502121303210a1b8a1b581b5215353b1b031
private theorem box22008_9_gram8_checked : box22008_9_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram8_run (by decide +kernel)

private def box22008_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram7_right.bind (run row22008Orientation.signs 32 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a2532153a24343a2a0b1a051405121303210a1b8a1b48193a25321535432a5b1b4a15031432121303210a1b8a2b591b3b083215354b153b180b1b251b031))).map Grid.toRows)
private def box22008_9_gram9_run0 : Option (Grid 12) := box22008_9_gram9_run0Rows.map Grid.ofRows
private theorem box22008_9_gram9_run0_eq : (box22008_9_gram7_right.bind (run row22008Orientation.signs 32 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a2532153a24343a2a0b1a051405121303210a1b8a1b48193a25321535432a5b1b4a15031432121303210a1b8a2b591b3b083215354b153b180b1b251b031)) = box22008_9_gram9_run0 := by decide +kernel

private def box22008_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram9_run0.bind (run row22008Orientation.signs 13 0x91a4a194a16494a343a2432161b094a0b690a690946021303210))).map Grid.toRows)
private def box22008_9_gram9_run32 : Option (Grid 12) := box22008_9_gram9_run32Rows.map Grid.ofRows
private theorem box22008_9_gram9_run32_eq : (box22008_9_gram9_run0.bind (run row22008Orientation.signs 13 0x91a4a194a16494a343a2432161b094a0b690a690946021303210)) = box22008_9_gram9_run32 := by decide +kernel

private theorem box22008_9_gram9_run : box22008_9_gram7_right.bind (run row22008Orientation.signs 45 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a2532153a24343a2a0b1a051405121303210a1b8a1b48193a25321535432a5b1b4a15031432121303210a1b8a2b591b3b083215354b153b180b1b251b031) = box22008_9_gram9_run32 :=
  run_from_eq row22008Orientation.signs 32 13 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a2532153a24343a2a0b1a051405121303210a1b8a1b48193a25321535432a5b1b4a15031432121303210a1b8a2b591b3b083215354b153b180b1b251b031 box22008_9_gram9_run0_eq (box22008_9_gram9_run32_eq)

def box22008_9_gram9 : Tree 12 := .close 45 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a2532153a24343a2a0b1a051405121303210a1b8a1b48193a25321535432a5b1b4a15031432121303210a1b8a2b591b3b083215354b153b180b1b251b031
private theorem box22008_9_gram9_checked : box22008_9_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram9_run (by decide +kernel)

def box22008_9_gram7 : Tree 12 := .split 9 0xa9b8a09898a39183a3b843b898b3a0b3b083 1 11 (36679588912615) box22008_9_gram8 box22008_9_gram9
private theorem box22008_9_gram7_checked : box22008_9_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram7_run box22008_9_gram7_left_eq box22008_9_gram7_right_eq box22008_9_gram8_checked box22008_9_gram9_checked

private def box22008_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_9_gram10_run0 : Option (Grid 12) := box22008_9_gram10_run0Rows.map Grid.ofRows
private theorem box22008_9_gram10_run0_eq : (box22008_9_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_9_gram10_run0 := by decide +kernel

private theorem box22008_9_gram10_run : box22008_9_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_9_gram10_run0 :=
  box22008_9_gram10_run0_eq

private def box22008_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram10_run0 0 0 1 11 (36679588912615) false).map Grid.toRows)
private def box22008_9_gram10_left : Option (Grid 12) := box22008_9_gram10_leftRows.map Grid.ofRows
private theorem box22008_9_gram10_left_eq : splitChild? row22008Orientation.signs box22008_9_gram10_run0 0 0 1 11 (36679588912615) false = box22008_9_gram10_left := by decide +kernel

private def box22008_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram10_run0 0 0 1 11 (36679588912615) true).map Grid.toRows)
private def box22008_9_gram10_right : Option (Grid 12) := box22008_9_gram10_rightRows.map Grid.ofRows
private theorem box22008_9_gram10_right_eq : splitChild? row22008Orientation.signs box22008_9_gram10_run0 0 0 1 11 (36679588912615) true = box22008_9_gram10_right := by decide +kernel

private def box22008_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram10_left.bind (run row22008Orientation.signs 13 0xa960a64090a3a083a0b140b1b4a1b0818031a1b881b581b3b031))).map Grid.toRows)
private def box22008_9_gram11_run0 : Option (Grid 12) := box22008_9_gram11_run0Rows.map Grid.ofRows
private theorem box22008_9_gram11_run0_eq : (box22008_9_gram10_left.bind (run row22008Orientation.signs 13 0xa960a64090a3a083a0b140b1b4a1b0818031a1b881b581b3b031)) = box22008_9_gram11_run0 := by decide +kernel

private theorem box22008_9_gram11_run : box22008_9_gram10_left.bind (run row22008Orientation.signs 13 0xa960a64090a3a083a0b140b1b4a1b0818031a1b881b581b3b031) = box22008_9_gram11_run0 :=
  box22008_9_gram11_run0_eq

def box22008_9_gram11 : Tree 12 := .close 13 0xa960a64090a3a083a0b140b1b4a1b0818031a1b881b581b3b031
private theorem box22008_9_gram11_checked : box22008_9_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram11_run (by decide +kernel)

private def box22008_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram10_right.bind (run row22008Orientation.signs 4 0xa1b4a5b1b4a1a1b8))).map Grid.toRows)
private def box22008_9_gram12_run0 : Option (Grid 12) := box22008_9_gram12_run0Rows.map Grid.ofRows
private theorem box22008_9_gram12_run0_eq : (box22008_9_gram10_right.bind (run row22008Orientation.signs 4 0xa1b4a5b1b4a1a1b8)) = box22008_9_gram12_run0 := by decide +kernel

private theorem box22008_9_gram12_run : box22008_9_gram10_right.bind (run row22008Orientation.signs 4 0xa1b4a5b1b4a1a1b8) = box22008_9_gram12_run0 :=
  box22008_9_gram12_run0_eq

private def box22008_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram12_run0 0 0 3 11 (-140897768850291) false).map Grid.toRows)
private def box22008_9_gram12_left : Option (Grid 12) := box22008_9_gram12_leftRows.map Grid.ofRows
private theorem box22008_9_gram12_left_eq : splitChild? row22008Orientation.signs box22008_9_gram12_run0 0 0 3 11 (-140897768850291) false = box22008_9_gram12_left := by decide +kernel

private def box22008_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram12_run0 0 0 3 11 (-140897768850291) true).map Grid.toRows)
private def box22008_9_gram12_right : Option (Grid 12) := box22008_9_gram12_rightRows.map Grid.ofRows
private theorem box22008_9_gram12_right_eq : splitChild? row22008Orientation.signs box22008_9_gram12_run0 0 0 3 11 (-140897768850291) true = box22008_9_gram12_right := by decide +kernel

private def box22008_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram12_left.bind (run row22008Orientation.signs 30 0xa1b440b1b4a1a1b4b4a1a64161b0b6909083a1b861a4a9b3a0b380b38193637280b1b031a69073b9a9b8a3b898b391b3a0b3b083908380b1a051b031))).map Grid.toRows)
private def box22008_9_gram13_run0 : Option (Grid 12) := box22008_9_gram13_run0Rows.map Grid.ofRows
private theorem box22008_9_gram13_run0_eq : (box22008_9_gram12_left.bind (run row22008Orientation.signs 30 0xa1b440b1b4a1a1b4b4a1a64161b0b6909083a1b861a4a9b3a0b380b38193637280b1b031a69073b9a9b8a3b898b391b3a0b3b083908380b1a051b031)) = box22008_9_gram13_run0 := by decide +kernel

private theorem box22008_9_gram13_run : box22008_9_gram12_left.bind (run row22008Orientation.signs 30 0xa1b440b1b4a1a1b4b4a1a64161b0b6909083a1b861a4a9b3a0b380b38193637280b1b031a69073b9a9b8a3b898b391b3a0b3b083908380b1a051b031) = box22008_9_gram13_run0 :=
  box22008_9_gram13_run0_eq

private def box22008_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram13_run0 0 0 1 11 (42271398166373) false).map Grid.toRows)
private def box22008_9_gram13_left : Option (Grid 12) := box22008_9_gram13_leftRows.map Grid.ofRows
private theorem box22008_9_gram13_left_eq : splitChild? row22008Orientation.signs box22008_9_gram13_run0 0 0 1 11 (42271398166373) false = box22008_9_gram13_left := by decide +kernel

private def box22008_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram13_run0 0 0 1 11 (42271398166373) true).map Grid.toRows)
private def box22008_9_gram13_right : Option (Grid 12) := box22008_9_gram13_rightRows.map Grid.ofRows
private theorem box22008_9_gram13_right_eq : splitChild? row22008Orientation.signs box22008_9_gram13_run0 0 0 1 11 (42271398166373) true = box22008_9_gram13_right := by decide +kernel

private def box22008_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram13_left.bind (run row22008Orientation.signs 10 0x90a4a064a0b390a3a0b140b1b4a1b031a6909460))).map Grid.toRows)
private def box22008_9_gram14_run0 : Option (Grid 12) := box22008_9_gram14_run0Rows.map Grid.ofRows
private theorem box22008_9_gram14_run0_eq : (box22008_9_gram13_left.bind (run row22008Orientation.signs 10 0x90a4a064a0b390a3a0b140b1b4a1b031a6909460)) = box22008_9_gram14_run0 := by decide +kernel

private theorem box22008_9_gram14_run : box22008_9_gram13_left.bind (run row22008Orientation.signs 10 0x90a4a064a0b390a3a0b140b1b4a1b031a6909460) = box22008_9_gram14_run0 :=
  box22008_9_gram14_run0_eq

def box22008_9_gram14 : Tree 12 := .close 10 0x90a4a064a0b390a3a0b140b1b4a1b031a6909460
private theorem box22008_9_gram14_checked : box22008_9_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram14_run (by decide +kernel)

private def box22008_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram13_right.bind (run row22008Orientation.signs 17 0xa064a69340b1b4a063a0a690b490a640a094a0b390a3a0b140b1b4a1b03194a09460))).map Grid.toRows)
private def box22008_9_gram15_run0 : Option (Grid 12) := box22008_9_gram15_run0Rows.map Grid.ofRows
private theorem box22008_9_gram15_run0_eq : (box22008_9_gram13_right.bind (run row22008Orientation.signs 17 0xa064a69340b1b4a063a0a690b490a640a094a0b390a3a0b140b1b4a1b03194a09460)) = box22008_9_gram15_run0 := by decide +kernel

private theorem box22008_9_gram15_run : box22008_9_gram13_right.bind (run row22008Orientation.signs 17 0xa064a69340b1b4a063a0a690b490a640a094a0b390a3a0b140b1b4a1b03194a09460) = box22008_9_gram15_run0 :=
  box22008_9_gram15_run0_eq

def box22008_9_gram15 : Tree 12 := .close 17 0xa064a69340b1b4a063a0a690b490a640a094a0b390a3a0b140b1b4a1b03194a09460
private theorem box22008_9_gram15_checked : box22008_9_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram15_run (by decide +kernel)

def box22008_9_gram13 : Tree 12 := .split 30 0xa1b440b1b4a1a1b4b4a1a64161b0b6909083a1b861a4a9b3a0b380b38193637280b1b031a69073b9a9b8a3b898b391b3a0b3b083908380b1a051b031 1 11 (42271398166373) box22008_9_gram14 box22008_9_gram15
private theorem box22008_9_gram13_checked : box22008_9_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram13_run box22008_9_gram13_left_eq box22008_9_gram13_right_eq box22008_9_gram14_checked box22008_9_gram15_checked

private def box22008_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram12_right.bind (run row22008Orientation.signs 20 0x90a4a064a0b340b1a64161b0b4a094a0b690a6909460a9b8a3b898b3a1b3a0b390a3a0b1a051b031))).map Grid.toRows)
private def box22008_9_gram16_run0 : Option (Grid 12) := box22008_9_gram16_run0Rows.map Grid.ofRows
private theorem box22008_9_gram16_run0_eq : (box22008_9_gram12_right.bind (run row22008Orientation.signs 20 0x90a4a064a0b340b1a64161b0b4a094a0b690a6909460a9b8a3b898b3a1b3a0b390a3a0b1a051b031)) = box22008_9_gram16_run0 := by decide +kernel

private theorem box22008_9_gram16_run : box22008_9_gram12_right.bind (run row22008Orientation.signs 20 0x90a4a064a0b340b1a64161b0b4a094a0b690a6909460a9b8a3b898b3a1b3a0b390a3a0b1a051b031) = box22008_9_gram16_run0 :=
  box22008_9_gram16_run0_eq

def box22008_9_gram16 : Tree 12 := .close 20 0x90a4a064a0b340b1a64161b0b4a094a0b690a6909460a9b8a3b898b3a1b3a0b390a3a0b1a051b031
private theorem box22008_9_gram16_checked : box22008_9_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram16_run (by decide +kernel)

def box22008_9_gram12 : Tree 12 := .split 4 0xa1b4a5b1b4a1a1b8 3 11 (-140897768850291) box22008_9_gram13 box22008_9_gram16
private theorem box22008_9_gram12_checked : box22008_9_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram12_run box22008_9_gram12_left_eq box22008_9_gram12_right_eq box22008_9_gram13_checked box22008_9_gram16_checked

def box22008_9_gram10 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (36679588912615) box22008_9_gram11 box22008_9_gram12
private theorem box22008_9_gram10_checked : box22008_9_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram10_run box22008_9_gram10_left_eq box22008_9_gram10_right_eq box22008_9_gram11_checked box22008_9_gram12_checked

def box22008_9_gram6 : Tree 12 := .split 1 0xa1b5 3 11 (-150515389589065) box22008_9_gram7 box22008_9_gram10
private theorem box22008_9_gram6_checked : box22008_9_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram6_run box22008_9_gram6_left_eq box22008_9_gram6_right_eq box22008_9_gram7_checked box22008_9_gram10_checked

private def box22008_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251))).map Grid.toRows)
private def box22008_9_gram17_run0 : Option (Grid 12) := box22008_9_gram17_run0Rows.map Grid.ofRows
private theorem box22008_9_gram17_run0_eq : (box22008_9_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251)) = box22008_9_gram17_run0 := by decide +kernel

private theorem box22008_9_gram17_run : box22008_9_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251) = box22008_9_gram17_run0 :=
  box22008_9_gram17_run0_eq

private def box22008_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram17_run0 0 0 3 11 (-150515389589065) false).map Grid.toRows)
private def box22008_9_gram17_left : Option (Grid 12) := box22008_9_gram17_leftRows.map Grid.ofRows
private theorem box22008_9_gram17_left_eq : splitChild? row22008Orientation.signs box22008_9_gram17_run0 0 0 3 11 (-150515389589065) false = box22008_9_gram17_left := by decide +kernel

private def box22008_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram17_run0 0 0 3 11 (-150515389589065) true).map Grid.toRows)
private def box22008_9_gram17_right : Option (Grid 12) := box22008_9_gram17_rightRows.map Grid.ofRows
private theorem box22008_9_gram17_right_eq : splitChild? row22008Orientation.signs box22008_9_gram17_run0 0 0 3 11 (-150515389589065) true = box22008_9_gram17_right := by decide +kernel

private def box22008_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram17_left.bind (run row22008Orientation.signs 32 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b4906190946021303210a9b8a1b8a0b398a390a39183b083a08340515431503154214321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031))).map Grid.toRows)
private def box22008_9_gram18_run0 : Option (Grid 12) := box22008_9_gram18_run0Rows.map Grid.ofRows
private theorem box22008_9_gram18_run0_eq : (box22008_9_gram17_left.bind (run row22008Orientation.signs 32 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b4906190946021303210a9b8a1b8a0b398a390a39183b083a08340515431503154214321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031)) = box22008_9_gram18_run0 := by decide +kernel

private def box22008_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram18_run0.bind (run row22008Orientation.signs 12 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b490))).map Grid.toRows)
private def box22008_9_gram18_run32 : Option (Grid 12) := box22008_9_gram18_run32Rows.map Grid.ofRows
private theorem box22008_9_gram18_run32_eq : (box22008_9_gram18_run0.bind (run row22008Orientation.signs 12 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b490)) = box22008_9_gram18_run32 := by decide +kernel

private theorem box22008_9_gram18_run : box22008_9_gram17_left.bind (run row22008Orientation.signs 44 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b4906190946021303210a9b8a1b8a0b398a390a39183b083a08340515431503154214321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031) = box22008_9_gram18_run32 :=
  run_from_eq row22008Orientation.signs 32 12 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b4906190946021303210a9b8a1b8a0b398a390a39183b083a08340515431503154214321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031 box22008_9_gram18_run0_eq (box22008_9_gram18_run32_eq)

def box22008_9_gram18 : Tree 12 := .close 44 0x91a891a4a194a16494a343b14321a6b0b4a094a0b690b4906190946021303210a9b8a1b8a0b398a390a39183b083a08340515431503154214321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031
private theorem box22008_9_gram18_checked : box22008_9_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram18_run (by decide +kernel)

private def box22008_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram17_right.bind (run row22008Orientation.signs 4 0x98a3a3b898b3b083))).map Grid.toRows)
private def box22008_9_gram19_run0 : Option (Grid 12) := box22008_9_gram19_run0Rows.map Grid.ofRows
private theorem box22008_9_gram19_run0_eq : (box22008_9_gram17_right.bind (run row22008Orientation.signs 4 0x98a3a3b898b3b083)) = box22008_9_gram19_run0 := by decide +kernel

private theorem box22008_9_gram19_run : box22008_9_gram17_right.bind (run row22008Orientation.signs 4 0x98a3a3b898b3b083) = box22008_9_gram19_run0 :=
  box22008_9_gram19_run0_eq

private def box22008_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram19_run0 0 0 1 11 (59046825927649) false).map Grid.toRows)
private def box22008_9_gram19_left : Option (Grid 12) := box22008_9_gram19_leftRows.map Grid.ofRows
private theorem box22008_9_gram19_left_eq : splitChild? row22008Orientation.signs box22008_9_gram19_run0 0 0 1 11 (59046825927649) false = box22008_9_gram19_left := by decide +kernel

private def box22008_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram19_run0 0 0 1 11 (59046825927649) true).map Grid.toRows)
private def box22008_9_gram19_right : Option (Grid 12) := box22008_9_gram19_rightRows.map Grid.ofRows
private theorem box22008_9_gram19_right_eq : splitChild? row22008Orientation.signs box22008_9_gram19_run0 0 0 1 11 (59046825927649) true = box22008_9_gram19_right := by decide +kernel

private def box22008_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram19_left.bind (run row22008Orientation.signs 5 0xb4a1a1b8b08380b1b031))).map Grid.toRows)
private def box22008_9_gram20_run0 : Option (Grid 12) := box22008_9_gram20_run0Rows.map Grid.ofRows
private theorem box22008_9_gram20_run0_eq : (box22008_9_gram19_left.bind (run row22008Orientation.signs 5 0xb4a1a1b8b08380b1b031)) = box22008_9_gram20_run0 := by decide +kernel

private theorem box22008_9_gram20_run : box22008_9_gram19_left.bind (run row22008Orientation.signs 5 0xb4a1a1b8b08380b1b031) = box22008_9_gram20_run0 :=
  box22008_9_gram20_run0_eq

private def box22008_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram20_run0 0 0 3 11 (-140897768850291) false).map Grid.toRows)
private def box22008_9_gram20_left : Option (Grid 12) := box22008_9_gram20_leftRows.map Grid.ofRows
private theorem box22008_9_gram20_left_eq : splitChild? row22008Orientation.signs box22008_9_gram20_run0 0 0 3 11 (-140897768850291) false = box22008_9_gram20_left := by decide +kernel

private def box22008_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram20_run0 0 0 3 11 (-140897768850291) true).map Grid.toRows)
private def box22008_9_gram20_right : Option (Grid 12) := box22008_9_gram20_rightRows.map Grid.ofRows
private theorem box22008_9_gram20_right_eq : splitChild? row22008Orientation.signs box22008_9_gram20_run0 0 0 3 11 (-140897768850291) true = box22008_9_gram20_right := by decide +kernel

private def box22008_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram20_left.bind (run row22008Orientation.signs 28 0xa16461b0b690a690a640a1b8a094a9b3a0b390a38193a08340b1b4a094a09460a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031))).map Grid.toRows)
private def box22008_9_gram21_run0 : Option (Grid 12) := box22008_9_gram21_run0Rows.map Grid.ofRows
private theorem box22008_9_gram21_run0_eq : (box22008_9_gram20_left.bind (run row22008Orientation.signs 28 0xa16461b0b690a690a640a1b8a094a9b3a0b390a38193a08340b1b4a094a09460a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031)) = box22008_9_gram21_run0 := by decide +kernel

private theorem box22008_9_gram21_run : box22008_9_gram20_left.bind (run row22008Orientation.signs 28 0xa16461b0b690a690a640a1b8a094a9b3a0b390a38193a08340b1b4a094a09460a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031) = box22008_9_gram21_run0 :=
  box22008_9_gram21_run0_eq

def box22008_9_gram21 : Tree 12 := .close 28 0xa16461b0b690a690a640a1b8a094a9b3a0b390a38193a08340b1b4a094a09460a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031
private theorem box22008_9_gram21_checked : box22008_9_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram21_run (by decide +kernel)

private def box22008_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram20_right.bind (run row22008Orientation.signs 13 0xb08380b1b083a0918091a19381939183a083a9b8a3b898b391b3))).map Grid.toRows)
private def box22008_9_gram22_run0 : Option (Grid 12) := box22008_9_gram22_run0Rows.map Grid.ofRows
private theorem box22008_9_gram22_run0_eq : (box22008_9_gram20_right.bind (run row22008Orientation.signs 13 0xb08380b1b083a0918091a19381939183a083a9b8a3b898b391b3)) = box22008_9_gram22_run0 := by decide +kernel

private theorem box22008_9_gram22_run : box22008_9_gram20_right.bind (run row22008Orientation.signs 13 0xb08380b1b083a0918091a19381939183a083a9b8a3b898b391b3) = box22008_9_gram22_run0 :=
  box22008_9_gram22_run0_eq

private def box22008_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram22_run0 0 0 1 11 (53455016673890) false).map Grid.toRows)
private def box22008_9_gram22_left : Option (Grid 12) := box22008_9_gram22_leftRows.map Grid.ofRows
private theorem box22008_9_gram22_left_eq : splitChild? row22008Orientation.signs box22008_9_gram22_run0 0 0 1 11 (53455016673890) false = box22008_9_gram22_left := by decide +kernel

private def box22008_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram22_run0 0 0 1 11 (53455016673890) true).map Grid.toRows)
private def box22008_9_gram22_right : Option (Grid 12) := box22008_9_gram22_rightRows.map Grid.ofRows
private theorem box22008_9_gram22_right_eq : splitChild? row22008Orientation.signs box22008_9_gram22_run0 0 0 1 11 (53455016673890) true = box22008_9_gram22_right := by decide +kernel

private def box22008_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram22_left.bind (run row22008Orientation.signs 8 0xa16461b0b690a690a1b390a3a0b1b031))).map Grid.toRows)
private def box22008_9_gram23_run0 : Option (Grid 12) := box22008_9_gram23_run0Rows.map Grid.ofRows
private theorem box22008_9_gram23_run0_eq : (box22008_9_gram22_left.bind (run row22008Orientation.signs 8 0xa16461b0b690a690a1b390a3a0b1b031)) = box22008_9_gram23_run0 := by decide +kernel

private theorem box22008_9_gram23_run : box22008_9_gram22_left.bind (run row22008Orientation.signs 8 0xa16461b0b690a690a1b390a3a0b1b031) = box22008_9_gram23_run0 :=
  box22008_9_gram23_run0_eq

def box22008_9_gram23 : Tree 12 := .close 8 0xa16461b0b690a690a1b390a3a0b1b031
private theorem box22008_9_gram23_checked : box22008_9_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram23_run (by decide +kernel)

private def box22008_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram22_right.bind (run row22008Orientation.signs 21 0xa9419460a1b891a4a194a16440b161b0b4a094a0b690a690946091b3a0b3a083908380b140b1b4a1b031))).map Grid.toRows)
private def box22008_9_gram24_run0 : Option (Grid 12) := box22008_9_gram24_run0Rows.map Grid.ofRows
private theorem box22008_9_gram24_run0_eq : (box22008_9_gram22_right.bind (run row22008Orientation.signs 21 0xa9419460a1b891a4a194a16440b161b0b4a094a0b690a690946091b3a0b3a083908380b140b1b4a1b031)) = box22008_9_gram24_run0 := by decide +kernel

private theorem box22008_9_gram24_run : box22008_9_gram22_right.bind (run row22008Orientation.signs 21 0xa9419460a1b891a4a194a16440b161b0b4a094a0b690a690946091b3a0b3a083908380b140b1b4a1b031) = box22008_9_gram24_run0 :=
  box22008_9_gram24_run0_eq

def box22008_9_gram24 : Tree 12 := .close 21 0xa9419460a1b891a4a194a16440b161b0b4a094a0b690a690946091b3a0b3a083908380b140b1b4a1b031
private theorem box22008_9_gram24_checked : box22008_9_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram24_run (by decide +kernel)

def box22008_9_gram22 : Tree 12 := .split 13 0xb08380b1b083a0918091a19381939183a083a9b8a3b898b391b3 1 11 (53455016673890) box22008_9_gram23 box22008_9_gram24
private theorem box22008_9_gram22_checked : box22008_9_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram22_run box22008_9_gram22_left_eq box22008_9_gram22_right_eq box22008_9_gram23_checked box22008_9_gram24_checked

def box22008_9_gram20 : Tree 12 := .split 5 0xb4a1a1b8b08380b1b031 3 11 (-140897768850291) box22008_9_gram21 box22008_9_gram22
private theorem box22008_9_gram20_checked : box22008_9_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram20_run box22008_9_gram20_left_eq box22008_9_gram20_right_eq box22008_9_gram21_checked box22008_9_gram22_checked

private def box22008_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram19_right.bind (run row22008Orientation.signs 6 0x9460908380b3b08380b1b031))).map Grid.toRows)
private def box22008_9_gram25_run0 : Option (Grid 12) := box22008_9_gram25_run0Rows.map Grid.ofRows
private theorem box22008_9_gram25_run0_eq : (box22008_9_gram19_right.bind (run row22008Orientation.signs 6 0x9460908380b3b08380b1b031)) = box22008_9_gram25_run0 := by decide +kernel

private theorem box22008_9_gram25_run : box22008_9_gram19_right.bind (run row22008Orientation.signs 6 0x9460908380b3b08380b1b031) = box22008_9_gram25_run0 :=
  box22008_9_gram25_run0_eq

private def box22008_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram25_run0 0 0 3 11 (-140897768850291) false).map Grid.toRows)
private def box22008_9_gram25_left : Option (Grid 12) := box22008_9_gram25_leftRows.map Grid.ofRows
private theorem box22008_9_gram25_left_eq : splitChild? row22008Orientation.signs box22008_9_gram25_run0 0 0 3 11 (-140897768850291) false = box22008_9_gram25_left := by decide +kernel

private def box22008_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram25_run0 0 0 3 11 (-140897768850291) true).map Grid.toRows)
private def box22008_9_gram25_right : Option (Grid 12) := box22008_9_gram25_rightRows.map Grid.ofRows
private theorem box22008_9_gram25_right_eq : splitChild? row22008Orientation.signs box22008_9_gram25_run0 0 0 3 11 (-140897768850291) true = box22008_9_gram25_right := by decide +kernel

private def box22008_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram25_left.bind (run row22008Orientation.signs 26 0x906494a390a3a04343b140b14321b4a094a0b490946021303210a9b8a3b843b8a09898b3a0b3b083a0839083215353b180b1b031))).map Grid.toRows)
private def box22008_9_gram26_run0 : Option (Grid 12) := box22008_9_gram26_run0Rows.map Grid.ofRows
private theorem box22008_9_gram26_run0_eq : (box22008_9_gram25_left.bind (run row22008Orientation.signs 26 0x906494a390a3a04343b140b14321b4a094a0b490946021303210a9b8a3b843b8a09898b3a0b3b083a0839083215353b180b1b031)) = box22008_9_gram26_run0 := by decide +kernel

private theorem box22008_9_gram26_run : box22008_9_gram25_left.bind (run row22008Orientation.signs 26 0x906494a390a3a04343b140b14321b4a094a0b490946021303210a9b8a3b843b8a09898b3a0b3b083a0839083215353b180b1b031) = box22008_9_gram26_run0 :=
  box22008_9_gram26_run0_eq

def box22008_9_gram26 : Tree 12 := .close 26 0x906494a390a3a04343b140b14321b4a094a0b490946021303210a9b8a3b843b8a09898b3a0b3b083a0839083215353b180b1b031
private theorem box22008_9_gram26_checked : box22008_9_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram26_run (by decide +kernel)

private def box22008_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram25_right.bind (run row22008Orientation.signs 24 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a094a0b381939183a0839083a9b8a3b898b391b380b3))).map Grid.toRows)
private def box22008_9_gram27_run0 : Option (Grid 12) := box22008_9_gram27_run0Rows.map Grid.ofRows
private theorem box22008_9_gram27_run0_eq : (box22008_9_gram25_right.bind (run row22008Orientation.signs 24 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a094a0b381939183a0839083a9b8a3b898b391b380b3)) = box22008_9_gram27_run0 := by decide +kernel

private theorem box22008_9_gram27_run : box22008_9_gram25_right.bind (run row22008Orientation.signs 24 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a094a0b381939183a0839083a9b8a3b898b391b380b3) = box22008_9_gram27_run0 :=
  box22008_9_gram27_run0_eq

def box22008_9_gram27 : Tree 12 := .close 24 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a094a0b381939183a0839083a9b8a3b898b391b380b3
private theorem box22008_9_gram27_checked : box22008_9_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram27_run (by decide +kernel)

def box22008_9_gram25 : Tree 12 := .split 6 0x9460908380b3b08380b1b031 3 11 (-140897768850291) box22008_9_gram26 box22008_9_gram27
private theorem box22008_9_gram25_checked : box22008_9_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram25_run box22008_9_gram25_left_eq box22008_9_gram25_right_eq box22008_9_gram26_checked box22008_9_gram27_checked

def box22008_9_gram19 : Tree 12 := .split 4 0x98a3a3b898b3b083 1 11 (59046825927649) box22008_9_gram20 box22008_9_gram25
private theorem box22008_9_gram19_checked : box22008_9_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram19_run box22008_9_gram19_left_eq box22008_9_gram19_right_eq box22008_9_gram20_checked box22008_9_gram25_checked

def box22008_9_gram17 : Tree 12 := .split 2 0xa2b5b251 3 11 (-150515389589065) box22008_9_gram18 box22008_9_gram19
private theorem box22008_9_gram17_checked : box22008_9_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram17_run box22008_9_gram17_left_eq box22008_9_gram17_right_eq box22008_9_gram18_checked box22008_9_gram19_checked

def box22008_9_gram5 : Tree 12 := .split 2 0xa5b3a3b8 1 11 (47863207420132) box22008_9_gram6 box22008_9_gram17
private theorem box22008_9_gram5_checked : box22008_9_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram5_run box22008_9_gram5_left_eq box22008_9_gram5_right_eq box22008_9_gram6_checked box22008_9_gram17_checked

def box22008_9_gram3 : Tree 12 := .split 0 0x0 3 11 (-169750631066612) box22008_9_gram4 box22008_9_gram5
private theorem box22008_9_gram3_checked : box22008_9_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram3_run box22008_9_gram3_left_eq box22008_9_gram3_right_eq box22008_9_gram4_checked box22008_9_gram5_checked

private def box22008_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram2_right.bind (run row22008Orientation.signs 1 0x71b5))).map Grid.toRows)
private def box22008_9_gram28_run0 : Option (Grid 12) := box22008_9_gram28_run0Rows.map Grid.ofRows
private theorem box22008_9_gram28_run0_eq : (box22008_9_gram2_right.bind (run row22008Orientation.signs 1 0x71b5)) = box22008_9_gram28_run0 := by decide +kernel

private theorem box22008_9_gram28_run : box22008_9_gram2_right.bind (run row22008Orientation.signs 1 0x71b5) = box22008_9_gram28_run0 :=
  box22008_9_gram28_run0_eq

private def box22008_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram28_run0 0 0 3 11 (-160204100009730) false).map Grid.toRows)
private def box22008_9_gram28_left : Option (Grid 12) := box22008_9_gram28_leftRows.map Grid.ofRows
private theorem box22008_9_gram28_left_eq : splitChild? row22008Orientation.signs box22008_9_gram28_run0 0 0 3 11 (-160204100009730) false = box22008_9_gram28_left := by decide +kernel

private def box22008_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram28_run0 0 0 3 11 (-160204100009730) true).map Grid.toRows)
private def box22008_9_gram28_right : Option (Grid 12) := box22008_9_gram28_rightRows.map Grid.ofRows
private theorem box22008_9_gram28_right_eq : splitChild? row22008Orientation.signs box22008_9_gram28_run0 0 0 3 11 (-160204100009730) true = box22008_9_gram28_right := by decide +kernel

private def box22008_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram28_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_9_gram29_run0 : Option (Grid 12) := box22008_9_gram29_run0Rows.map Grid.ofRows
private theorem box22008_9_gram29_run0_eq : (box22008_9_gram28_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_9_gram29_run0 := by decide +kernel

private theorem box22008_9_gram29_run : box22008_9_gram28_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_9_gram29_run0 :=
  box22008_9_gram29_run0_eq

def box22008_9_gram29 : Tree 12 := .close 1 0xb031
private theorem box22008_9_gram29_checked : box22008_9_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram29_run (by decide +kernel)

private def box22008_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram28_right.bind (run row22008Orientation.signs 32 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b490946021303210b27671b3a7839083215373b153b1869180914091b031b69061909460b183918390838091b031a9b898a3b1938193a2839183b08373b9a3b898b391b3))).map Grid.toRows)
private def box22008_9_gram30_run0 : Option (Grid 12) := box22008_9_gram30_run0Rows.map Grid.ofRows
private theorem box22008_9_gram30_run0_eq : (box22008_9_gram28_right.bind (run row22008Orientation.signs 32 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b490946021303210b27671b3a7839083215373b153b1869180914091b031b69061909460b183918390838091b031a9b898a3b1938193a2839183b08373b9a3b898b391b3)) = box22008_9_gram30_run0 := by decide +kernel

private def box22008_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram30_run0.bind (run row22008Orientation.signs 32 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b4909460))).map Grid.toRows)
private def box22008_9_gram30_run32 : Option (Grid 12) := box22008_9_gram30_run32Rows.map Grid.ofRows
private theorem box22008_9_gram30_run32_eq : (box22008_9_gram30_run0.bind (run row22008Orientation.signs 32 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b4909460)) = box22008_9_gram30_run32 := by decide +kernel

private def box22008_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram30_run32.bind (run row22008Orientation.signs 32 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b4314321946021303210))).map Grid.toRows)
private def box22008_9_gram30_run64 : Option (Grid 12) := box22008_9_gram30_run64Rows.map Grid.ofRows
private theorem box22008_9_gram30_run64_eq : (box22008_9_gram30_run32.bind (run row22008Orientation.signs 32 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b4314321946021303210)) = box22008_9_gram30_run64 := by decide +kernel

private def box22008_9_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram30_run64.bind (run row22008Orientation.signs 19 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130))).map Grid.toRows)
private def box22008_9_gram30_run96 : Option (Grid 12) := box22008_9_gram30_run96Rows.map Grid.ofRows
private theorem box22008_9_gram30_run96_eq : (box22008_9_gram30_run64.bind (run row22008Orientation.signs 19 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130)) = box22008_9_gram30_run96 := by decide +kernel

private theorem box22008_9_gram30_run : box22008_9_gram28_right.bind (run row22008Orientation.signs 115 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b490946021303210b27671b3a7839083215373b153b1869180914091b031b69061909460b183918390838091b031a9b898a3b1938193a2839183b08373b9a3b898b391b3) = box22008_9_gram30_run96 :=
  run_from_eq row22008Orientation.signs 32 83 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b490946021303210b27671b3a7839083215373b153b1869180914091b031b69061909460b183918390838091b031a9b898a3b1938193a2839183b08373b9a3b898b391b3 box22008_9_gram30_run0_eq (run_from_eq row22008Orientation.signs 32 51 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b4909460 box22008_9_gram30_run32_eq (run_from_eq row22008Orientation.signs 32 19 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b4314321946021303210 box22008_9_gram30_run64_eq (box22008_9_gram30_run96_eq)))

def box22008_9_gram30 : Tree 12 := .close 115 0x846286428432428182412130321084bab4a821964276618492a382a3a243b431432186402130321084bab4a8219674864276618492a3a273749194818671b431403143212130321084ba43b8b4a821967486618492a3a273a2538671b431432194602130321084bab4a86184b43143212130321084bab4a8b43143212130321084bab4a8867521b340916581b43143212130321084bab276a5b321b3439161b0b690b490946021303210b27671b3a7839083215373b153b1869180914091b031b69061909460b183918390838091b031a9b898a3b1938193a2839183b08373b9a3b898b391b3
private theorem box22008_9_gram30_checked : box22008_9_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram30_run (by decide +kernel)

def box22008_9_gram28 : Tree 12 := .split 1 0x71b5 3 11 (-160204100009730) box22008_9_gram29 box22008_9_gram30
private theorem box22008_9_gram28_checked : box22008_9_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram28_run box22008_9_gram28_left_eq box22008_9_gram28_right_eq box22008_9_gram29_checked box22008_9_gram30_checked

def box22008_9_gram2 : Tree 12 := .split 1 0x7120 1 11 (70230444435166) box22008_9_gram3 box22008_9_gram28
theorem box22008_9_gram2_checked : box22008_9_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram2_run box22008_9_gram2_left_eq box22008_9_gram2_right_eq box22008_9_gram3_checked box22008_9_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
