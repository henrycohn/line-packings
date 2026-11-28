module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds

/-! # Gram checks for row 12263 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_13_gram1_run : box12263_13_gram0_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram0_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram0_left

private def box12263_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram0_left 0 0 8 11 (-118321138968951) false).map Grid.toRows)
private def box12263_13_gram1_left : Option (Grid 12) := box12263_13_gram1_leftRows.map Grid.ofRows
private theorem box12263_13_gram1_left_eq : splitChild? row12263Orientation.signs box12263_13_gram0_left 0 0 8 11 (-118321138968951) false = box12263_13_gram1_left := by decide +kernel

private def box12263_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram0_left 0 0 8 11 (-118321138968951) true).map Grid.toRows)
private def box12263_13_gram1_right : Option (Grid 12) := box12263_13_gram1_rightRows.map Grid.ofRows
private theorem box12263_13_gram1_right_eq : splitChild? row12263Orientation.signs box12263_13_gram0_left 0 0 8 11 (-118321138968951) true = box12263_13_gram1_right := by decide +kernel

private theorem box12263_13_gram2_run : box12263_13_gram1_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram1_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram1_left

private def box12263_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram1_left 0 0 6 8 (-163640562402262) false).map Grid.toRows)
private def box12263_13_gram2_left : Option (Grid 12) := box12263_13_gram2_leftRows.map Grid.ofRows
private theorem box12263_13_gram2_left_eq : splitChild? row12263Orientation.signs box12263_13_gram1_left 0 0 6 8 (-163640562402262) false = box12263_13_gram2_left := by decide +kernel

private def box12263_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram1_left 0 0 6 8 (-163640562402262) true).map Grid.toRows)
private def box12263_13_gram2_right : Option (Grid 12) := box12263_13_gram2_rightRows.map Grid.ofRows
private theorem box12263_13_gram2_right_eq : splitChild? row12263Orientation.signs box12263_13_gram1_left 0 0 6 8 (-163640562402262) true = box12263_13_gram2_right := by decide +kernel

private def box12263_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram2_left.bind (run row12263Orientation.signs 5 0x71949184817384978796))).map Grid.toRows)
private def box12263_13_gram3_run0 : Option (Grid 12) := box12263_13_gram3_run0Rows.map Grid.ofRows
private theorem box12263_13_gram3_run0_eq : (box12263_13_gram2_left.bind (run row12263Orientation.signs 5 0x71949184817384978796)) = box12263_13_gram3_run0 := by decide +kernel

private theorem box12263_13_gram3_run : box12263_13_gram2_left.bind (run row12263Orientation.signs 5 0x71949184817384978796) = box12263_13_gram3_run0 :=
  box12263_13_gram3_run0_eq

def box12263_13_gram3 : Tree 12 := .close 5 0x71949184817384978796
private theorem box12263_13_gram3_checked : box12263_13_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram3_run (by decide +kernel)

private def box12263_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram2_right.bind (run row12263Orientation.signs 1 0x8296))).map Grid.toRows)
private def box12263_13_gram4_run0 : Option (Grid 12) := box12263_13_gram4_run0Rows.map Grid.ofRows
private theorem box12263_13_gram4_run0_eq : (box12263_13_gram2_right.bind (run row12263Orientation.signs 1 0x8296)) = box12263_13_gram4_run0 := by decide +kernel

private theorem box12263_13_gram4_run : box12263_13_gram2_right.bind (run row12263Orientation.signs 1 0x8296) = box12263_13_gram4_run0 :=
  box12263_13_gram4_run0_eq

private def box12263_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram4_run0 0 0 8 11 (-163640562402262) false).map Grid.toRows)
private def box12263_13_gram4_left : Option (Grid 12) := box12263_13_gram4_leftRows.map Grid.ofRows
private theorem box12263_13_gram4_left_eq : splitChild? row12263Orientation.signs box12263_13_gram4_run0 0 0 8 11 (-163640562402262) false = box12263_13_gram4_left := by decide +kernel

private def box12263_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram4_run0 0 0 8 11 (-163640562402262) true).map Grid.toRows)
private def box12263_13_gram4_right : Option (Grid 12) := box12263_13_gram4_rightRows.map Grid.ofRows
private theorem box12263_13_gram4_right_eq : splitChild? row12263Orientation.signs box12263_13_gram4_run0 0 0 8 11 (-163640562402262) true = box12263_13_gram4_right := by decide +kernel

private def box12263_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram4_left.bind (run row12263Orientation.signs 13 0xa2b672b67296928682b5b28563b7638787b682b6b38682b5b285))).map Grid.toRows)
private def box12263_13_gram5_run0 : Option (Grid 12) := box12263_13_gram5_run0Rows.map Grid.ofRows
private theorem box12263_13_gram5_run0_eq : (box12263_13_gram4_left.bind (run row12263Orientation.signs 13 0xa2b672b67296928682b5b28563b7638787b682b6b38682b5b285)) = box12263_13_gram5_run0 := by decide +kernel

private theorem box12263_13_gram5_run : box12263_13_gram4_left.bind (run row12263Orientation.signs 13 0xa2b672b67296928682b5b28563b7638787b682b6b38682b5b285) = box12263_13_gram5_run0 :=
  box12263_13_gram5_run0_eq

private def box12263_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram5_run0 0 0 6 8 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram5_left : Option (Grid 12) := box12263_13_gram5_leftRows.map Grid.ofRows
private theorem box12263_13_gram5_left_eq : splitChild? row12263Orientation.signs box12263_13_gram5_run0 0 0 6 8 (-140980850685607) false = box12263_13_gram5_left := by decide +kernel

private def box12263_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram5_run0 0 0 6 8 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram5_right : Option (Grid 12) := box12263_13_gram5_rightRows.map Grid.ofRows
private theorem box12263_13_gram5_right_eq : splitChild? row12263Orientation.signs box12263_13_gram5_run0 0 0 6 8 (-140980850685607) true = box12263_13_gram5_right := by decide +kernel

private def box12263_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram5_left.bind (run row12263Orientation.signs 18 0x21a7219772b6b28591a4a1947194a1838173a9829172213032a8a8b687b682b69286a863))).map Grid.toRows)
private def box12263_13_gram6_run0 : Option (Grid 12) := box12263_13_gram6_run0Rows.map Grid.ofRows
private theorem box12263_13_gram6_run0_eq : (box12263_13_gram5_left.bind (run row12263Orientation.signs 18 0x21a7219772b6b28591a4a1947194a1838173a9829172213032a8a8b687b682b69286a863)) = box12263_13_gram6_run0 := by decide +kernel

private theorem box12263_13_gram6_run : box12263_13_gram5_left.bind (run row12263Orientation.signs 18 0x21a7219772b6b28591a4a1947194a1838173a9829172213032a8a8b687b682b69286a863) = box12263_13_gram6_run0 :=
  box12263_13_gram6_run0_eq

def box12263_13_gram6 : Tree 12 := .close 18 0x21a7219772b6b28591a4a1947194a1838173a9829172213032a8a8b687b682b69286a863
private theorem box12263_13_gram6_checked : box12263_13_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram6_run (by decide +kernel)

private def box12263_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram5_right.bind (run row12263Orientation.signs 11 0x91749172974171949172217070317194708391729286))).map Grid.toRows)
private def box12263_13_gram7_run0 : Option (Grid 12) := box12263_13_gram7_run0Rows.map Grid.ofRows
private theorem box12263_13_gram7_run0_eq : (box12263_13_gram5_right.bind (run row12263Orientation.signs 11 0x91749172974171949172217070317194708391729286)) = box12263_13_gram7_run0 := by decide +kernel

private theorem box12263_13_gram7_run : box12263_13_gram5_right.bind (run row12263Orientation.signs 11 0x91749172974171949172217070317194708391729286) = box12263_13_gram7_run0 :=
  box12263_13_gram7_run0_eq

def box12263_13_gram7 : Tree 12 := .close 11 0x91749172974171949172217070317194708391729286
private theorem box12263_13_gram7_checked : box12263_13_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram7_run (by decide +kernel)

def box12263_13_gram5 : Tree 12 := .split 13 0xa2b672b67296928682b5b28563b7638787b682b6b38682b5b285 6 8 (-140980850685607) box12263_13_gram6 box12263_13_gram7
private theorem box12263_13_gram5_checked : box12263_13_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram5_run box12263_13_gram5_left_eq box12263_13_gram5_right_eq box12263_13_gram6_checked box12263_13_gram7_checked

private def box12263_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram4_right.bind (run row12263Orientation.signs 2 0x817387b6))).map Grid.toRows)
private def box12263_13_gram8_run0 : Option (Grid 12) := box12263_13_gram8_run0Rows.map Grid.ofRows
private theorem box12263_13_gram8_run0_eq : (box12263_13_gram4_right.bind (run row12263Orientation.signs 2 0x817387b6)) = box12263_13_gram8_run0 := by decide +kernel

private theorem box12263_13_gram8_run : box12263_13_gram4_right.bind (run row12263Orientation.signs 2 0x817387b6) = box12263_13_gram8_run0 :=
  box12263_13_gram8_run0_eq

private def box12263_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram8_run0 0 0 6 8 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram8_left : Option (Grid 12) := box12263_13_gram8_leftRows.map Grid.ofRows
private theorem box12263_13_gram8_left_eq : splitChild? row12263Orientation.signs box12263_13_gram8_run0 0 0 6 8 (-140980850685607) false = box12263_13_gram8_left := by decide +kernel

private def box12263_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram8_run0 0 0 6 8 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram8_right : Option (Grid 12) := box12263_13_gram8_rightRows.map Grid.ofRows
private theorem box12263_13_gram8_right_eq : splitChild? row12263Orientation.signs box12263_13_gram8_run0 0 0 6 8 (-140980850685607) true = box12263_13_gram8_right := by decide +kernel

private def box12263_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram8_left.bind (run row12263Orientation.signs 7 0x7194918481748471849787b68496))).map Grid.toRows)
private def box12263_13_gram9_run0 : Option (Grid 12) := box12263_13_gram9_run0Rows.map Grid.ofRows
private theorem box12263_13_gram9_run0_eq : (box12263_13_gram8_left.bind (run row12263Orientation.signs 7 0x7194918481748471849787b68496)) = box12263_13_gram9_run0 := by decide +kernel

private theorem box12263_13_gram9_run : box12263_13_gram8_left.bind (run row12263Orientation.signs 7 0x7194918481748471849787b68496) = box12263_13_gram9_run0 :=
  box12263_13_gram9_run0_eq

def box12263_13_gram9 : Tree 12 := .close 7 0x7194918481748471849787b68496
private theorem box12263_13_gram9_checked : box12263_13_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram9_run (by decide +kernel)

private def box12263_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram8_right.bind (run row12263Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box12263_13_gram10_run0 : Option (Grid 12) := box12263_13_gram10_run0Rows.map Grid.ofRows
private theorem box12263_13_gram10_run0_eq : (box12263_13_gram8_right.bind (run row12263Orientation.signs 1 0xa8b7)) = box12263_13_gram10_run0 := by decide +kernel

private theorem box12263_13_gram10_run : box12263_13_gram8_right.bind (run row12263Orientation.signs 1 0xa8b7) = box12263_13_gram10_run0 :=
  box12263_13_gram10_run0_eq

private def box12263_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram10_run0 0 0 8 11 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram10_left : Option (Grid 12) := box12263_13_gram10_leftRows.map Grid.ofRows
private theorem box12263_13_gram10_left_eq : splitChild? row12263Orientation.signs box12263_13_gram10_run0 0 0 8 11 (-140980850685607) false = box12263_13_gram10_left := by decide +kernel

private def box12263_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram10_run0 0 0 8 11 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram10_right : Option (Grid 12) := box12263_13_gram10_rightRows.map Grid.ofRows
private theorem box12263_13_gram10_right_eq : splitChild? row12263Orientation.signs box12263_13_gram10_run0 0 0 8 11 (-140980850685607) true = box12263_13_gram10_right := by decide +kernel

private def box12263_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram10_left.bind (run row12263Orientation.signs 10 0xa8968173a982a8b687b6a2b64296928682b5b285))).map Grid.toRows)
private def box12263_13_gram11_run0 : Option (Grid 12) := box12263_13_gram11_run0Rows.map Grid.ofRows
private theorem box12263_13_gram11_run0_eq : (box12263_13_gram10_left.bind (run row12263Orientation.signs 10 0xa8968173a982a8b687b6a2b64296928682b5b285)) = box12263_13_gram11_run0 := by decide +kernel

private theorem box12263_13_gram11_run : box12263_13_gram10_left.bind (run row12263Orientation.signs 10 0xa8968173a982a8b687b6a2b64296928682b5b285) = box12263_13_gram11_run0 :=
  box12263_13_gram11_run0_eq

private def box12263_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram11_run0 0 0 6 8 (-129650994827279) false).map Grid.toRows)
private def box12263_13_gram11_left : Option (Grid 12) := box12263_13_gram11_leftRows.map Grid.ofRows
private theorem box12263_13_gram11_left_eq : splitChild? row12263Orientation.signs box12263_13_gram11_run0 0 0 6 8 (-129650994827279) false = box12263_13_gram11_left := by decide +kernel

private def box12263_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram11_run0 0 0 6 8 (-129650994827279) true).map Grid.toRows)
private def box12263_13_gram11_right : Option (Grid 12) := box12263_13_gram11_rightRows.map Grid.ofRows
private theorem box12263_13_gram11_right_eq : splitChild? row12263Orientation.signs box12263_13_gram11_run0 0 0 6 8 (-129650994827279) true = box12263_13_gram11_right := by decide +kernel

private def box12263_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram11_left.bind (run row12263Orientation.signs 13 0x9174918374a893b78497b387a8b687b6b9a697a6a8968496a986))).map Grid.toRows)
private def box12263_13_gram12_run0 : Option (Grid 12) := box12263_13_gram12_run0Rows.map Grid.ofRows
private theorem box12263_13_gram12_run0_eq : (box12263_13_gram11_left.bind (run row12263Orientation.signs 13 0x9174918374a893b78497b387a8b687b6b9a697a6a8968496a986)) = box12263_13_gram12_run0 := by decide +kernel

private theorem box12263_13_gram12_run : box12263_13_gram11_left.bind (run row12263Orientation.signs 13 0x9174918374a893b78497b387a8b687b6b9a697a6a8968496a986) = box12263_13_gram12_run0 :=
  box12263_13_gram12_run0_eq

def box12263_13_gram12 : Tree 12 := .close 13 0x9174918374a893b78497b387a8b687b6b9a697a6a8968496a986
private theorem box12263_13_gram12_checked : box12263_13_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram12_run (by decide +kernel)

private def box12263_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram11_right.bind (run row12263Orientation.signs 25 0xa2412130321042a884972197a18797a687a6a896a9869286a276427691a4a982a187a8b687b682b672b6a896849672969286))).map Grid.toRows)
private def box12263_13_gram13_run0 : Option (Grid 12) := box12263_13_gram13_run0Rows.map Grid.ofRows
private theorem box12263_13_gram13_run0_eq : (box12263_13_gram11_right.bind (run row12263Orientation.signs 25 0xa2412130321042a884972197a18797a687a6a896a9869286a276427691a4a982a187a8b687b682b672b6a896849672969286)) = box12263_13_gram13_run0 := by decide +kernel

private theorem box12263_13_gram13_run : box12263_13_gram11_right.bind (run row12263Orientation.signs 25 0xa2412130321042a884972197a18797a687a6a896a9869286a276427691a4a982a187a8b687b682b672b6a896849672969286) = box12263_13_gram13_run0 :=
  box12263_13_gram13_run0_eq

def box12263_13_gram13 : Tree 12 := .close 25 0xa2412130321042a884972197a18797a687a6a896a9869286a276427691a4a982a187a8b687b682b672b6a896849672969286
private theorem box12263_13_gram13_checked : box12263_13_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram13_run (by decide +kernel)

def box12263_13_gram11 : Tree 12 := .split 10 0xa8968173a982a8b687b6a2b64296928682b5b285 6 8 (-129650994827279) box12263_13_gram12 box12263_13_gram13
private theorem box12263_13_gram11_checked : box12263_13_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram11_run box12263_13_gram11_left_eq box12263_13_gram11_right_eq box12263_13_gram12_checked box12263_13_gram13_checked

private def box12263_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram10_right.bind (run row12263Orientation.signs 8 0xb896b986b9859587958675b865b887b6))).map Grid.toRows)
private def box12263_13_gram14_run0 : Option (Grid 12) := box12263_13_gram14_run0Rows.map Grid.ofRows
private theorem box12263_13_gram14_run0_eq : (box12263_13_gram10_right.bind (run row12263Orientation.signs 8 0xb896b986b9859587958675b865b887b6)) = box12263_13_gram14_run0 := by decide +kernel

private theorem box12263_13_gram14_run : box12263_13_gram10_right.bind (run row12263Orientation.signs 8 0xb896b986b9859587958675b865b887b6) = box12263_13_gram14_run0 :=
  box12263_13_gram14_run0_eq

def box12263_13_gram14 : Tree 12 := .close 8 0xb896b986b9859587958675b865b887b6
private theorem box12263_13_gram14_checked : box12263_13_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram14_run (by decide +kernel)

def box12263_13_gram10 : Tree 12 := .split 1 0xa8b7 8 11 (-140980850685607) box12263_13_gram11 box12263_13_gram14
private theorem box12263_13_gram10_checked : box12263_13_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram10_run box12263_13_gram10_left_eq box12263_13_gram10_right_eq box12263_13_gram11_checked box12263_13_gram14_checked

def box12263_13_gram8 : Tree 12 := .split 2 0x817387b6 6 8 (-140980850685607) box12263_13_gram9 box12263_13_gram10
private theorem box12263_13_gram8_checked : box12263_13_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram8_run box12263_13_gram8_left_eq box12263_13_gram8_right_eq box12263_13_gram9_checked box12263_13_gram10_checked

def box12263_13_gram4 : Tree 12 := .split 1 0x8296 8 11 (-163640562402262) box12263_13_gram5 box12263_13_gram8
private theorem box12263_13_gram4_checked : box12263_13_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram4_run box12263_13_gram4_left_eq box12263_13_gram4_right_eq box12263_13_gram5_checked box12263_13_gram8_checked

def box12263_13_gram2 : Tree 12 := .split 0 0x0 6 8 (-163640562402262) box12263_13_gram3 box12263_13_gram4
private theorem box12263_13_gram2_checked : box12263_13_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram2_run box12263_13_gram2_left_eq box12263_13_gram2_right_eq box12263_13_gram3_checked box12263_13_gram4_checked

private def box12263_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram1_right.bind (run row12263Orientation.signs 2 0x829686b7))).map Grid.toRows)
private def box12263_13_gram15_run0 : Option (Grid 12) := box12263_13_gram15_run0Rows.map Grid.ofRows
private theorem box12263_13_gram15_run0_eq : (box12263_13_gram1_right.bind (run row12263Orientation.signs 2 0x829686b7)) = box12263_13_gram15_run0 := by decide +kernel

private theorem box12263_13_gram15_run : box12263_13_gram1_right.bind (run row12263Orientation.signs 2 0x829686b7) = box12263_13_gram15_run0 :=
  box12263_13_gram15_run0_eq

private def box12263_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram15_run0 0 0 8 11 (-73001715535640) false).map Grid.toRows)
private def box12263_13_gram15_left : Option (Grid 12) := box12263_13_gram15_leftRows.map Grid.ofRows
private theorem box12263_13_gram15_left_eq : splitChild? row12263Orientation.signs box12263_13_gram15_run0 0 0 8 11 (-73001715535640) false = box12263_13_gram15_left := by decide +kernel

private def box12263_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram15_run0 0 0 8 11 (-73001715535640) true).map Grid.toRows)
private def box12263_13_gram15_right : Option (Grid 12) := box12263_13_gram15_rightRows.map Grid.ofRows
private theorem box12263_13_gram15_right_eq : splitChild? row12263Orientation.signs box12263_13_gram15_run0 0 0 8 11 (-73001715535640) true = box12263_13_gram15_right := by decide +kernel

private def box12263_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram15_left.bind (run row12263Orientation.signs 3 0xa8b786b787b6))).map Grid.toRows)
private def box12263_13_gram16_run0 : Option (Grid 12) := box12263_13_gram16_run0Rows.map Grid.ofRows
private theorem box12263_13_gram16_run0_eq : (box12263_13_gram15_left.bind (run row12263Orientation.signs 3 0xa8b786b787b6)) = box12263_13_gram16_run0 := by decide +kernel

private theorem box12263_13_gram16_run : box12263_13_gram15_left.bind (run row12263Orientation.signs 3 0xa8b786b787b6) = box12263_13_gram16_run0 :=
  box12263_13_gram16_run0_eq

private def box12263_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram16_run0 0 0 6 8 (-149188321218397) false).map Grid.toRows)
private def box12263_13_gram16_left : Option (Grid 12) := box12263_13_gram16_leftRows.map Grid.ofRows
private theorem box12263_13_gram16_left_eq : splitChild? row12263Orientation.signs box12263_13_gram16_run0 0 0 6 8 (-149188321218397) false = box12263_13_gram16_left := by decide +kernel

private def box12263_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram16_run0 0 0 6 8 (-149188321218397) true).map Grid.toRows)
private def box12263_13_gram16_right : Option (Grid 12) := box12263_13_gram16_rightRows.map Grid.ofRows
private theorem box12263_13_gram16_right_eq : splitChild? row12263Orientation.signs box12263_13_gram16_run0 0 0 6 8 (-149188321218397) true = box12263_13_gram16_right := by decide +kernel

private def box12263_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram16_left.bind (run row12263Orientation.signs 5 0x84b7b497849787b6b986))).map Grid.toRows)
private def box12263_13_gram17_run0 : Option (Grid 12) := box12263_13_gram17_run0Rows.map Grid.ofRows
private theorem box12263_13_gram17_run0_eq : (box12263_13_gram16_left.bind (run row12263Orientation.signs 5 0x84b7b497849787b6b986)) = box12263_13_gram17_run0 := by decide +kernel

private theorem box12263_13_gram17_run : box12263_13_gram16_left.bind (run row12263Orientation.signs 5 0x84b7b497849787b6b986) = box12263_13_gram17_run0 :=
  box12263_13_gram17_run0_eq

def box12263_13_gram17 : Tree 12 := .close 5 0x84b7b497849787b6b986
private theorem box12263_13_gram17_checked : box12263_13_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram17_run (by decide +kernel)

private def box12263_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram16_right.bind (run row12263Orientation.signs 8 0x812082a9a9b6a8b692b6a896b9869286))).map Grid.toRows)
private def box12263_13_gram18_run0 : Option (Grid 12) := box12263_13_gram18_run0Rows.map Grid.ofRows
private theorem box12263_13_gram18_run0_eq : (box12263_13_gram16_right.bind (run row12263Orientation.signs 8 0x812082a9a9b6a8b692b6a896b9869286)) = box12263_13_gram18_run0 := by decide +kernel

private theorem box12263_13_gram18_run : box12263_13_gram16_right.bind (run row12263Orientation.signs 8 0x812082a9a9b6a8b692b6a896b9869286) = box12263_13_gram18_run0 :=
  box12263_13_gram18_run0_eq

def box12263_13_gram18 : Tree 12 := .close 8 0x812082a9a9b6a8b692b6a896b9869286
private theorem box12263_13_gram18_checked : box12263_13_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram18_run (by decide +kernel)

def box12263_13_gram16 : Tree 12 := .split 3 0xa8b786b787b6 6 8 (-149188321218397) box12263_13_gram17 box12263_13_gram18
private theorem box12263_13_gram16_checked : box12263_13_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram16_run box12263_13_gram16_left_eq box12263_13_gram16_right_eq box12263_13_gram17_checked box12263_13_gram18_checked

private def box12263_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram15_right.bind (run row12263Orientation.signs 5 0x749884b7b49787b6b986))).map Grid.toRows)
private def box12263_13_gram19_run0 : Option (Grid 12) := box12263_13_gram19_run0Rows.map Grid.ofRows
private theorem box12263_13_gram19_run0_eq : (box12263_13_gram15_right.bind (run row12263Orientation.signs 5 0x749884b7b49787b6b986)) = box12263_13_gram19_run0 := by decide +kernel

private theorem box12263_13_gram19_run : box12263_13_gram15_right.bind (run row12263Orientation.signs 5 0x749884b7b49787b6b986) = box12263_13_gram19_run0 :=
  box12263_13_gram19_run0_eq

def box12263_13_gram19 : Tree 12 := .close 5 0x749884b7b49787b6b986
private theorem box12263_13_gram19_checked : box12263_13_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram19_run (by decide +kernel)

def box12263_13_gram15 : Tree 12 := .split 2 0x829686b7 8 11 (-73001715535640) box12263_13_gram16 box12263_13_gram19
private theorem box12263_13_gram15_checked : box12263_13_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram15_run box12263_13_gram15_left_eq box12263_13_gram15_right_eq box12263_13_gram16_checked box12263_13_gram19_checked

def box12263_13_gram1 : Tree 12 := .split 0 0x0 8 11 (-118321138968951) box12263_13_gram2 box12263_13_gram15
theorem box12263_13_gram1_checked : box12263_13_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram1_run box12263_13_gram1_left_eq box12263_13_gram1_right_eq box12263_13_gram2_checked box12263_13_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
