module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram0_left.bind (run row6980Orientation.signs 8 0x706376212130321032612130321032612130326121303210326121303210))).map Grid.toRows)
private def box6980_14_gram1_run0 : Option (Grid 12) := box6980_14_gram1_run0Rows.map Grid.ofRows
private theorem box6980_14_gram1_run0_eq : (box6980_14_gram0_left.bind (run row6980Orientation.signs 8 0x706376212130321032612130321032612130326121303210326121303210)) = box6980_14_gram1_run0 := by decide +kernel

private def box6980_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram1_run0.bind (run row6980Orientation.signs 7 0x7063762121303210326121303210))).map Grid.toRows)
private def box6980_14_gram1_run8 : Option (Grid 12) := box6980_14_gram1_run8Rows.map Grid.ofRows
private theorem box6980_14_gram1_run8_eq : (box6980_14_gram1_run0.bind (run row6980Orientation.signs 7 0x7063762121303210326121303210)) = box6980_14_gram1_run8 := by decide +kernel

private theorem box6980_14_gram1_run : box6980_14_gram0_left.bind (run row6980Orientation.signs 15 0x706376212130321032612130321032612130326121303210326121303210) = box6980_14_gram1_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x706376212130321032612130321032612130326121303210326121303210 box6980_14_gram1_run0_eq (box6980_14_gram1_run8_eq)

private def box6980_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram1_run8 0 0 3 4 (114015544846834) false).map Grid.toRows)
private def box6980_14_gram1_left : Option (Grid 12) := box6980_14_gram1_leftRows.map Grid.ofRows
private theorem box6980_14_gram1_left_eq : splitChild? row6980Orientation.signs box6980_14_gram1_run8 0 0 3 4 (114015544846834) false = box6980_14_gram1_left := by decide +kernel

private def box6980_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram1_run8 0 0 3 4 (114015544846834) true).map Grid.toRows)
private def box6980_14_gram1_right : Option (Grid 12) := box6980_14_gram1_rightRows.map Grid.ofRows
private theorem box6980_14_gram1_right_eq : splitChild? row6980Orientation.signs box6980_14_gram1_run8 0 0 3 4 (114015544846834) true = box6980_14_gram1_right := by decide +kernel

private theorem box6980_14_gram2_run : box6980_14_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_14_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_14_gram1_left

private def box6980_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram1_left 0 0 3 5 (-126034842414197) false).map Grid.toRows)
private def box6980_14_gram2_left : Option (Grid 12) := box6980_14_gram2_leftRows.map Grid.ofRows
private theorem box6980_14_gram2_left_eq : splitChild? row6980Orientation.signs box6980_14_gram1_left 0 0 3 5 (-126034842414197) false = box6980_14_gram2_left := by decide +kernel

private def box6980_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram1_left 0 0 3 5 (-126034842414197) true).map Grid.toRows)
private def box6980_14_gram2_right : Option (Grid 12) := box6980_14_gram2_rightRows.map Grid.ofRows
private theorem box6980_14_gram2_right_eq : splitChild? row6980Orientation.signs box6980_14_gram1_left 0 0 3 5 (-126034842414197) true = box6980_14_gram2_right := by decide +kernel

private def box6980_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_14_gram3_run0 : Option (Grid 12) := box6980_14_gram3_run0Rows.map Grid.ofRows
private theorem box6980_14_gram3_run0_eq : (box6980_14_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_14_gram3_run0 := by decide +kernel

private theorem box6980_14_gram3_run : box6980_14_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_14_gram3_run0 :=
  box6980_14_gram3_run0_eq

def box6980_14_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_14_gram3_checked : box6980_14_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram3_run (by decide +kernel)

private def box6980_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram2_right.bind (run row6980Orientation.signs 8 0x518353715183537151835371518353715173))).map Grid.toRows)
private def box6980_14_gram4_run0 : Option (Grid 12) := box6980_14_gram4_run0Rows.map Grid.ofRows
private theorem box6980_14_gram4_run0_eq : (box6980_14_gram2_right.bind (run row6980Orientation.signs 8 0x518353715183537151835371518353715173)) = box6980_14_gram4_run0 := by decide +kernel

private def box6980_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram4_run0.bind (run row6980Orientation.signs 1 0x5183))).map Grid.toRows)
private def box6980_14_gram4_run8 : Option (Grid 12) := box6980_14_gram4_run8Rows.map Grid.ofRows
private theorem box6980_14_gram4_run8_eq : (box6980_14_gram4_run0.bind (run row6980Orientation.signs 1 0x5183)) = box6980_14_gram4_run8 := by decide +kernel

private theorem box6980_14_gram4_run : box6980_14_gram2_right.bind (run row6980Orientation.signs 9 0x518353715183537151835371518353715173) = box6980_14_gram4_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x518353715183537151835371518353715173 box6980_14_gram4_run0_eq (box6980_14_gram4_run8_eq)

private def box6980_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram4_run8 0 0 3 4 (71396953552772) false).map Grid.toRows)
private def box6980_14_gram4_left : Option (Grid 12) := box6980_14_gram4_leftRows.map Grid.ofRows
private theorem box6980_14_gram4_left_eq : splitChild? row6980Orientation.signs box6980_14_gram4_run8 0 0 3 4 (71396953552772) false = box6980_14_gram4_left := by decide +kernel

private def box6980_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram4_run8 0 0 3 4 (71396953552772) true).map Grid.toRows)
private def box6980_14_gram4_right : Option (Grid 12) := box6980_14_gram4_rightRows.map Grid.ofRows
private theorem box6980_14_gram4_right_eq : splitChild? row6980Orientation.signs box6980_14_gram4_run8 0 0 3 4 (71396953552772) true = box6980_14_gram4_right := by decide +kernel

private def box6980_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram4_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
private def box6980_14_gram5_run0 : Option (Grid 12) := box6980_14_gram5_run0Rows.map Grid.ofRows
private theorem box6980_14_gram5_run0_eq : (box6980_14_gram4_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_14_gram5_run0 := by decide +kernel

private theorem box6980_14_gram5_run : box6980_14_gram4_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_14_gram5_run0 :=
  box6980_14_gram5_run0_eq

private def box6980_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram5_run0 0 0 3 5 (-88326128550387) false).map Grid.toRows)
private def box6980_14_gram5_left : Option (Grid 12) := box6980_14_gram5_leftRows.map Grid.ofRows
private theorem box6980_14_gram5_left_eq : splitChild? row6980Orientation.signs box6980_14_gram5_run0 0 0 3 5 (-88326128550387) false = box6980_14_gram5_left := by decide +kernel

private def box6980_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram5_run0 0 0 3 5 (-88326128550387) true).map Grid.toRows)
private def box6980_14_gram5_right : Option (Grid 12) := box6980_14_gram5_rightRows.map Grid.ofRows
private theorem box6980_14_gram5_right_eq : splitChild? row6980Orientation.signs box6980_14_gram5_run0 0 0 3 5 (-88326128550387) true = box6980_14_gram5_right := by decide +kernel

private def box6980_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram5_left.bind (run row6980Orientation.signs 8 0x81758730706354717651803151838153))).map Grid.toRows)
private def box6980_14_gram6_run0 : Option (Grid 12) := box6980_14_gram6_run0Rows.map Grid.ofRows
private theorem box6980_14_gram6_run0_eq : (box6980_14_gram5_left.bind (run row6980Orientation.signs 8 0x81758730706354717651803151838153)) = box6980_14_gram6_run0 := by decide +kernel

private theorem box6980_14_gram6_run : box6980_14_gram5_left.bind (run row6980Orientation.signs 8 0x81758730706354717651803151838153) = box6980_14_gram6_run0 :=
  box6980_14_gram6_run0_eq

private def box6980_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram6_run0 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box6980_14_gram6_left : Option (Grid 12) := box6980_14_gram6_leftRows.map Grid.ofRows
private theorem box6980_14_gram6_left_eq : splitChild? row6980Orientation.signs box6980_14_gram6_run0 0 0 3 4 (50087657905741) false = box6980_14_gram6_left := by decide +kernel

private def box6980_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram6_run0 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box6980_14_gram6_right : Option (Grid 12) := box6980_14_gram6_rightRows.map Grid.ofRows
private theorem box6980_14_gram6_right_eq : splitChild? row6980Orientation.signs box6980_14_gram6_run0 0 0 3 4 (50087657905741) true = box6980_14_gram6_right := by decide +kernel

private theorem box6980_14_gram7_run : box6980_14_gram6_left.bind (run row6980Orientation.signs 0 0x0) = box6980_14_gram6_left :=
  run_from_zero row6980Orientation.signs 0 box6980_14_gram6_left

private def box6980_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram6_left 0 0 3 5 (-107180485482292) false).map Grid.toRows)
private def box6980_14_gram7_left : Option (Grid 12) := box6980_14_gram7_leftRows.map Grid.ofRows
private theorem box6980_14_gram7_left_eq : splitChild? row6980Orientation.signs box6980_14_gram6_left 0 0 3 5 (-107180485482292) false = box6980_14_gram7_left := by decide +kernel

private def box6980_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram6_left 0 0 3 5 (-107180485482292) true).map Grid.toRows)
private def box6980_14_gram7_right : Option (Grid 12) := box6980_14_gram7_rightRows.map Grid.ofRows
private theorem box6980_14_gram7_right_eq : splitChild? row6980Orientation.signs box6980_14_gram6_left 0 0 3 5 (-107180485482292) true = box6980_14_gram7_right := by decide +kernel

private def box6980_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram7_left.bind (run row6980Orientation.signs 5 0x31858175718351638753))).map Grid.toRows)
private def box6980_14_gram8_run0 : Option (Grid 12) := box6980_14_gram8_run0Rows.map Grid.ofRows
private theorem box6980_14_gram8_run0_eq : (box6980_14_gram7_left.bind (run row6980Orientation.signs 5 0x31858175718351638753)) = box6980_14_gram8_run0 := by decide +kernel

private theorem box6980_14_gram8_run : box6980_14_gram7_left.bind (run row6980Orientation.signs 5 0x31858175718351638753) = box6980_14_gram8_run0 :=
  box6980_14_gram8_run0_eq

def box6980_14_gram8 : Tree 12 := .close 5 0x31858175718351638753
private theorem box6980_14_gram8_checked : box6980_14_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram8_run (by decide +kernel)

private def box6980_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram7_right.bind (run row6980Orientation.signs 8 0x65212170b286725182702170608386737063765172512170706361537651725171835183875381536153))).map Grid.toRows)
private def box6980_14_gram9_run0 : Option (Grid 12) := box6980_14_gram9_run0Rows.map Grid.ofRows
private theorem box6980_14_gram9_run0_eq : (box6980_14_gram7_right.bind (run row6980Orientation.signs 8 0x65212170b286725182702170608386737063765172512170706361537651725171835183875381536153)) = box6980_14_gram9_run0 := by decide +kernel

private def box6980_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram9_run0.bind (run row6980Orientation.signs 8 0x65212170b2867251827021706083867370637651725121707063))).map Grid.toRows)
private def box6980_14_gram9_run8 : Option (Grid 12) := box6980_14_gram9_run8Rows.map Grid.ofRows
private theorem box6980_14_gram9_run8_eq : (box6980_14_gram9_run0.bind (run row6980Orientation.signs 8 0x65212170b2867251827021706083867370637651725121707063)) = box6980_14_gram9_run8 := by decide +kernel

private def box6980_14_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram9_run8.bind (run row6980Orientation.signs 5 0x65212170b28672518270))).map Grid.toRows)
private def box6980_14_gram9_run16 : Option (Grid 12) := box6980_14_gram9_run16Rows.map Grid.ofRows
private theorem box6980_14_gram9_run16_eq : (box6980_14_gram9_run8.bind (run row6980Orientation.signs 5 0x65212170b28672518270)) = box6980_14_gram9_run16 := by decide +kernel

private theorem box6980_14_gram9_run : box6980_14_gram7_right.bind (run row6980Orientation.signs 21 0x65212170b286725182702170608386737063765172512170706361537651725171835183875381536153) = box6980_14_gram9_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x65212170b286725182702170608386737063765172512170706361537651725171835183875381536153 box6980_14_gram9_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x65212170b2867251827021706083867370637651725121707063 box6980_14_gram9_run8_eq (box6980_14_gram9_run16_eq))

private def box6980_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram9_run16 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram9_left : Option (Grid 12) := box6980_14_gram9_leftRows.map Grid.ofRows
private theorem box6980_14_gram9_left_eq : splitChild? row6980Orientation.signs box6980_14_gram9_run16 0 0 3 4 (39433010082225) false = box6980_14_gram9_left := by decide +kernel

private def box6980_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram9_run16 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram9_right : Option (Grid 12) := box6980_14_gram9_rightRows.map Grid.ofRows
private theorem box6980_14_gram9_right_eq : splitChild? row6980Orientation.signs box6980_14_gram9_run16 0 0 3 4 (39433010082225) true = box6980_14_gram9_right := by decide +kernel

private theorem box6980_14_gram10_run : box6980_14_gram9_left.bind (run row6980Orientation.signs 0 0x0) = box6980_14_gram9_left :=
  run_from_zero row6980Orientation.signs 0 box6980_14_gram9_left

private def box6980_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram9_left 0 0 3 5 (-97753307016340) false).map Grid.toRows)
private def box6980_14_gram10_left : Option (Grid 12) := box6980_14_gram10_leftRows.map Grid.ofRows
private theorem box6980_14_gram10_left_eq : splitChild? row6980Orientation.signs box6980_14_gram9_left 0 0 3 5 (-97753307016340) false = box6980_14_gram10_left := by decide +kernel

private def box6980_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram9_left 0 0 3 5 (-97753307016340) true).map Grid.toRows)
private def box6980_14_gram10_right : Option (Grid 12) := box6980_14_gram10_rightRows.map Grid.ofRows
private theorem box6980_14_gram10_right_eq : splitChild? row6980Orientation.signs box6980_14_gram9_left 0 0 3 5 (-97753307016340) true = box6980_14_gram10_right := by decide +kernel

private def box6980_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram10_left.bind (run row6980Orientation.signs 4 0x3185817551838753))).map Grid.toRows)
private def box6980_14_gram11_run0 : Option (Grid 12) := box6980_14_gram11_run0Rows.map Grid.ofRows
private theorem box6980_14_gram11_run0_eq : (box6980_14_gram10_left.bind (run row6980Orientation.signs 4 0x3185817551838753)) = box6980_14_gram11_run0 := by decide +kernel

private theorem box6980_14_gram11_run : box6980_14_gram10_left.bind (run row6980Orientation.signs 4 0x3185817551838753) = box6980_14_gram11_run0 :=
  box6980_14_gram11_run0_eq

def box6980_14_gram11 : Tree 12 := .close 4 0x3185817551838753
private theorem box6980_14_gram11_checked : box6980_14_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram11_run (by decide +kernel)

private def box6980_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram10_right.bind (run row6980Orientation.signs 2 0x31855183))).map Grid.toRows)
private def box6980_14_gram12_run0 : Option (Grid 12) := box6980_14_gram12_run0Rows.map Grid.ofRows
private theorem box6980_14_gram12_run0_eq : (box6980_14_gram10_right.bind (run row6980Orientation.signs 2 0x31855183)) = box6980_14_gram12_run0 := by decide +kernel

private theorem box6980_14_gram12_run : box6980_14_gram10_right.bind (run row6980Orientation.signs 2 0x31855183) = box6980_14_gram12_run0 :=
  box6980_14_gram12_run0_eq

def box6980_14_gram12 : Tree 12 := .close 2 0x31855183
private theorem box6980_14_gram12_checked : box6980_14_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram12_run (by decide +kernel)

def box6980_14_gram10 : Tree 12 := .split 0 0x0 3 5 (-97753307016340) box6980_14_gram11 box6980_14_gram12
private theorem box6980_14_gram10_checked : box6980_14_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram10_run box6980_14_gram10_left_eq box6980_14_gram10_right_eq box6980_14_gram11_checked box6980_14_gram12_checked

private def box6980_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram9_right.bind (run row6980Orientation.signs 8 0x6152654164b9968596739543b47054989785938574539543543154869384b062648184314031))).map Grid.toRows)
private def box6980_14_gram13_run0 : Option (Grid 12) := box6980_14_gram13_run0Rows.map Grid.ofRows
private theorem box6980_14_gram13_run0_eq : (box6980_14_gram9_right.bind (run row6980Orientation.signs 8 0x6152654164b9968596739543b47054989785938574539543543154869384b062648184314031)) = box6980_14_gram13_run0 := by decide +kernel

private def box6980_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram13_run0.bind (run row6980Orientation.signs 8 0x6152654164b9968596739543b4705498978593857453))).map Grid.toRows)
private def box6980_14_gram13_run8 : Option (Grid 12) := box6980_14_gram13_run8Rows.map Grid.ofRows
private theorem box6980_14_gram13_run8_eq : (box6980_14_gram13_run0.bind (run row6980Orientation.signs 8 0x6152654164b9968596739543b4705498978593857453)) = box6980_14_gram13_run8 := by decide +kernel

private def box6980_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram13_run8.bind (run row6980Orientation.signs 3 0x6152654164b9))).map Grid.toRows)
private def box6980_14_gram13_run16 : Option (Grid 12) := box6980_14_gram13_run16Rows.map Grid.ofRows
private theorem box6980_14_gram13_run16_eq : (box6980_14_gram13_run8.bind (run row6980Orientation.signs 3 0x6152654164b9)) = box6980_14_gram13_run16 := by decide +kernel

private theorem box6980_14_gram13_run : box6980_14_gram9_right.bind (run row6980Orientation.signs 19 0x6152654164b9968596739543b47054989785938574539543543154869384b062648184314031) = box6980_14_gram13_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x6152654164b9968596739543b47054989785938574539543543154869384b062648184314031 box6980_14_gram13_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x6152654164b9968596739543b4705498978593857453 box6980_14_gram13_run8_eq (box6980_14_gram13_run16_eq))

def box6980_14_gram13 : Tree 12 := .close 19 0x6152654164b9968596739543b47054989785938574539543543154869384b062648184314031
private theorem box6980_14_gram13_checked : box6980_14_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram13_run (by decide +kernel)

def box6980_14_gram9 : Tree 12 := .split 21 0x65212170b286725182702170608386737063765172512170706361537651725171835183875381536153 3 4 (39433010082225) box6980_14_gram10 box6980_14_gram13
private theorem box6980_14_gram9_checked : box6980_14_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram9_run box6980_14_gram9_left_eq box6980_14_gram9_right_eq box6980_14_gram10_checked box6980_14_gram13_checked

def box6980_14_gram7 : Tree 12 := .split 0 0x0 3 5 (-107180485482292) box6980_14_gram8 box6980_14_gram9
private theorem box6980_14_gram7_checked : box6980_14_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram7_run box6980_14_gram7_left_eq box6980_14_gram7_right_eq box6980_14_gram8_checked box6980_14_gram9_checked

private def box6980_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram6_right.bind (run row6980Orientation.signs 8 0x725121707251217091437251542121704230421093849043725184314031))).map Grid.toRows)
private def box6980_14_gram14_run0 : Option (Grid 12) := box6980_14_gram14_run0Rows.map Grid.ofRows
private theorem box6980_14_gram14_run0_eq : (box6980_14_gram6_right.bind (run row6980Orientation.signs 8 0x725121707251217091437251542121704230421093849043725184314031)) = box6980_14_gram14_run0 := by decide +kernel

private def box6980_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram14_run0.bind (run row6980Orientation.signs 7 0x7251217072512170914372515421))).map Grid.toRows)
private def box6980_14_gram14_run8 : Option (Grid 12) := box6980_14_gram14_run8Rows.map Grid.ofRows
private theorem box6980_14_gram14_run8_eq : (box6980_14_gram14_run0.bind (run row6980Orientation.signs 7 0x7251217072512170914372515421)) = box6980_14_gram14_run8 := by decide +kernel

private theorem box6980_14_gram14_run : box6980_14_gram6_right.bind (run row6980Orientation.signs 15 0x725121707251217091437251542121704230421093849043725184314031) = box6980_14_gram14_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x725121707251217091437251542121704230421093849043725184314031 box6980_14_gram14_run0_eq (box6980_14_gram14_run8_eq)

private def box6980_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram14_run8 0 0 3 5 (-107180485482292) false).map Grid.toRows)
private def box6980_14_gram14_left : Option (Grid 12) := box6980_14_gram14_leftRows.map Grid.ofRows
private theorem box6980_14_gram14_left_eq : splitChild? row6980Orientation.signs box6980_14_gram14_run8 0 0 3 5 (-107180485482292) false = box6980_14_gram14_left := by decide +kernel

private def box6980_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram14_run8 0 0 3 5 (-107180485482292) true).map Grid.toRows)
private def box6980_14_gram14_right : Option (Grid 12) := box6980_14_gram14_rightRows.map Grid.ofRows
private theorem box6980_14_gram14_right_eq : splitChild? row6980Orientation.signs box6980_14_gram14_run8 0 0 3 5 (-107180485482292) true = box6980_14_gram14_right := by decide +kernel

private def box6980_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram14_left.bind (run row6980Orientation.signs 5 0x31858175718351638753))).map Grid.toRows)
private def box6980_14_gram15_run0 : Option (Grid 12) := box6980_14_gram15_run0Rows.map Grid.ofRows
private theorem box6980_14_gram15_run0_eq : (box6980_14_gram14_left.bind (run row6980Orientation.signs 5 0x31858175718351638753)) = box6980_14_gram15_run0 := by decide +kernel

private theorem box6980_14_gram15_run : box6980_14_gram14_left.bind (run row6980Orientation.signs 5 0x31858175718351638753) = box6980_14_gram15_run0 :=
  box6980_14_gram15_run0_eq

def box6980_14_gram15 : Tree 12 := .close 5 0x31858175718351638753
private theorem box6980_14_gram15_checked : box6980_14_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram15_run (by decide +kernel)

private def box6980_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram14_right.bind (run row6980Orientation.signs 8 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785938592859184706395437651725184318031503121705498938571835183706387537653845374538153615395415431))).map Grid.toRows)
private def box6980_14_gram16_run0 : Option (Grid 12) := box6980_14_gram16_run0Rows.map Grid.ofRows
private theorem box6980_14_gram16_run0_eq : (box6980_14_gram14_right.bind (run row6980Orientation.signs 8 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785938592859184706395437651725184318031503121705498938571835183706387537653845374538153615395415431)) = box6980_14_gram16_run0 := by decide +kernel

private def box6980_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram16_run0.bind (run row6980Orientation.signs 8 0x509490845483954390727251849021709740978593859543904390729271725190412170549897859385928591847063954376517251843180315031217054989385718351837063))).map Grid.toRows)
private def box6980_14_gram16_run8 : Option (Grid 12) := box6980_14_gram16_run8Rows.map Grid.ofRows
private theorem box6980_14_gram16_run8_eq : (box6980_14_gram16_run0.bind (run row6980Orientation.signs 8 0x509490845483954390727251849021709740978593859543904390729271725190412170549897859385928591847063954376517251843180315031217054989385718351837063)) = box6980_14_gram16_run8 := by decide +kernel

private def box6980_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram16_run8.bind (run row6980Orientation.signs 8 0x5094908454839543907272518490217097409785938595439043907292717251904121705498978593859285918470639543765172518431))).map Grid.toRows)
private def box6980_14_gram16_run16 : Option (Grid 12) := box6980_14_gram16_run16Rows.map Grid.ofRows
private theorem box6980_14_gram16_run16_eq : (box6980_14_gram16_run8.bind (run row6980Orientation.signs 8 0x5094908454839543907272518490217097409785938595439043907292717251904121705498978593859285918470639543765172518431)) = box6980_14_gram16_run16 := by decide +kernel

private def box6980_14_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram16_run16.bind (run row6980Orientation.signs 8 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785))).map Grid.toRows)
private def box6980_14_gram16_run24 : Option (Grid 12) := box6980_14_gram16_run24Rows.map Grid.ofRows
private theorem box6980_14_gram16_run24_eq : (box6980_14_gram16_run16.bind (run row6980Orientation.signs 8 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785)) = box6980_14_gram16_run24 := by decide +kernel

private def box6980_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram16_run24.bind (run row6980Orientation.signs 8 0x509490845483954390727251849021709740978593859543))).map Grid.toRows)
private def box6980_14_gram16_run32 : Option (Grid 12) := box6980_14_gram16_run32Rows.map Grid.ofRows
private theorem box6980_14_gram16_run32_eq : (box6980_14_gram16_run24.bind (run row6980Orientation.signs 8 0x509490845483954390727251849021709740978593859543)) = box6980_14_gram16_run32 := by decide +kernel

private def box6980_14_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram16_run32.bind (run row6980Orientation.signs 4 0x5094908454839543))).map Grid.toRows)
private def box6980_14_gram16_run40 : Option (Grid 12) := box6980_14_gram16_run40Rows.map Grid.ofRows
private theorem box6980_14_gram16_run40_eq : (box6980_14_gram16_run32.bind (run row6980Orientation.signs 4 0x5094908454839543)) = box6980_14_gram16_run40 := by decide +kernel

private theorem box6980_14_gram16_run : box6980_14_gram14_right.bind (run row6980Orientation.signs 44 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785938592859184706395437651725184318031503121705498938571835183706387537653845374538153615395415431) = box6980_14_gram16_run40 :=
  run_from_eq row6980Orientation.signs 8 36 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785938592859184706395437651725184318031503121705498938571835183706387537653845374538153615395415431 box6980_14_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 28 0x509490845483954390727251849021709740978593859543904390729271725190412170549897859385928591847063954376517251843180315031217054989385718351837063 box6980_14_gram16_run8_eq (run_from_eq row6980Orientation.signs 8 20 0x5094908454839543907272518490217097409785938595439043907292717251904121705498978593859285918470639543765172518431 box6980_14_gram16_run16_eq (run_from_eq row6980Orientation.signs 8 12 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785 box6980_14_gram16_run24_eq (run_from_eq row6980Orientation.signs 8 4 0x509490845483954390727251849021709740978593859543 box6980_14_gram16_run32_eq (box6980_14_gram16_run40_eq)))))

def box6980_14_gram16 : Tree 12 := .close 44 0x50949084548395439072725184902170974097859385954390439072927172519041217054989785938592859184706395437651725184318031503121705498938571835183706387537653845374538153615395415431
private theorem box6980_14_gram16_checked : box6980_14_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram16_run (by decide +kernel)

def box6980_14_gram14 : Tree 12 := .split 15 0x725121707251217091437251542121704230421093849043725184314031 3 5 (-107180485482292) box6980_14_gram15 box6980_14_gram16
private theorem box6980_14_gram14_checked : box6980_14_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram14_run box6980_14_gram14_left_eq box6980_14_gram14_right_eq box6980_14_gram15_checked box6980_14_gram16_checked

def box6980_14_gram6 : Tree 12 := .split 8 0x81758730706354717651803151838153 3 4 (50087657905741) box6980_14_gram7 box6980_14_gram14
private theorem box6980_14_gram6_checked : box6980_14_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram6_run box6980_14_gram6_left_eq box6980_14_gram6_right_eq box6980_14_gram7_checked box6980_14_gram14_checked

private def box6980_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram5_right.bind (run row6980Orientation.signs 6 0x421081758753715353715173))).map Grid.toRows)
private def box6980_14_gram17_run0 : Option (Grid 12) := box6980_14_gram17_run0Rows.map Grid.ofRows
private theorem box6980_14_gram17_run0_eq : (box6980_14_gram5_right.bind (run row6980Orientation.signs 6 0x421081758753715353715173)) = box6980_14_gram17_run0 := by decide +kernel

private theorem box6980_14_gram17_run : box6980_14_gram5_right.bind (run row6980Orientation.signs 6 0x421081758753715353715173) = box6980_14_gram17_run0 :=
  box6980_14_gram17_run0_eq

private def box6980_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram17_run0 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box6980_14_gram17_left : Option (Grid 12) := box6980_14_gram17_leftRows.map Grid.ofRows
private theorem box6980_14_gram17_left_eq : splitChild? row6980Orientation.signs box6980_14_gram17_run0 0 0 3 4 (50087657905741) false = box6980_14_gram17_left := by decide +kernel

private def box6980_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram17_run0 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box6980_14_gram17_right : Option (Grid 12) := box6980_14_gram17_rightRows.map Grid.ofRows
private theorem box6980_14_gram17_right_eq : splitChild? row6980Orientation.signs box6980_14_gram17_run0 0 0 3 4 (50087657905741) true = box6980_14_gram17_right := by decide +kernel

private def box6980_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram17_left.bind (run row6980Orientation.signs 8 0x21703210706372518270217072517621217070637251843140317621))).map Grid.toRows)
private def box6980_14_gram18_run0 : Option (Grid 12) := box6980_14_gram18_run0Rows.map Grid.ofRows
private theorem box6980_14_gram18_run0_eq : (box6980_14_gram17_left.bind (run row6980Orientation.signs 8 0x21703210706372518270217072517621217070637251843140317621)) = box6980_14_gram18_run0 := by decide +kernel

private def box6980_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram18_run0.bind (run row6980Orientation.signs 6 0x217032107063725182702170))).map Grid.toRows)
private def box6980_14_gram18_run8 : Option (Grid 12) := box6980_14_gram18_run8Rows.map Grid.ofRows
private theorem box6980_14_gram18_run8_eq : (box6980_14_gram18_run0.bind (run row6980Orientation.signs 6 0x217032107063725182702170)) = box6980_14_gram18_run8 := by decide +kernel

private theorem box6980_14_gram18_run : box6980_14_gram17_left.bind (run row6980Orientation.signs 14 0x21703210706372518270217072517621217070637251843140317621) = box6980_14_gram18_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x21703210706372518270217072517621217070637251843140317621 box6980_14_gram18_run0_eq (box6980_14_gram18_run8_eq)

private def box6980_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram18_run8 0 0 3 5 (-74567883048282) false).map Grid.toRows)
private def box6980_14_gram18_left : Option (Grid 12) := box6980_14_gram18_leftRows.map Grid.ofRows
private theorem box6980_14_gram18_left_eq : splitChild? row6980Orientation.signs box6980_14_gram18_run8 0 0 3 5 (-74567883048282) false = box6980_14_gram18_left := by decide +kernel

private def box6980_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram18_run8 0 0 3 5 (-74567883048282) true).map Grid.toRows)
private def box6980_14_gram18_right : Option (Grid 12) := box6980_14_gram18_rightRows.map Grid.ofRows
private theorem box6980_14_gram18_right_eq : splitChild? row6980Orientation.signs box6980_14_gram18_run8 0 0 3 5 (-74567883048282) true = box6980_14_gram18_right := by decide +kernel

private def box6980_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram18_left.bind (run row6980Orientation.signs 8 0xb062938132516521827021703210b28682656153914372518270217051836083867370638753765381537153))).map Grid.toRows)
private def box6980_14_gram19_run0 : Option (Grid 12) := box6980_14_gram19_run0Rows.map Grid.ofRows
private theorem box6980_14_gram19_run0_eq : (box6980_14_gram18_left.bind (run row6980Orientation.signs 8 0xb062938132516521827021703210b28682656153914372518270217051836083867370638753765381537153)) = box6980_14_gram19_run0 := by decide +kernel

private def box6980_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram19_run0.bind (run row6980Orientation.signs 8 0xb062938132516521827021703210b286826561539143725182702170))).map Grid.toRows)
private def box6980_14_gram19_run8 : Option (Grid 12) := box6980_14_gram19_run8Rows.map Grid.ofRows
private theorem box6980_14_gram19_run8_eq : (box6980_14_gram19_run0.bind (run row6980Orientation.signs 8 0xb062938132516521827021703210b286826561539143725182702170)) = box6980_14_gram19_run8 := by decide +kernel

private def box6980_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram19_run8.bind (run row6980Orientation.signs 6 0xb06293813251652182702170))).map Grid.toRows)
private def box6980_14_gram19_run16 : Option (Grid 12) := box6980_14_gram19_run16Rows.map Grid.ofRows
private theorem box6980_14_gram19_run16_eq : (box6980_14_gram19_run8.bind (run row6980Orientation.signs 6 0xb06293813251652182702170)) = box6980_14_gram19_run16 := by decide +kernel

private theorem box6980_14_gram19_run : box6980_14_gram18_left.bind (run row6980Orientation.signs 22 0xb062938132516521827021703210b28682656153914372518270217051836083867370638753765381537153) = box6980_14_gram19_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0xb062938132516521827021703210b28682656153914372518270217051836083867370638753765381537153 box6980_14_gram19_run0_eq (run_from_eq row6980Orientation.signs 8 6 0xb062938132516521827021703210b286826561539143725182702170 box6980_14_gram19_run8_eq (box6980_14_gram19_run16_eq))

private def box6980_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram19_run16 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram19_left : Option (Grid 12) := box6980_14_gram19_leftRows.map Grid.ofRows
private theorem box6980_14_gram19_left_eq : splitChild? row6980Orientation.signs box6980_14_gram19_run16 0 0 3 4 (39433010082225) false = box6980_14_gram19_left := by decide +kernel

private def box6980_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram19_run16 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram19_right : Option (Grid 12) := box6980_14_gram19_rightRows.map Grid.ofRows
private theorem box6980_14_gram19_right_eq : splitChild? row6980Orientation.signs box6980_14_gram19_run16 0 0 3 4 (39433010082225) true = box6980_14_gram19_right := by decide +kernel

private def box6980_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram19_left.bind (run row6980Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box6980_14_gram20_run0 : Option (Grid 12) := box6980_14_gram20_run0Rows.map Grid.ofRows
private theorem box6980_14_gram20_run0_eq : (box6980_14_gram19_left.bind (run row6980Orientation.signs 2 0x74314031)) = box6980_14_gram20_run0 := by decide +kernel

private theorem box6980_14_gram20_run : box6980_14_gram19_left.bind (run row6980Orientation.signs 2 0x74314031) = box6980_14_gram20_run0 :=
  box6980_14_gram20_run0_eq

private def box6980_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram20_run0 0 0 3 5 (-81447005799335) false).map Grid.toRows)
private def box6980_14_gram20_left : Option (Grid 12) := box6980_14_gram20_leftRows.map Grid.ofRows
private theorem box6980_14_gram20_left_eq : splitChild? row6980Orientation.signs box6980_14_gram20_run0 0 0 3 5 (-81447005799335) false = box6980_14_gram20_left := by decide +kernel

private def box6980_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram20_run0 0 0 3 5 (-81447005799335) true).map Grid.toRows)
private def box6980_14_gram20_right : Option (Grid 12) := box6980_14_gram20_rightRows.map Grid.ofRows
private theorem box6980_14_gram20_right_eq : splitChild? row6980Orientation.signs box6980_14_gram20_run0 0 0 3 5 (-81447005799335) true = box6980_14_gram20_right := by decide +kernel

private def box6980_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram20_left.bind (run row6980Orientation.signs 2 0x31855183))).map Grid.toRows)
private def box6980_14_gram21_run0 : Option (Grid 12) := box6980_14_gram21_run0Rows.map Grid.ofRows
private theorem box6980_14_gram21_run0_eq : (box6980_14_gram20_left.bind (run row6980Orientation.signs 2 0x31855183)) = box6980_14_gram21_run0 := by decide +kernel

private theorem box6980_14_gram21_run : box6980_14_gram20_left.bind (run row6980Orientation.signs 2 0x31855183) = box6980_14_gram21_run0 :=
  box6980_14_gram21_run0_eq

def box6980_14_gram21 : Tree 12 := .close 2 0x31855183
private theorem box6980_14_gram21_checked : box6980_14_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram21_run (by decide +kernel)

private def box6980_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram20_right.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a174748351838673875376538153715361533251))).map Grid.toRows)
private def box6980_14_gram22_run0 : Option (Grid 12) := box6980_14_gram22_run0Rows.map Grid.ofRows
private theorem box6980_14_gram22_run0_eq : (box6980_14_gram20_right.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a174748351838673875376538153715361533251)) = box6980_14_gram22_run0 := by decide +kernel

private def box6980_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram22_run0.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a1747483))).map Grid.toRows)
private def box6980_14_gram22_run8 : Option (Grid 12) := box6980_14_gram22_run8Rows.map Grid.ofRows
private theorem box6980_14_gram22_run8_eq : (box6980_14_gram22_run0.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a1747483)) = box6980_14_gram22_run8 := by decide +kernel

private def box6980_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram22_run8.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a57154317031652174215421))).map Grid.toRows)
private def box6980_14_gram22_run16 : Option (Grid 12) := box6980_14_gram22_run16Rows.map Grid.ofRows
private theorem box6980_14_gram22_run16_eq : (box6980_14_gram22_run8.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a57154317031652174215421)) = box6980_14_gram22_run16 := by decide +kernel

private def box6980_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram22_run16.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153))).map Grid.toRows)
private def box6980_14_gram22_run24 : Option (Grid 12) := box6980_14_gram22_run24Rows.map Grid.ofRows
private theorem box6980_14_gram22_run24_eq : (box6980_14_gram22_run16.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153)) = box6980_14_gram22_run24 := by decide +kernel

private def box6980_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram22_run24.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153))).map Grid.toRows)
private def box6980_14_gram22_run32 : Option (Grid 12) := box6980_14_gram22_run32Rows.map Grid.ofRows
private theorem box6980_14_gram22_run32_eq : (box6980_14_gram22_run24.bind (run row6980Orientation.signs 8 0x426164515421427042302130321064bab47676536153)) = box6980_14_gram22_run32 := by decide +kernel

private def box6980_14_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram22_run32.bind (run row6980Orientation.signs 3 0x426164515421))).map Grid.toRows)
private def box6980_14_gram22_run40 : Option (Grid 12) := box6980_14_gram22_run40Rows.map Grid.ofRows
private theorem box6980_14_gram22_run40_eq : (box6980_14_gram22_run32.bind (run row6980Orientation.signs 3 0x426164515421)) = box6980_14_gram22_run40 := by decide +kernel

private theorem box6980_14_gram22_run : box6980_14_gram20_right.bind (run row6980Orientation.signs 43 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a174748351838673875376538153715361533251) = box6980_14_gram22_run40 :=
  run_from_eq row6980Orientation.signs 8 35 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a174748351838673875376538153715361533251 box6980_14_gram22_run0_eq (run_from_eq row6980Orientation.signs 8 27 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a1747483 box6980_14_gram22_run8_eq (run_from_eq row6980Orientation.signs 8 19 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a57154317031652174215421 box6980_14_gram22_run16_eq (run_from_eq row6980Orientation.signs 8 11 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153 box6980_14_gram22_run24_eq (run_from_eq row6980Orientation.signs 8 3 0x426164515421427042302130321064bab47676536153 box6980_14_gram22_run32_eq (box6980_14_gram22_run40_eq)))))

def box6980_14_gram22 : Tree 12 := .close 43 0x426164515421427042302130321064bab47676536153a651b4516451325165212170a1746153b562b162a5715431703165217421542142302130b586b286b186b1a4a174748351838673875376538153715361533251
private theorem box6980_14_gram22_checked : box6980_14_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram22_run (by decide +kernel)

def box6980_14_gram20 : Tree 12 := .split 2 0x74314031 3 5 (-81447005799335) box6980_14_gram21 box6980_14_gram22
private theorem box6980_14_gram20_checked : box6980_14_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram20_run box6980_14_gram20_left_eq box6980_14_gram20_right_eq box6980_14_gram21_checked box6980_14_gram22_checked

private def box6980_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram19_right.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b56495439172974292716451b4704230b5985498429897859385928591847453954384315431403154214230))).map Grid.toRows)
private def box6980_14_gram23_run0 : Option (Grid 12) := box6980_14_gram23_run0Rows.map Grid.ofRows
private theorem box6980_14_gram23_run0_eq : (box6980_14_gram19_right.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b56495439172974292716451b4704230b5985498429897859385928591847453954384315431403154214230)) = box6980_14_gram23_run0 := by decide +kernel

private def box6980_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram23_run0.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b56495439172974292716451b4704230b59854984298978593859285))).map Grid.toRows)
private def box6980_14_gram23_run8 : Option (Grid 12) := box6980_14_gram23_run8Rows.map Grid.ofRows
private theorem box6980_14_gram23_run8_eq : (box6980_14_gram23_run0.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b56495439172974292716451b4704230b59854984298978593859285)) = box6980_14_gram23_run8 := by decide +kernel

private def box6980_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram23_run8.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b56495439172974292716451))).map Grid.toRows)
private def box6980_14_gram23_run16 : Option (Grid 12) := box6980_14_gram23_run16Rows.map Grid.ofRows
private theorem box6980_14_gram23_run16_eq : (box6980_14_gram23_run8.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b56495439172974292716451)) = box6980_14_gram23_run16 := by decide +kernel

private def box6980_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram23_run16.bind (run row6980Orientation.signs 2 0x21b6b295))).map Grid.toRows)
private def box6980_14_gram23_run24 : Option (Grid 12) := box6980_14_gram23_run24Rows.map Grid.ofRows
private theorem box6980_14_gram23_run24_eq : (box6980_14_gram23_run16.bind (run row6980Orientation.signs 2 0x21b6b295)) = box6980_14_gram23_run24 := by decide +kernel

private theorem box6980_14_gram23_run : box6980_14_gram19_right.bind (run row6980Orientation.signs 26 0x21b6b2959285b194b56495439172974292716451b4704230b5985498429897859385928591847453954384315431403154214230) = box6980_14_gram23_run24 :=
  run_from_eq row6980Orientation.signs 8 18 0x21b6b2959285b194b56495439172974292716451b4704230b5985498429897859385928591847453954384315431403154214230 box6980_14_gram23_run0_eq (run_from_eq row6980Orientation.signs 8 10 0x21b6b2959285b194b56495439172974292716451b4704230b59854984298978593859285 box6980_14_gram23_run8_eq (run_from_eq row6980Orientation.signs 8 2 0x21b6b2959285b194b56495439172974292716451 box6980_14_gram23_run16_eq (box6980_14_gram23_run24_eq)))

def box6980_14_gram23 : Tree 12 := .close 26 0x21b6b2959285b194b56495439172974292716451b4704230b5985498429897859385928591847453954384315431403154214230
private theorem box6980_14_gram23_checked : box6980_14_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram23_run (by decide +kernel)

def box6980_14_gram19 : Tree 12 := .split 22 0xb062938132516521827021703210b28682656153914372518270217051836083867370638753765381537153 3 4 (39433010082225) box6980_14_gram20 box6980_14_gram23
private theorem box6980_14_gram19_checked : box6980_14_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram19_run box6980_14_gram19_left_eq box6980_14_gram19_right_eq box6980_14_gram20_checked box6980_14_gram23_checked

private def box6980_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram18_right.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175a1747483617351738753765371533251))).map Grid.toRows)
private def box6980_14_gram24_run0 : Option (Grid 12) := box6980_14_gram24_run0Rows.map Grid.ofRows
private theorem box6980_14_gram24_run0_eq : (box6980_14_gram18_right.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175a1747483617351738753765371533251)) = box6980_14_gram24_run0 := by decide +kernel

private def box6980_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram24_run0.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175))).map Grid.toRows)
private def box6980_14_gram24_run8 : Option (Grid 12) := box6980_14_gram24_run8Rows.map Grid.ofRows
private theorem box6980_14_gram24_run8_eq : (box6980_14_gram24_run0.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175)) = box6980_14_gram24_run8 := by decide +kernel

private def box6980_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram24_run8.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271))).map Grid.toRows)
private def box6980_14_gram24_run16 : Option (Grid 12) := box6980_14_gram24_run16Rows.map Grid.ofRows
private theorem box6980_14_gram24_run16_eq : (box6980_14_gram24_run8.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271)) = box6980_14_gram24_run16 := by decide +kernel

private def box6980_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram24_run16.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753))).map Grid.toRows)
private def box6980_14_gram24_run24 : Option (Grid 12) := box6980_14_gram24_run24Rows.map Grid.ofRows
private theorem box6980_14_gram24_run24_eq : (box6980_14_gram24_run16.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753)) = box6980_14_gram24_run24 := by decide +kernel

private def box6980_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram24_run24.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786))).map Grid.toRows)
private def box6980_14_gram24_run32 : Option (Grid 12) := box6980_14_gram24_run32Rows.map Grid.ofRows
private theorem box6980_14_gram24_run32_eq : (box6980_14_gram24_run24.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786)) = box6980_14_gram24_run32 := by decide +kernel

private def box6980_14_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram24_run32.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371))).map Grid.toRows)
private def box6980_14_gram24_run40 : Option (Grid 12) := box6980_14_gram24_run40Rows.map Grid.ofRows
private theorem box6980_14_gram24_run40_eq : (box6980_14_gram24_run32.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a1725371)) = box6980_14_gram24_run40 := by decide +kernel

private theorem box6980_14_gram24_run : box6980_14_gram18_right.bind (run row6980Orientation.signs 48 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175a1747483617351738753765371533251) = box6980_14_gram24_run40 :=
  run_from_eq row6980Orientation.signs 8 40 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175a1747483617351738753765371533251 box6980_14_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 32 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175 box6980_14_gram24_run8_eq (run_from_eq row6980Orientation.signs 8 24 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271 box6980_14_gram24_run16_eq (run_from_eq row6980Orientation.signs 8 16 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753 box6980_14_gram24_run24_eq (run_from_eq row6980Orientation.signs 8 8 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786 box6980_14_gram24_run32_eq (box6980_14_gram24_run40_eq)))))

def box6980_14_gram24 : Tree 12 := .close 48 0x21b6b286b1a4867376536153a1725371a261a65172516521b47082702170b786b186b086b076a1747483608386738753765371536153b0626052a5715371a271725170518431503165212130b2868175a1747483617351738753765371533251
private theorem box6980_14_gram24_checked : box6980_14_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram24_run (by decide +kernel)

def box6980_14_gram18 : Tree 12 := .split 14 0x21703210706372518270217072517621217070637251843140317621 3 5 (-74567883048282) box6980_14_gram19 box6980_14_gram24
private theorem box6980_14_gram18_checked : box6980_14_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram18_run box6980_14_gram18_left_eq box6980_14_gram18_right_eq box6980_14_gram19_checked box6980_14_gram24_checked

private def box6980_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram17_right.bind (run row6980Orientation.signs 8 0x5394938453749354847343515431548354738431))).map Grid.toRows)
private def box6980_14_gram25_run0 : Option (Grid 12) := box6980_14_gram25_run0Rows.map Grid.ofRows
private theorem box6980_14_gram25_run0_eq : (box6980_14_gram17_right.bind (run row6980Orientation.signs 8 0x5394938453749354847343515431548354738431)) = box6980_14_gram25_run0 := by decide +kernel

private def box6980_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram25_run0.bind (run row6980Orientation.signs 2 0x53949384))).map Grid.toRows)
private def box6980_14_gram25_run8 : Option (Grid 12) := box6980_14_gram25_run8Rows.map Grid.ofRows
private theorem box6980_14_gram25_run8_eq : (box6980_14_gram25_run0.bind (run row6980Orientation.signs 2 0x53949384)) = box6980_14_gram25_run8 := by decide +kernel

private theorem box6980_14_gram25_run : box6980_14_gram17_right.bind (run row6980Orientation.signs 10 0x5394938453749354847343515431548354738431) = box6980_14_gram25_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5394938453749354847343515431548354738431 box6980_14_gram25_run0_eq (box6980_14_gram25_run8_eq)

def box6980_14_gram25 : Tree 12 := .close 10 0x5394938453749354847343515431548354738431
private theorem box6980_14_gram25_checked : box6980_14_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram25_run (by decide +kernel)

def box6980_14_gram17 : Tree 12 := .split 6 0x421081758753715353715173 3 4 (50087657905741) box6980_14_gram18 box6980_14_gram25
private theorem box6980_14_gram17_checked : box6980_14_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram17_run box6980_14_gram17_left_eq box6980_14_gram17_right_eq box6980_14_gram18_checked box6980_14_gram25_checked

def box6980_14_gram5 : Tree 12 := .split 2 0x64314031 3 5 (-88326128550387) box6980_14_gram6 box6980_14_gram17
private theorem box6980_14_gram5_checked : box6980_14_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram5_run box6980_14_gram5_left_eq box6980_14_gram5_right_eq box6980_14_gram6_checked box6980_14_gram17_checked

private def box6980_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram4_right.bind (run row6980Orientation.signs 3 0x547174304031))).map Grid.toRows)
private def box6980_14_gram26_run0 : Option (Grid 12) := box6980_14_gram26_run0Rows.map Grid.ofRows
private theorem box6980_14_gram26_run0_eq : (box6980_14_gram4_right.bind (run row6980Orientation.signs 3 0x547174304031)) = box6980_14_gram26_run0 := by decide +kernel

private theorem box6980_14_gram26_run : box6980_14_gram4_right.bind (run row6980Orientation.signs 3 0x547174304031) = box6980_14_gram26_run0 :=
  box6980_14_gram26_run0_eq

private def box6980_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram26_run0 0 0 3 5 (-88326128550387) false).map Grid.toRows)
private def box6980_14_gram26_left : Option (Grid 12) := box6980_14_gram26_leftRows.map Grid.ofRows
private theorem box6980_14_gram26_left_eq : splitChild? row6980Orientation.signs box6980_14_gram26_run0 0 0 3 5 (-88326128550387) false = box6980_14_gram26_left := by decide +kernel

private def box6980_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram26_run0 0 0 3 5 (-88326128550387) true).map Grid.toRows)
private def box6980_14_gram26_right : Option (Grid 12) := box6980_14_gram26_rightRows.map Grid.ofRows
private theorem box6980_14_gram26_right_eq : splitChild? row6980Orientation.signs box6980_14_gram26_run0 0 0 3 5 (-88326128550387) true = box6980_14_gram26_right := by decide +kernel

private def box6980_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram26_left.bind (run row6980Orientation.signs 8 0x51835163534154989543843193848153547184315374518381535431))).map Grid.toRows)
private def box6980_14_gram27_run0 : Option (Grid 12) := box6980_14_gram27_run0Rows.map Grid.ofRows
private theorem box6980_14_gram27_run0_eq : (box6980_14_gram26_left.bind (run row6980Orientation.signs 8 0x51835163534154989543843193848153547184315374518381535431)) = box6980_14_gram27_run0 := by decide +kernel

private def box6980_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram27_run0.bind (run row6980Orientation.signs 6 0x518351635341549895438431))).map Grid.toRows)
private def box6980_14_gram27_run8 : Option (Grid 12) := box6980_14_gram27_run8Rows.map Grid.ofRows
private theorem box6980_14_gram27_run8_eq : (box6980_14_gram27_run0.bind (run row6980Orientation.signs 6 0x518351635341549895438431)) = box6980_14_gram27_run8 := by decide +kernel

private theorem box6980_14_gram27_run : box6980_14_gram26_left.bind (run row6980Orientation.signs 14 0x51835163534154989543843193848153547184315374518381535431) = box6980_14_gram27_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x51835163534154989543843193848153547184315374518381535431 box6980_14_gram27_run0_eq (box6980_14_gram27_run8_eq)

def box6980_14_gram27 : Tree 12 := .close 14 0x51835163534154989543843193848153547184315374518381535431
private theorem box6980_14_gram27_checked : box6980_14_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram27_run (by decide +kernel)

private def box6980_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram26_right.bind (run row6980Orientation.signs 2 0x74535431))).map Grid.toRows)
private def box6980_14_gram28_run0 : Option (Grid 12) := box6980_14_gram28_run0Rows.map Grid.ofRows
private theorem box6980_14_gram28_run0_eq : (box6980_14_gram26_right.bind (run row6980Orientation.signs 2 0x74535431)) = box6980_14_gram28_run0 := by decide +kernel

private theorem box6980_14_gram28_run : box6980_14_gram26_right.bind (run row6980Orientation.signs 2 0x74535431) = box6980_14_gram28_run0 :=
  box6980_14_gram28_run0_eq

def box6980_14_gram28 : Tree 12 := .close 2 0x74535431
private theorem box6980_14_gram28_checked : box6980_14_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram28_run (by decide +kernel)

def box6980_14_gram26 : Tree 12 := .split 3 0x547174304031 3 5 (-88326128550387) box6980_14_gram27 box6980_14_gram28
private theorem box6980_14_gram26_checked : box6980_14_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram26_run box6980_14_gram26_left_eq box6980_14_gram26_right_eq box6980_14_gram27_checked box6980_14_gram28_checked

def box6980_14_gram4 : Tree 12 := .split 9 0x518353715183537151835371518353715173 3 4 (71396953552772) box6980_14_gram5 box6980_14_gram26
private theorem box6980_14_gram4_checked : box6980_14_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram4_run box6980_14_gram4_left_eq box6980_14_gram4_right_eq box6980_14_gram5_checked box6980_14_gram26_checked

def box6980_14_gram2 : Tree 12 := .split 0 0x0 3 5 (-126034842414197) box6980_14_gram3 box6980_14_gram4
private theorem box6980_14_gram2_checked : box6980_14_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram2_run box6980_14_gram2_left_eq box6980_14_gram2_right_eq box6980_14_gram3_checked box6980_14_gram4_checked

private def box6980_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_14_gram29_run0 : Option (Grid 12) := box6980_14_gram29_run0Rows.map Grid.ofRows
private theorem box6980_14_gram29_run0_eq : (box6980_14_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_14_gram29_run0 := by decide +kernel

private theorem box6980_14_gram29_run : box6980_14_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_14_gram29_run0 :=
  box6980_14_gram29_run0_eq

def box6980_14_gram29 : Tree 12 := .close 1 0x3041
private theorem box6980_14_gram29_checked : box6980_14_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram29_run (by decide +kernel)

def box6980_14_gram1 : Tree 12 := .split 15 0x706376212130321032612130321032612130326121303210326121303210 3 4 (114015544846834) box6980_14_gram2 box6980_14_gram29
theorem box6980_14_gram1_checked : box6980_14_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram1_run box6980_14_gram1_left_eq box6980_14_gram1_right_eq box6980_14_gram2_checked box6980_14_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
