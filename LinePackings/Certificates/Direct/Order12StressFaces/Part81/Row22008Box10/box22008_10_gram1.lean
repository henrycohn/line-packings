module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.Bounds

/-! # Gram checks for row 22008 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram0_left.bind (run row22008Orientation.signs 15 0x213032102153213032102153321021303210215321303210215321303210))).map Grid.toRows)
private def box22008_10_gram1_run0 : Option (Grid 12) := box22008_10_gram1_run0Rows.map Grid.ofRows
private theorem box22008_10_gram1_run0_eq : (box22008_10_gram0_left.bind (run row22008Orientation.signs 15 0x213032102153213032102153321021303210215321303210215321303210)) = box22008_10_gram1_run0 := by decide +kernel

private theorem box22008_10_gram1_run : box22008_10_gram0_left.bind (run row22008Orientation.signs 15 0x213032102153213032102153321021303210215321303210215321303210) = box22008_10_gram1_run0 :=
  box22008_10_gram1_run0_eq

private def box22008_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram1_run0 0 0 3 11 (-131919912123289) false).map Grid.toRows)
private def box22008_10_gram1_left : Option (Grid 12) := box22008_10_gram1_leftRows.map Grid.ofRows
private theorem box22008_10_gram1_left_eq : splitChild? row22008Orientation.signs box22008_10_gram1_run0 0 0 3 11 (-131919912123289) false = box22008_10_gram1_left := by decide +kernel

private def box22008_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram1_run0 0 0 3 11 (-131919912123289) true).map Grid.toRows)
private def box22008_10_gram1_right : Option (Grid 12) := box22008_10_gram1_rightRows.map Grid.ofRows
private theorem box22008_10_gram1_right_eq : splitChild? row22008Orientation.signs box22008_10_gram1_run0 0 0 3 11 (-131919912123289) true = box22008_10_gram1_right := by decide +kernel

private theorem box22008_10_gram2_run : box22008_10_gram1_left.bind (run row22008Orientation.signs 0 0x0) = box22008_10_gram1_left :=
  run_from_zero row22008Orientation.signs 0 box22008_10_gram1_left

private def box22008_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram1_left 0 0 1 11 (70146479112876) false).map Grid.toRows)
private def box22008_10_gram2_left : Option (Grid 12) := box22008_10_gram2_leftRows.map Grid.ofRows
private theorem box22008_10_gram2_left_eq : splitChild? row22008Orientation.signs box22008_10_gram1_left 0 0 1 11 (70146479112876) false = box22008_10_gram2_left := by decide +kernel

private def box22008_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram1_left 0 0 1 11 (70146479112876) true).map Grid.toRows)
private def box22008_10_gram2_right : Option (Grid 12) := box22008_10_gram2_rightRows.map Grid.ofRows
private theorem box22008_10_gram2_right_eq : splitChild? row22008Orientation.signs box22008_10_gram1_left 0 0 1 11 (70146479112876) true = box22008_10_gram2_right := by decide +kernel

private theorem box22008_10_gram3_run : box22008_10_gram2_left.bind (run row22008Orientation.signs 0 0x0) = box22008_10_gram2_left :=
  run_from_zero row22008Orientation.signs 0 box22008_10_gram2_left

private def box22008_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram2_left 0 0 3 11 (-170255231025965) false).map Grid.toRows)
private def box22008_10_gram3_left : Option (Grid 12) := box22008_10_gram3_leftRows.map Grid.ofRows
private theorem box22008_10_gram3_left_eq : splitChild? row22008Orientation.signs box22008_10_gram2_left 0 0 3 11 (-170255231025965) false = box22008_10_gram3_left := by decide +kernel

private def box22008_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram2_left 0 0 3 11 (-170255231025965) true).map Grid.toRows)
private def box22008_10_gram3_right : Option (Grid 12) := box22008_10_gram3_rightRows.map Grid.ofRows
private theorem box22008_10_gram3_right_eq : splitChild? row22008Orientation.signs box22008_10_gram2_left 0 0 3 11 (-170255231025965) true = box22008_10_gram3_right := by decide +kernel

private def box22008_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram3_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_10_gram4_run0 : Option (Grid 12) := box22008_10_gram4_run0Rows.map Grid.ofRows
private theorem box22008_10_gram4_run0_eq : (box22008_10_gram3_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_10_gram4_run0 := by decide +kernel

private theorem box22008_10_gram4_run : box22008_10_gram3_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_10_gram4_run0 :=
  box22008_10_gram4_run0_eq

def box22008_10_gram4 : Tree 12 := .close 1 0xb031
private theorem box22008_10_gram4_checked : box22008_10_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram4_run (by decide +kernel)

private def box22008_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram3_right.bind (run row22008Orientation.signs 2 0xa5b3a3b8))).map Grid.toRows)
private def box22008_10_gram5_run0 : Option (Grid 12) := box22008_10_gram5_run0Rows.map Grid.ofRows
private theorem box22008_10_gram5_run0_eq : (box22008_10_gram3_right.bind (run row22008Orientation.signs 2 0xa5b3a3b8)) = box22008_10_gram5_run0 := by decide +kernel

private theorem box22008_10_gram5_run : box22008_10_gram3_right.bind (run row22008Orientation.signs 2 0xa5b3a3b8) = box22008_10_gram5_run0 :=
  box22008_10_gram5_run0_eq

private def box22008_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram5_run0 0 0 1 11 (48367320298667) false).map Grid.toRows)
private def box22008_10_gram5_left : Option (Grid 12) := box22008_10_gram5_leftRows.map Grid.ofRows
private theorem box22008_10_gram5_left_eq : splitChild? row22008Orientation.signs box22008_10_gram5_run0 0 0 1 11 (48367320298667) false = box22008_10_gram5_left := by decide +kernel

private def box22008_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram5_run0 0 0 1 11 (48367320298667) true).map Grid.toRows)
private def box22008_10_gram5_right : Option (Grid 12) := box22008_10_gram5_rightRows.map Grid.ofRows
private theorem box22008_10_gram5_right_eq : splitChild? row22008Orientation.signs box22008_10_gram5_run0 0 0 1 11 (48367320298667) true = box22008_10_gram5_right := by decide +kernel

private def box22008_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram5_left.bind (run row22008Orientation.signs 3 0xa2b5a1b5b251))).map Grid.toRows)
private def box22008_10_gram6_run0 : Option (Grid 12) := box22008_10_gram6_run0Rows.map Grid.ofRows
private theorem box22008_10_gram6_run0_eq : (box22008_10_gram5_left.bind (run row22008Orientation.signs 3 0xa2b5a1b5b251)) = box22008_10_gram6_run0 := by decide +kernel

private theorem box22008_10_gram6_run : box22008_10_gram5_left.bind (run row22008Orientation.signs 3 0xa2b5a1b5b251) = box22008_10_gram6_run0 :=
  box22008_10_gram6_run0_eq

private def box22008_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram6_run0 0 0 3 11 (-151087571574627) false).map Grid.toRows)
private def box22008_10_gram6_left : Option (Grid 12) := box22008_10_gram6_leftRows.map Grid.ofRows
private theorem box22008_10_gram6_left_eq : splitChild? row22008Orientation.signs box22008_10_gram6_run0 0 0 3 11 (-151087571574627) false = box22008_10_gram6_left := by decide +kernel

private def box22008_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram6_run0 0 0 3 11 (-151087571574627) true).map Grid.toRows)
private def box22008_10_gram6_right : Option (Grid 12) := box22008_10_gram6_rightRows.map Grid.ofRows
private theorem box22008_10_gram6_right_eq : splitChild? row22008Orientation.signs box22008_10_gram6_run0 0 0 3 11 (-151087571574627) true = box22008_10_gram6_right := by decide +kernel

private def box22008_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram6_left.bind (run row22008Orientation.signs 16 0xa2b3a9b8a1b8a09898a39183a253215321303210a3b898b3a0b3b083215353b1))).map Grid.toRows)
private def box22008_10_gram7_run0 : Option (Grid 12) := box22008_10_gram7_run0Rows.map Grid.ofRows
private theorem box22008_10_gram7_run0_eq : (box22008_10_gram6_left.bind (run row22008Orientation.signs 16 0xa2b3a9b8a1b8a09898a39183a253215321303210a3b898b3a0b3b083215353b1)) = box22008_10_gram7_run0 := by decide +kernel

private theorem box22008_10_gram7_run : box22008_10_gram6_left.bind (run row22008Orientation.signs 16 0xa2b3a9b8a1b8a09898a39183a253215321303210a3b898b3a0b3b083215353b1) = box22008_10_gram7_run0 :=
  box22008_10_gram7_run0_eq

private def box22008_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram7_run0 0 0 1 11 (37477740891562) false).map Grid.toRows)
private def box22008_10_gram7_left : Option (Grid 12) := box22008_10_gram7_leftRows.map Grid.ofRows
private theorem box22008_10_gram7_left_eq : splitChild? row22008Orientation.signs box22008_10_gram7_run0 0 0 1 11 (37477740891562) false = box22008_10_gram7_left := by decide +kernel

private def box22008_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram7_run0 0 0 1 11 (37477740891562) true).map Grid.toRows)
private def box22008_10_gram7_right : Option (Grid 12) := box22008_10_gram7_rightRows.map Grid.ofRows
private theorem box22008_10_gram7_right_eq : splitChild? row22008Orientation.signs box22008_10_gram7_run0 0 0 1 11 (37477740891562) true = box22008_10_gram7_right := by decide +kernel

private def box22008_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram7_left.bind (run row22008Orientation.signs 22 0xa16461b0b690a690a0b390a3b083a083b052b251a0518031502121303210a1b881b52153a5b153b121303210))).map Grid.toRows)
private def box22008_10_gram8_run0 : Option (Grid 12) := box22008_10_gram8_run0Rows.map Grid.ofRows
private theorem box22008_10_gram8_run0_eq : (box22008_10_gram7_left.bind (run row22008Orientation.signs 22 0xa16461b0b690a690a0b390a3b083a083b052b251a0518031502121303210a1b881b52153a5b153b121303210)) = box22008_10_gram8_run0 := by decide +kernel

private theorem box22008_10_gram8_run : box22008_10_gram7_left.bind (run row22008Orientation.signs 22 0xa16461b0b690a690a0b390a3b083a083b052b251a0518031502121303210a1b881b52153a5b153b121303210) = box22008_10_gram8_run0 :=
  box22008_10_gram8_run0_eq

def box22008_10_gram8 : Tree 12 := .close 22 0xa16461b0b690a690a0b390a3b083a083b052b251a0518031502121303210a1b881b52153a5b153b121303210
private theorem box22008_10_gram8_checked : box22008_10_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram8_run (by decide +kernel)

private def box22008_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram7_right.bind (run row22008Orientation.signs 32 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a042a0b1b051a0514051502121303210a1b8a2b38193a25321535432a5b1b251503143212130321091b3215343a254b153b1b031))).map Grid.toRows)
private def box22008_10_gram9_run0 : Option (Grid 12) := box22008_10_gram9_run0Rows.map Grid.ofRows
private theorem box22008_10_gram9_run0_eq : (box22008_10_gram7_right.bind (run row22008Orientation.signs 32 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a042a0b1b051a0514051502121303210a1b8a2b38193a25321535432a5b1b251503143212130321091b3215343a254b153b1b031)) = box22008_10_gram9_run0 := by decide +kernel

private def box22008_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram9_run0.bind (run row22008Orientation.signs 8 0x91a4a194a16494a343a2432161b094a0))).map Grid.toRows)
private def box22008_10_gram9_run32 : Option (Grid 12) := box22008_10_gram9_run32Rows.map Grid.ofRows
private theorem box22008_10_gram9_run32_eq : (box22008_10_gram9_run0.bind (run row22008Orientation.signs 8 0x91a4a194a16494a343a2432161b094a0)) = box22008_10_gram9_run32 := by decide +kernel

private theorem box22008_10_gram9_run : box22008_10_gram7_right.bind (run row22008Orientation.signs 40 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a042a0b1b051a0514051502121303210a1b8a2b38193a25321535432a5b1b251503143212130321091b3215343a254b153b1b031) = box22008_10_gram9_run32 :=
  run_from_eq row22008Orientation.signs 32 8 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a042a0b1b051a0514051502121303210a1b8a2b38193a25321535432a5b1b251503143212130321091b3215343a254b153b1b031 box22008_10_gram9_run0_eq (box22008_10_gram9_run32_eq)

def box22008_10_gram9 : Tree 12 := .close 40 0x91a4a194a16494a343a2432161b094a0b690a69094602130321090a3a042a0b1b051a0514051502121303210a1b8a2b38193a25321535432a5b1b251503143212130321091b3215343a254b153b1b031
private theorem box22008_10_gram9_checked : box22008_10_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram9_run (by decide +kernel)

def box22008_10_gram7 : Tree 12 := .split 16 0xa2b3a9b8a1b8a09898a39183a253215321303210a3b898b3a0b3b083215353b1 1 11 (37477740891562) box22008_10_gram8 box22008_10_gram9
private theorem box22008_10_gram7_checked : box22008_10_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram7_run box22008_10_gram7_left_eq box22008_10_gram7_right_eq box22008_10_gram8_checked box22008_10_gram9_checked

private def box22008_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_10_gram10_run0 : Option (Grid 12) := box22008_10_gram10_run0Rows.map Grid.ofRows
private theorem box22008_10_gram10_run0_eq : (box22008_10_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_10_gram10_run0 := by decide +kernel

private theorem box22008_10_gram10_run : box22008_10_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_10_gram10_run0 :=
  box22008_10_gram10_run0_eq

private def box22008_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram10_run0 0 0 1 11 (37477740891562) false).map Grid.toRows)
private def box22008_10_gram10_left : Option (Grid 12) := box22008_10_gram10_leftRows.map Grid.ofRows
private theorem box22008_10_gram10_left_eq : splitChild? row22008Orientation.signs box22008_10_gram10_run0 0 0 1 11 (37477740891562) false = box22008_10_gram10_left := by decide +kernel

private def box22008_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram10_run0 0 0 1 11 (37477740891562) true).map Grid.toRows)
private def box22008_10_gram10_right : Option (Grid 12) := box22008_10_gram10_rightRows.map Grid.ofRows
private theorem box22008_10_gram10_right_eq : splitChild? row22008Orientation.signs box22008_10_gram10_run0 0 0 1 11 (37477740891562) true = box22008_10_gram10_right := by decide +kernel

private def box22008_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram10_left.bind (run row22008Orientation.signs 14 0xa490946090a3a083a0b140b1b4a1b0818031a1b8a1b581b581b3b031))).map Grid.toRows)
private def box22008_10_gram11_run0 : Option (Grid 12) := box22008_10_gram11_run0Rows.map Grid.ofRows
private theorem box22008_10_gram11_run0_eq : (box22008_10_gram10_left.bind (run row22008Orientation.signs 14 0xa490946090a3a083a0b140b1b4a1b0818031a1b8a1b581b581b3b031)) = box22008_10_gram11_run0 := by decide +kernel

private theorem box22008_10_gram11_run : box22008_10_gram10_left.bind (run row22008Orientation.signs 14 0xa490946090a3a083a0b140b1b4a1b0818031a1b8a1b581b581b3b031) = box22008_10_gram11_run0 :=
  box22008_10_gram11_run0_eq

def box22008_10_gram11 : Tree 12 := .close 14 0xa490946090a3a083a0b140b1b4a1b0818031a1b8a1b581b581b3b031
private theorem box22008_10_gram11_checked : box22008_10_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram11_run (by decide +kernel)

private def box22008_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram10_right.bind (run row22008Orientation.signs 4 0xa051a5b1b4a1a1b8))).map Grid.toRows)
private def box22008_10_gram12_run0 : Option (Grid 12) := box22008_10_gram12_run0Rows.map Grid.ofRows
private theorem box22008_10_gram12_run0_eq : (box22008_10_gram10_right.bind (run row22008Orientation.signs 4 0xa051a5b1b4a1a1b8)) = box22008_10_gram12_run0 := by decide +kernel

private theorem box22008_10_gram12_run : box22008_10_gram10_right.bind (run row22008Orientation.signs 4 0xa051a5b1b4a1a1b8) = box22008_10_gram12_run0 :=
  box22008_10_gram12_run0_eq

private def box22008_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram12_run0 0 0 3 11 (-141503741848958) false).map Grid.toRows)
private def box22008_10_gram12_left : Option (Grid 12) := box22008_10_gram12_leftRows.map Grid.ofRows
private theorem box22008_10_gram12_left_eq : splitChild? row22008Orientation.signs box22008_10_gram12_run0 0 0 3 11 (-141503741848958) false = box22008_10_gram12_left := by decide +kernel

private def box22008_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram12_run0 0 0 3 11 (-141503741848958) true).map Grid.toRows)
private def box22008_10_gram12_right : Option (Grid 12) := box22008_10_gram12_rightRows.map Grid.ofRows
private theorem box22008_10_gram12_right_eq : splitChild? row22008Orientation.signs box22008_10_gram12_run0 0 0 3 11 (-141503741848958) true = box22008_10_gram12_right := by decide +kernel

private def box22008_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram12_left.bind (run row22008Orientation.signs 12 0xa1b8a9b3a19381939183b083a9b8a3b898b391b380b1b031))).map Grid.toRows)
private def box22008_10_gram13_run0 : Option (Grid 12) := box22008_10_gram13_run0Rows.map Grid.ofRows
private theorem box22008_10_gram13_run0_eq : (box22008_10_gram12_left.bind (run row22008Orientation.signs 12 0xa1b8a9b3a19381939183b083a9b8a3b898b391b380b1b031)) = box22008_10_gram13_run0 := by decide +kernel

private theorem box22008_10_gram13_run : box22008_10_gram12_left.bind (run row22008Orientation.signs 12 0xa1b8a9b3a19381939183b083a9b8a3b898b391b380b1b031) = box22008_10_gram13_run0 :=
  box22008_10_gram13_run0_eq

private def box22008_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram13_run0 0 0 1 11 (42922530595114) false).map Grid.toRows)
private def box22008_10_gram13_left : Option (Grid 12) := box22008_10_gram13_leftRows.map Grid.ofRows
private theorem box22008_10_gram13_left_eq : splitChild? row22008Orientation.signs box22008_10_gram13_run0 0 0 1 11 (42922530595114) false = box22008_10_gram13_left := by decide +kernel

private def box22008_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram13_run0 0 0 1 11 (42922530595114) true).map Grid.toRows)
private def box22008_10_gram13_right : Option (Grid 12) := box22008_10_gram13_rightRows.map Grid.ofRows
private theorem box22008_10_gram13_right_eq : splitChild? row22008Orientation.signs box22008_10_gram13_run0 0 0 1 11 (42922530595114) true = box22008_10_gram13_right := by decide +kernel

private def box22008_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram13_left.bind (run row22008Orientation.signs 16 0x906490a3a042a0b140b1b4a094a0a1b5a0b390a3a25353b1a0b140b1b4a1b031))).map Grid.toRows)
private def box22008_10_gram14_run0 : Option (Grid 12) := box22008_10_gram14_run0Rows.map Grid.ofRows
private theorem box22008_10_gram14_run0_eq : (box22008_10_gram13_left.bind (run row22008Orientation.signs 16 0x906490a3a042a0b140b1b4a094a0a1b5a0b390a3a25353b1a0b140b1b4a1b031)) = box22008_10_gram14_run0 := by decide +kernel

private theorem box22008_10_gram14_run : box22008_10_gram13_left.bind (run row22008Orientation.signs 16 0x906490a3a042a0b140b1b4a094a0a1b5a0b390a3a25353b1a0b140b1b4a1b031) = box22008_10_gram14_run0 :=
  box22008_10_gram14_run0_eq

def box22008_10_gram14 : Tree 12 := .close 16 0x906490a3a042a0b140b1b4a094a0a1b5a0b390a3a25353b1a0b140b1b4a1b031
private theorem box22008_10_gram14_checked : box22008_10_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram14_run (by decide +kernel)

private def box22008_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram13_right.bind (run row22008Orientation.signs 15 0xa16461b0b690a690a094a0b390a3a0b1a0519460908380b150b140b1b031))).map Grid.toRows)
private def box22008_10_gram15_run0 : Option (Grid 12) := box22008_10_gram15_run0Rows.map Grid.ofRows
private theorem box22008_10_gram15_run0_eq : (box22008_10_gram13_right.bind (run row22008Orientation.signs 15 0xa16461b0b690a690a094a0b390a3a0b1a0519460908380b150b140b1b031)) = box22008_10_gram15_run0 := by decide +kernel

private theorem box22008_10_gram15_run : box22008_10_gram13_right.bind (run row22008Orientation.signs 15 0xa16461b0b690a690a094a0b390a3a0b1a0519460908380b150b140b1b031) = box22008_10_gram15_run0 :=
  box22008_10_gram15_run0_eq

def box22008_10_gram15 : Tree 12 := .close 15 0xa16461b0b690a690a094a0b390a3a0b1a0519460908380b150b140b1b031
private theorem box22008_10_gram15_checked : box22008_10_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram15_run (by decide +kernel)

def box22008_10_gram13 : Tree 12 := .split 12 0xa1b8a9b3a19381939183b083a9b8a3b898b391b380b1b031 1 11 (42922530595114) box22008_10_gram14 box22008_10_gram15
private theorem box22008_10_gram13_checked : box22008_10_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram13_run box22008_10_gram13_left_eq box22008_10_gram13_right_eq box22008_10_gram14_checked box22008_10_gram15_checked

private def box22008_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram12_right.bind (run row22008Orientation.signs 23 0xa49343a243b1439194a0b490946091b3a0b39083a25380b140b1b4a094a0a9b8a3b891b898b381b3a0b3a0b1b031))).map Grid.toRows)
private def box22008_10_gram16_run0 : Option (Grid 12) := box22008_10_gram16_run0Rows.map Grid.ofRows
private theorem box22008_10_gram16_run0_eq : (box22008_10_gram12_right.bind (run row22008Orientation.signs 23 0xa49343a243b1439194a0b490946091b3a0b39083a25380b140b1b4a094a0a9b8a3b891b898b381b3a0b3a0b1b031)) = box22008_10_gram16_run0 := by decide +kernel

private theorem box22008_10_gram16_run : box22008_10_gram12_right.bind (run row22008Orientation.signs 23 0xa49343a243b1439194a0b490946091b3a0b39083a25380b140b1b4a094a0a9b8a3b891b898b381b3a0b3a0b1b031) = box22008_10_gram16_run0 :=
  box22008_10_gram16_run0_eq

def box22008_10_gram16 : Tree 12 := .close 23 0xa49343a243b1439194a0b490946091b3a0b39083a25380b140b1b4a094a0a9b8a3b891b898b381b3a0b3a0b1b031
private theorem box22008_10_gram16_checked : box22008_10_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram16_run (by decide +kernel)

def box22008_10_gram12 : Tree 12 := .split 4 0xa051a5b1b4a1a1b8 3 11 (-141503741848958) box22008_10_gram13 box22008_10_gram16
private theorem box22008_10_gram12_checked : box22008_10_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram12_run box22008_10_gram12_left_eq box22008_10_gram12_right_eq box22008_10_gram13_checked box22008_10_gram16_checked

def box22008_10_gram10 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (37477740891562) box22008_10_gram11 box22008_10_gram12
private theorem box22008_10_gram10_checked : box22008_10_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram10_run box22008_10_gram10_left_eq box22008_10_gram10_right_eq box22008_10_gram11_checked box22008_10_gram12_checked

def box22008_10_gram6 : Tree 12 := .split 3 0xa2b5a1b5b251 3 11 (-151087571574627) box22008_10_gram7 box22008_10_gram10
private theorem box22008_10_gram6_checked : box22008_10_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram6_run box22008_10_gram6_left_eq box22008_10_gram6_right_eq box22008_10_gram7_checked box22008_10_gram10_checked

private def box22008_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251))).map Grid.toRows)
private def box22008_10_gram17_run0 : Option (Grid 12) := box22008_10_gram17_run0Rows.map Grid.ofRows
private theorem box22008_10_gram17_run0_eq : (box22008_10_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251)) = box22008_10_gram17_run0 := by decide +kernel

private theorem box22008_10_gram17_run : box22008_10_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251) = box22008_10_gram17_run0 :=
  box22008_10_gram17_run0_eq

private def box22008_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram17_run0 0 0 3 11 (-151087571574627) false).map Grid.toRows)
private def box22008_10_gram17_left : Option (Grid 12) := box22008_10_gram17_leftRows.map Grid.ofRows
private theorem box22008_10_gram17_left_eq : splitChild? row22008Orientation.signs box22008_10_gram17_run0 0 0 3 11 (-151087571574627) false = box22008_10_gram17_left := by decide +kernel

private def box22008_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram17_run0 0 0 3 11 (-151087571574627) true).map Grid.toRows)
private def box22008_10_gram17_right : Option (Grid 12) := box22008_10_gram17_rightRows.map Grid.ofRows
private theorem box22008_10_gram17_right_eq : splitChild? row22008Orientation.signs box22008_10_gram17_run0 0 0 3 11 (-151087571574627) true = box22008_10_gram17_right := by decide +kernel

private def box22008_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram17_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_10_gram18_run0 : Option (Grid 12) := box22008_10_gram18_run0Rows.map Grid.ofRows
private theorem box22008_10_gram18_run0_eq : (box22008_10_gram17_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_10_gram18_run0 := by decide +kernel

private theorem box22008_10_gram18_run : box22008_10_gram17_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_10_gram18_run0 :=
  box22008_10_gram18_run0_eq

def box22008_10_gram18 : Tree 12 := .close 1 0xb031
private theorem box22008_10_gram18_checked : box22008_10_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram18_run (by decide +kernel)

private def box22008_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram17_right.bind (run row22008Orientation.signs 3 0xa3b898b3b083))).map Grid.toRows)
private def box22008_10_gram19_run0 : Option (Grid 12) := box22008_10_gram19_run0Rows.map Grid.ofRows
private theorem box22008_10_gram19_run0_eq : (box22008_10_gram17_right.bind (run row22008Orientation.signs 3 0xa3b898b3b083)) = box22008_10_gram19_run0 := by decide +kernel

private theorem box22008_10_gram19_run : box22008_10_gram17_right.bind (run row22008Orientation.signs 3 0xa3b898b3b083) = box22008_10_gram19_run0 :=
  box22008_10_gram19_run0_eq

private def box22008_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram19_run0 0 0 1 11 (59256899705771) false).map Grid.toRows)
private def box22008_10_gram19_left : Option (Grid 12) := box22008_10_gram19_leftRows.map Grid.ofRows
private theorem box22008_10_gram19_left_eq : splitChild? row22008Orientation.signs box22008_10_gram19_run0 0 0 1 11 (59256899705771) false = box22008_10_gram19_left := by decide +kernel

private def box22008_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram19_run0 0 0 1 11 (59256899705771) true).map Grid.toRows)
private def box22008_10_gram19_right : Option (Grid 12) := box22008_10_gram19_rightRows.map Grid.ofRows
private theorem box22008_10_gram19_right_eq : splitChild? row22008Orientation.signs box22008_10_gram19_run0 0 0 1 11 (59256899705771) true = box22008_10_gram19_right := by decide +kernel

private def box22008_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram19_left.bind (run row22008Orientation.signs 7 0xb08380b1b4a1a1b8b08380b1b031))).map Grid.toRows)
private def box22008_10_gram20_run0 : Option (Grid 12) := box22008_10_gram20_run0Rows.map Grid.ofRows
private theorem box22008_10_gram20_run0_eq : (box22008_10_gram19_left.bind (run row22008Orientation.signs 7 0xb08380b1b4a1a1b8b08380b1b031)) = box22008_10_gram20_run0 := by decide +kernel

private theorem box22008_10_gram20_run : box22008_10_gram19_left.bind (run row22008Orientation.signs 7 0xb08380b1b4a1a1b8b08380b1b031) = box22008_10_gram20_run0 :=
  box22008_10_gram20_run0_eq

private def box22008_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram20_run0 0 0 3 11 (-141503741848958) false).map Grid.toRows)
private def box22008_10_gram20_left : Option (Grid 12) := box22008_10_gram20_leftRows.map Grid.ofRows
private theorem box22008_10_gram20_left_eq : splitChild? row22008Orientation.signs box22008_10_gram20_run0 0 0 3 11 (-141503741848958) false = box22008_10_gram20_left := by decide +kernel

private def box22008_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram20_run0 0 0 3 11 (-141503741848958) true).map Grid.toRows)
private def box22008_10_gram20_right : Option (Grid 12) := box22008_10_gram20_rightRows.map Grid.ofRows
private theorem box22008_10_gram20_right_eq : splitChild? row22008Orientation.signs box22008_10_gram20_run0 0 0 3 11 (-141503741848958) true = box22008_10_gram20_right := by decide +kernel

private def box22008_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram20_left.bind (run row22008Orientation.signs 23 0x91a4a16461b0b690a690946090a39183a08340b1b4a0a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031))).map Grid.toRows)
private def box22008_10_gram21_run0 : Option (Grid 12) := box22008_10_gram21_run0Rows.map Grid.ofRows
private theorem box22008_10_gram21_run0_eq : (box22008_10_gram20_left.bind (run row22008Orientation.signs 23 0x91a4a16461b0b690a690946090a39183a08340b1b4a0a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031)) = box22008_10_gram21_run0 := by decide +kernel

private theorem box22008_10_gram21_run : box22008_10_gram20_left.bind (run row22008Orientation.signs 23 0x91a4a16461b0b690a690946090a39183a08340b1b4a0a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031) = box22008_10_gram21_run0 :=
  box22008_10_gram21_run0_eq

def box22008_10_gram21 : Tree 12 := .close 23 0x91a4a16461b0b690a690946090a39183a08340b1b4a0a9b8a3b8a098a9b398b391b3a0b380b3b083908380b1b031
private theorem box22008_10_gram21_checked : box22008_10_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram21_run (by decide +kernel)

private def box22008_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram20_right.bind (run row22008Orientation.signs 11 0xb083a0918091a19381939183a083a9b8a3b898b391b3))).map Grid.toRows)
private def box22008_10_gram22_run0 : Option (Grid 12) := box22008_10_gram22_run0Rows.map Grid.ofRows
private theorem box22008_10_gram22_run0_eq : (box22008_10_gram20_right.bind (run row22008Orientation.signs 11 0xb083a0918091a19381939183a083a9b8a3b898b391b3)) = box22008_10_gram22_run0 := by decide +kernel

private theorem box22008_10_gram22_run : box22008_10_gram20_right.bind (run row22008Orientation.signs 11 0xb083a0918091a19381939183a083a9b8a3b898b391b3) = box22008_10_gram22_run0 :=
  box22008_10_gram22_run0_eq

private def box22008_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram22_run0 0 0 1 11 (53812110002219) false).map Grid.toRows)
private def box22008_10_gram22_left : Option (Grid 12) := box22008_10_gram22_leftRows.map Grid.ofRows
private theorem box22008_10_gram22_left_eq : splitChild? row22008Orientation.signs box22008_10_gram22_run0 0 0 1 11 (53812110002219) false = box22008_10_gram22_left := by decide +kernel

private def box22008_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram22_run0 0 0 1 11 (53812110002219) true).map Grid.toRows)
private def box22008_10_gram22_right : Option (Grid 12) := box22008_10_gram22_rightRows.map Grid.ofRows
private theorem box22008_10_gram22_right_eq : splitChild? row22008Orientation.signs box22008_10_gram22_run0 0 0 1 11 (53812110002219) true = box22008_10_gram22_right := by decide +kernel

private def box22008_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram22_left.bind (run row22008Orientation.signs 13 0xa09490a340b1b4a094a0b4909460a0b390a3a0b140b1b4a1b031))).map Grid.toRows)
private def box22008_10_gram23_run0 : Option (Grid 12) := box22008_10_gram23_run0Rows.map Grid.ofRows
private theorem box22008_10_gram23_run0_eq : (box22008_10_gram22_left.bind (run row22008Orientation.signs 13 0xa09490a340b1b4a094a0b4909460a0b390a3a0b140b1b4a1b031)) = box22008_10_gram23_run0 := by decide +kernel

private theorem box22008_10_gram23_run : box22008_10_gram22_left.bind (run row22008Orientation.signs 13 0xa09490a340b1b4a094a0b4909460a0b390a3a0b140b1b4a1b031) = box22008_10_gram23_run0 :=
  box22008_10_gram23_run0_eq

def box22008_10_gram23 : Tree 12 := .close 13 0xa09490a340b1b4a094a0b4909460a0b390a3a0b140b1b4a1b031
private theorem box22008_10_gram23_checked : box22008_10_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram23_run (by decide +kernel)

private def box22008_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram22_right.bind (run row22008Orientation.signs 29 0x3120219691a461a4a16492a3a253a5b161b094a0b690a6909460a094a0b39083a0b194603210a1b8a098a1b391b380b39083215353b180b1b031))).map Grid.toRows)
private def box22008_10_gram24_run0 : Option (Grid 12) := box22008_10_gram24_run0Rows.map Grid.ofRows
private theorem box22008_10_gram24_run0_eq : (box22008_10_gram22_right.bind (run row22008Orientation.signs 29 0x3120219691a461a4a16492a3a253a5b161b094a0b690a6909460a094a0b39083a0b194603210a1b8a098a1b391b380b39083215353b180b1b031)) = box22008_10_gram24_run0 := by decide +kernel

private theorem box22008_10_gram24_run : box22008_10_gram22_right.bind (run row22008Orientation.signs 29 0x3120219691a461a4a16492a3a253a5b161b094a0b690a6909460a094a0b39083a0b194603210a1b8a098a1b391b380b39083215353b180b1b031) = box22008_10_gram24_run0 :=
  box22008_10_gram24_run0_eq

def box22008_10_gram24 : Tree 12 := .close 29 0x3120219691a461a4a16492a3a253a5b161b094a0b690a6909460a094a0b39083a0b194603210a1b8a098a1b391b380b39083215353b180b1b031
private theorem box22008_10_gram24_checked : box22008_10_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram24_run (by decide +kernel)

def box22008_10_gram22 : Tree 12 := .split 11 0xb083a0918091a19381939183a083a9b8a3b898b391b3 1 11 (53812110002219) box22008_10_gram23 box22008_10_gram24
private theorem box22008_10_gram22_checked : box22008_10_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram22_run box22008_10_gram22_left_eq box22008_10_gram22_right_eq box22008_10_gram23_checked box22008_10_gram24_checked

def box22008_10_gram20 : Tree 12 := .split 7 0xb08380b1b4a1a1b8b08380b1b031 3 11 (-141503741848958) box22008_10_gram21 box22008_10_gram22
private theorem box22008_10_gram20_checked : box22008_10_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram20_run box22008_10_gram20_left_eq box22008_10_gram20_right_eq box22008_10_gram21_checked box22008_10_gram22_checked

private def box22008_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram19_right.bind (run row22008Orientation.signs 5 0xa5b1a1b880b1b251b031))).map Grid.toRows)
private def box22008_10_gram25_run0 : Option (Grid 12) := box22008_10_gram25_run0Rows.map Grid.ofRows
private theorem box22008_10_gram25_run0_eq : (box22008_10_gram19_right.bind (run row22008Orientation.signs 5 0xa5b1a1b880b1b251b031)) = box22008_10_gram25_run0 := by decide +kernel

private theorem box22008_10_gram25_run : box22008_10_gram19_right.bind (run row22008Orientation.signs 5 0xa5b1a1b880b1b251b031) = box22008_10_gram25_run0 :=
  box22008_10_gram25_run0_eq

private def box22008_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram25_run0 0 0 3 11 (-141503741848958) false).map Grid.toRows)
private def box22008_10_gram25_left : Option (Grid 12) := box22008_10_gram25_leftRows.map Grid.ofRows
private theorem box22008_10_gram25_left_eq : splitChild? row22008Orientation.signs box22008_10_gram25_run0 0 0 3 11 (-141503741848958) false = box22008_10_gram25_left := by decide +kernel

private def box22008_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram25_run0 0 0 3 11 (-141503741848958) true).map Grid.toRows)
private def box22008_10_gram25_right : Option (Grid 12) := box22008_10_gram25_rightRows.map Grid.ofRows
private theorem box22008_10_gram25_right_eq : splitChild? row22008Orientation.signs box22008_10_gram25_run0 0 0 3 11 (-141503741848958) true = box22008_10_gram25_right := by decide +kernel

private def box22008_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram25_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_10_gram26_run0 : Option (Grid 12) := box22008_10_gram26_run0Rows.map Grid.ofRows
private theorem box22008_10_gram26_run0_eq : (box22008_10_gram25_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_10_gram26_run0 := by decide +kernel

private theorem box22008_10_gram26_run : box22008_10_gram25_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_10_gram26_run0 :=
  box22008_10_gram26_run0_eq

def box22008_10_gram26 : Tree 12 := .close 1 0xb031
private theorem box22008_10_gram26_checked : box22008_10_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram26_run (by decide +kernel)

private def box22008_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram25_right.bind (run row22008Orientation.signs 32 0xa24343a1a231432143a021303210219691a461a4a194a094a16492a361b094a0b690a6909460a1b8a2b3a0b381939183a0839083a253a9b8a3b843b898b391b380b3b083))).map Grid.toRows)
private def box22008_10_gram27_run0 : Option (Grid 12) := box22008_10_gram27_run0Rows.map Grid.ofRows
private theorem box22008_10_gram27_run0_eq : (box22008_10_gram25_right.bind (run row22008Orientation.signs 32 0xa24343a1a231432143a021303210219691a461a4a194a094a16492a361b094a0b690a6909460a1b8a2b3a0b381939183a0839083a253a9b8a3b843b898b391b380b3b083)) = box22008_10_gram27_run0 := by decide +kernel

private def box22008_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram27_run0.bind (run row22008Orientation.signs 2 0xa24343a1))).map Grid.toRows)
private def box22008_10_gram27_run32 : Option (Grid 12) := box22008_10_gram27_run32Rows.map Grid.ofRows
private theorem box22008_10_gram27_run32_eq : (box22008_10_gram27_run0.bind (run row22008Orientation.signs 2 0xa24343a1)) = box22008_10_gram27_run32 := by decide +kernel

private theorem box22008_10_gram27_run : box22008_10_gram25_right.bind (run row22008Orientation.signs 34 0xa24343a1a231432143a021303210219691a461a4a194a094a16492a361b094a0b690a6909460a1b8a2b3a0b381939183a0839083a253a9b8a3b843b898b391b380b3b083) = box22008_10_gram27_run32 :=
  run_from_eq row22008Orientation.signs 32 2 0xa24343a1a231432143a021303210219691a461a4a194a094a16492a361b094a0b690a6909460a1b8a2b3a0b381939183a0839083a253a9b8a3b843b898b391b380b3b083 box22008_10_gram27_run0_eq (box22008_10_gram27_run32_eq)

def box22008_10_gram27 : Tree 12 := .close 34 0xa24343a1a231432143a021303210219691a461a4a194a094a16492a361b094a0b690a6909460a1b8a2b3a0b381939183a0839083a253a9b8a3b843b898b391b380b3b083
private theorem box22008_10_gram27_checked : box22008_10_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram27_run (by decide +kernel)

def box22008_10_gram25 : Tree 12 := .split 5 0xa5b1a1b880b1b251b031 3 11 (-141503741848958) box22008_10_gram26 box22008_10_gram27
private theorem box22008_10_gram25_checked : box22008_10_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram25_run box22008_10_gram25_left_eq box22008_10_gram25_right_eq box22008_10_gram26_checked box22008_10_gram27_checked

def box22008_10_gram19 : Tree 12 := .split 3 0xa3b898b3b083 1 11 (59256899705771) box22008_10_gram20 box22008_10_gram25
private theorem box22008_10_gram19_checked : box22008_10_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram19_run box22008_10_gram19_left_eq box22008_10_gram19_right_eq box22008_10_gram20_checked box22008_10_gram25_checked

def box22008_10_gram17 : Tree 12 := .split 2 0xa2b5b251 3 11 (-151087571574627) box22008_10_gram18 box22008_10_gram19
private theorem box22008_10_gram17_checked : box22008_10_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram17_run box22008_10_gram17_left_eq box22008_10_gram17_right_eq box22008_10_gram18_checked box22008_10_gram19_checked

def box22008_10_gram5 : Tree 12 := .split 2 0xa5b3a3b8 1 11 (48367320298667) box22008_10_gram6 box22008_10_gram17
private theorem box22008_10_gram5_checked : box22008_10_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram5_run box22008_10_gram5_left_eq box22008_10_gram5_right_eq box22008_10_gram6_checked box22008_10_gram17_checked

def box22008_10_gram3 : Tree 12 := .split 0 0x0 3 11 (-170255231025965) box22008_10_gram4 box22008_10_gram5
private theorem box22008_10_gram3_checked : box22008_10_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram3_run box22008_10_gram3_left_eq box22008_10_gram3_right_eq box22008_10_gram4_checked box22008_10_gram5_checked

private def box22008_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram2_right.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_10_gram28_run0 : Option (Grid 12) := box22008_10_gram28_run0Rows.map Grid.ofRows
private theorem box22008_10_gram28_run0_eq : (box22008_10_gram2_right.bind (run row22008Orientation.signs 1 0xb031)) = box22008_10_gram28_run0 := by decide +kernel

private theorem box22008_10_gram28_run : box22008_10_gram2_right.bind (run row22008Orientation.signs 1 0xb031) = box22008_10_gram28_run0 :=
  box22008_10_gram28_run0_eq

def box22008_10_gram28 : Tree 12 := .close 1 0xb031
private theorem box22008_10_gram28_checked : box22008_10_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram28_run (by decide +kernel)

def box22008_10_gram2 : Tree 12 := .split 0 0x0 1 11 (70146479112876) box22008_10_gram3 box22008_10_gram28
private theorem box22008_10_gram2_checked : box22008_10_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram2_run box22008_10_gram2_left_eq box22008_10_gram2_right_eq box22008_10_gram3_checked box22008_10_gram28_checked

private def box22008_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram1_right.bind (run row22008Orientation.signs 2 0x712073b8))).map Grid.toRows)
private def box22008_10_gram29_run0 : Option (Grid 12) := box22008_10_gram29_run0Rows.map Grid.ofRows
private theorem box22008_10_gram29_run0_eq : (box22008_10_gram1_right.bind (run row22008Orientation.signs 2 0x712073b8)) = box22008_10_gram29_run0 := by decide +kernel

private theorem box22008_10_gram29_run : box22008_10_gram1_right.bind (run row22008Orientation.signs 2 0x712073b8) = box22008_10_gram29_run0 :=
  box22008_10_gram29_run0_eq

private def box22008_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram29_run0 0 0 1 11 (70659307502091) false).map Grid.toRows)
private def box22008_10_gram29_left : Option (Grid 12) := box22008_10_gram29_leftRows.map Grid.ofRows
private theorem box22008_10_gram29_left_eq : splitChild? row22008Orientation.signs box22008_10_gram29_run0 0 0 1 11 (70659307502091) false = box22008_10_gram29_left := by decide +kernel

private def box22008_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram29_run0 0 0 1 11 (70659307502091) true).map Grid.toRows)
private def box22008_10_gram29_right : Option (Grid 12) := box22008_10_gram29_rightRows.map Grid.ofRows
private theorem box22008_10_gram29_right_eq : splitChild? row22008Orientation.signs box22008_10_gram29_run0 0 0 1 11 (70659307502091) true = box22008_10_gram29_right := by decide +kernel

private theorem box22008_10_gram30_run : box22008_10_gram29_left.bind (run row22008Orientation.signs 0 0x0) = box22008_10_gram29_left :=
  run_from_zero row22008Orientation.signs 0 box22008_10_gram29_left

private def box22008_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram29_left 0 0 3 11 (-96122825620634) false).map Grid.toRows)
private def box22008_10_gram30_left : Option (Grid 12) := box22008_10_gram30_leftRows.map Grid.ofRows
private theorem box22008_10_gram30_left_eq : splitChild? row22008Orientation.signs box22008_10_gram29_left 0 0 3 11 (-96122825620634) false = box22008_10_gram30_left := by decide +kernel

private def box22008_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram29_left 0 0 3 11 (-96122825620634) true).map Grid.toRows)
private def box22008_10_gram30_right : Option (Grid 12) := box22008_10_gram30_rightRows.map Grid.ofRows
private theorem box22008_10_gram30_right_eq : splitChild? row22008Orientation.signs box22008_10_gram29_left 0 0 3 11 (-96122825620634) true = box22008_10_gram30_right := by decide +kernel

private def box22008_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram30_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083))).map Grid.toRows)
private def box22008_10_gram31_run0 : Option (Grid 12) := box22008_10_gram31_run0Rows.map Grid.ofRows
private theorem box22008_10_gram31_run0_eq : (box22008_10_gram30_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083)) = box22008_10_gram31_run0 := by decide +kernel

private theorem box22008_10_gram31_run : box22008_10_gram30_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083) = box22008_10_gram31_run0 :=
  box22008_10_gram31_run0_eq

private def box22008_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram31_run0 0 0 1 11 (48623734493274) false).map Grid.toRows)
private def box22008_10_gram31_left : Option (Grid 12) := box22008_10_gram31_leftRows.map Grid.ofRows
private theorem box22008_10_gram31_left_eq : splitChild? row22008Orientation.signs box22008_10_gram31_run0 0 0 1 11 (48623734493274) false = box22008_10_gram31_left := by decide +kernel

private def box22008_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram31_run0 0 0 1 11 (48623734493274) true).map Grid.toRows)
private def box22008_10_gram31_right : Option (Grid 12) := box22008_10_gram31_rightRows.map Grid.ofRows
private theorem box22008_10_gram31_right_eq : splitChild? row22008Orientation.signs box22008_10_gram31_run0 0 0 1 11 (48623734493274) true = box22008_10_gram31_right := by decide +kernel

private def box22008_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram31_left.bind (run row22008Orientation.signs 3 0xa5b1a1b8a1b5))).map Grid.toRows)
private def box22008_10_gram32_run0 : Option (Grid 12) := box22008_10_gram32_run0Rows.map Grid.ofRows
private theorem box22008_10_gram32_run0_eq : (box22008_10_gram31_left.bind (run row22008Orientation.signs 3 0xa5b1a1b8a1b5)) = box22008_10_gram32_run0 := by decide +kernel

private theorem box22008_10_gram32_run : box22008_10_gram31_left.bind (run row22008Orientation.signs 3 0xa5b1a1b8a1b5) = box22008_10_gram32_run0 :=
  box22008_10_gram32_run0_eq

private def box22008_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram32_run0 0 0 3 11 (-114021368871962) false).map Grid.toRows)
private def box22008_10_gram32_left : Option (Grid 12) := box22008_10_gram32_leftRows.map Grid.ofRows
private theorem box22008_10_gram32_left_eq : splitChild? row22008Orientation.signs box22008_10_gram32_run0 0 0 3 11 (-114021368871962) false = box22008_10_gram32_left := by decide +kernel

private def box22008_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram32_run0 0 0 3 11 (-114021368871962) true).map Grid.toRows)
private def box22008_10_gram32_right : Option (Grid 12) := box22008_10_gram32_rightRows.map Grid.ofRows
private theorem box22008_10_gram32_right_eq : splitChild? row22008Orientation.signs box22008_10_gram32_run0 0 0 3 11 (-114021368871962) true = box22008_10_gram32_right := by decide +kernel

private def box22008_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram32_left.bind (run row22008Orientation.signs 30 0x3041409694a3908343a243b1a2b180b1b4a14391805194a0b210321021a4a1938193946091b3a0b39083a253a0518051a9b8a3b891b898b381b3b031))).map Grid.toRows)
private def box22008_10_gram33_run0 : Option (Grid 12) := box22008_10_gram33_run0Rows.map Grid.ofRows
private theorem box22008_10_gram33_run0_eq : (box22008_10_gram32_left.bind (run row22008Orientation.signs 30 0x3041409694a3908343a243b1a2b180b1b4a14391805194a0b210321021a4a1938193946091b3a0b39083a253a0518051a9b8a3b891b898b381b3b031)) = box22008_10_gram33_run0 := by decide +kernel

private theorem box22008_10_gram33_run : box22008_10_gram32_left.bind (run row22008Orientation.signs 30 0x3041409694a3908343a243b1a2b180b1b4a14391805194a0b210321021a4a1938193946091b3a0b39083a253a0518051a9b8a3b891b898b381b3b031) = box22008_10_gram33_run0 :=
  box22008_10_gram33_run0_eq

def box22008_10_gram33 : Tree 12 := .close 30 0x3041409694a3908343a243b1a2b180b1b4a14391805194a0b210321021a4a1938193946091b3a0b39083a253a0518051a9b8a3b891b898b381b3b031
private theorem box22008_10_gram33_checked : box22008_10_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram33_run (by decide +kernel)

private def box22008_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram32_right.bind (run row22008Orientation.signs 7 0xa3b5a5b3a5b153baa3b8a1b881b3))).map Grid.toRows)
private def box22008_10_gram34_run0 : Option (Grid 12) := box22008_10_gram34_run0Rows.map Grid.ofRows
private theorem box22008_10_gram34_run0_eq : (box22008_10_gram32_right.bind (run row22008Orientation.signs 7 0xa3b5a5b3a5b153baa3b8a1b881b3)) = box22008_10_gram34_run0 := by decide +kernel

private theorem box22008_10_gram34_run : box22008_10_gram32_right.bind (run row22008Orientation.signs 7 0xa3b5a5b3a5b153baa3b8a1b881b3) = box22008_10_gram34_run0 :=
  box22008_10_gram34_run0_eq

def box22008_10_gram34 : Tree 12 := .close 7 0xa3b5a5b3a5b153baa3b8a1b881b3
private theorem box22008_10_gram34_checked : box22008_10_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram34_run (by decide +kernel)

def box22008_10_gram32 : Tree 12 := .split 3 0xa5b1a1b8a1b5 3 11 (-114021368871962) box22008_10_gram33 box22008_10_gram34
private theorem box22008_10_gram32_checked : box22008_10_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram32_run box22008_10_gram32_left_eq box22008_10_gram32_right_eq box22008_10_gram33_checked box22008_10_gram34_checked

private def box22008_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram31_right.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_10_gram35_run0 : Option (Grid 12) := box22008_10_gram35_run0Rows.map Grid.ofRows
private theorem box22008_10_gram35_run0_eq : (box22008_10_gram31_right.bind (run row22008Orientation.signs 1 0xb051)) = box22008_10_gram35_run0 := by decide +kernel

private theorem box22008_10_gram35_run : box22008_10_gram31_right.bind (run row22008Orientation.signs 1 0xb051) = box22008_10_gram35_run0 :=
  box22008_10_gram35_run0_eq

private def box22008_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram35_run0 0 0 3 11 (-114021368871962) false).map Grid.toRows)
private def box22008_10_gram35_left : Option (Grid 12) := box22008_10_gram35_leftRows.map Grid.ofRows
private theorem box22008_10_gram35_left_eq : splitChild? row22008Orientation.signs box22008_10_gram35_run0 0 0 3 11 (-114021368871962) false = box22008_10_gram35_left := by decide +kernel

private def box22008_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram35_run0 0 0 3 11 (-114021368871962) true).map Grid.toRows)
private def box22008_10_gram35_right : Option (Grid 12) := box22008_10_gram35_rightRows.map Grid.ofRows
private theorem box22008_10_gram35_right_eq : splitChild? row22008Orientation.signs box22008_10_gram35_run0 0 0 3 11 (-114021368871962) true = box22008_10_gram35_right := by decide +kernel

private def box22008_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram35_left.bind (run row22008Orientation.signs 3 0xa3b8a9b398b3))).map Grid.toRows)
private def box22008_10_gram36_run0 : Option (Grid 12) := box22008_10_gram36_run0Rows.map Grid.ofRows
private theorem box22008_10_gram36_run0_eq : (box22008_10_gram35_left.bind (run row22008Orientation.signs 3 0xa3b8a9b398b3)) = box22008_10_gram36_run0 := by decide +kernel

private theorem box22008_10_gram36_run : box22008_10_gram35_left.bind (run row22008Orientation.signs 3 0xa3b8a9b398b3) = box22008_10_gram36_run0 :=
  box22008_10_gram36_run0_eq

private def box22008_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram36_run0 0 0 1 11 (59641520997682) false).map Grid.toRows)
private def box22008_10_gram36_left : Option (Grid 12) := box22008_10_gram36_leftRows.map Grid.ofRows
private theorem box22008_10_gram36_left_eq : splitChild? row22008Orientation.signs box22008_10_gram36_run0 0 0 1 11 (59641520997682) false = box22008_10_gram36_left := by decide +kernel

private def box22008_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram36_run0 0 0 1 11 (59641520997682) true).map Grid.toRows)
private def box22008_10_gram36_right : Option (Grid 12) := box22008_10_gram36_rightRows.map Grid.ofRows
private theorem box22008_10_gram36_right_eq : splitChild? row22008Orientation.signs box22008_10_gram36_run0 0 0 1 11 (59641520997682) true = box22008_10_gram36_right := by decide +kernel

private def box22008_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram36_left.bind (run row22008Orientation.signs 29 0xa094a064a04343b140b14391b4a094a0a690b490946091b3a0b39083a0b180b140b191b0b4a0b4909460a1b881b3a0b3a083908380b1b051b031))).map Grid.toRows)
private def box22008_10_gram37_run0 : Option (Grid 12) := box22008_10_gram37_run0Rows.map Grid.ofRows
private theorem box22008_10_gram37_run0_eq : (box22008_10_gram36_left.bind (run row22008Orientation.signs 29 0xa094a064a04343b140b14391b4a094a0a690b490946091b3a0b39083a0b180b140b191b0b4a0b4909460a1b881b3a0b3a083908380b1b051b031)) = box22008_10_gram37_run0 := by decide +kernel

private theorem box22008_10_gram37_run : box22008_10_gram36_left.bind (run row22008Orientation.signs 29 0xa094a064a04343b140b14391b4a094a0a690b490946091b3a0b39083a0b180b140b191b0b4a0b4909460a1b881b3a0b3a083908380b1b051b031) = box22008_10_gram37_run0 :=
  box22008_10_gram37_run0_eq

def box22008_10_gram37 : Tree 12 := .close 29 0xa094a064a04343b140b14391b4a094a0a690b490946091b3a0b39083a0b180b140b191b0b4a0b4909460a1b881b3a0b3a083908380b1b051b031
private theorem box22008_10_gram37_checked : box22008_10_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram37_run (by decide +kernel)

private def box22008_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram36_right.bind (run row22008Orientation.signs 3 0x80b1b083b051))).map Grid.toRows)
private def box22008_10_gram38_run0 : Option (Grid 12) := box22008_10_gram38_run0Rows.map Grid.ofRows
private theorem box22008_10_gram38_run0_eq : (box22008_10_gram36_right.bind (run row22008Orientation.signs 3 0x80b1b083b051)) = box22008_10_gram38_run0 := by decide +kernel

private theorem box22008_10_gram38_run : box22008_10_gram36_right.bind (run row22008Orientation.signs 3 0x80b1b083b051) = box22008_10_gram38_run0 :=
  box22008_10_gram38_run0_eq

private def box22008_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram38_run0 0 0 3 11 (-122970640497626) false).map Grid.toRows)
private def box22008_10_gram38_left : Option (Grid 12) := box22008_10_gram38_leftRows.map Grid.ofRows
private theorem box22008_10_gram38_left_eq : splitChild? row22008Orientation.signs box22008_10_gram38_run0 0 0 3 11 (-122970640497626) false = box22008_10_gram38_left := by decide +kernel

private def box22008_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram38_run0 0 0 3 11 (-122970640497626) true).map Grid.toRows)
private def box22008_10_gram38_right : Option (Grid 12) := box22008_10_gram38_rightRows.map Grid.ofRows
private theorem box22008_10_gram38_right_eq : splitChild? row22008Orientation.signs box22008_10_gram38_run0 0 0 3 11 (-122970640497626) true = box22008_10_gram38_right := by decide +kernel

private def box22008_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram38_left.bind (run row22008Orientation.signs 32 0x906160216190916021303210219691a461a4a194a16492a39083a253a5b194a0a69080a9a094a164a0b3a0b161b0b690a6909460a1b881939183b083a0839083a9b8a3b898b391b3a0b380b3b083))).map Grid.toRows)
private def box22008_10_gram39_run0 : Option (Grid 12) := box22008_10_gram39_run0Rows.map Grid.ofRows
private theorem box22008_10_gram39_run0_eq : (box22008_10_gram38_left.bind (run row22008Orientation.signs 32 0x906160216190916021303210219691a461a4a194a16492a39083a253a5b194a0a69080a9a094a164a0b3a0b161b0b690a6909460a1b881939183b083a0839083a9b8a3b898b391b3a0b380b3b083)) = box22008_10_gram39_run0 := by decide +kernel

private def box22008_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram39_run0.bind (run row22008Orientation.signs 7 0x9061602161909160213032102196))).map Grid.toRows)
private def box22008_10_gram39_run32 : Option (Grid 12) := box22008_10_gram39_run32Rows.map Grid.ofRows
private theorem box22008_10_gram39_run32_eq : (box22008_10_gram39_run0.bind (run row22008Orientation.signs 7 0x9061602161909160213032102196)) = box22008_10_gram39_run32 := by decide +kernel

private theorem box22008_10_gram39_run : box22008_10_gram38_left.bind (run row22008Orientation.signs 39 0x906160216190916021303210219691a461a4a194a16492a39083a253a5b194a0a69080a9a094a164a0b3a0b161b0b690a6909460a1b881939183b083a0839083a9b8a3b898b391b3a0b380b3b083) = box22008_10_gram39_run32 :=
  run_from_eq row22008Orientation.signs 32 7 0x906160216190916021303210219691a461a4a194a16492a39083a253a5b194a0a69080a9a094a164a0b3a0b161b0b690a6909460a1b881939183b083a0839083a9b8a3b898b391b3a0b380b3b083 box22008_10_gram39_run0_eq (box22008_10_gram39_run32_eq)

def box22008_10_gram39 : Tree 12 := .close 39 0x906160216190916021303210219691a461a4a194a16492a39083a253a5b194a0a69080a9a094a164a0b3a0b161b0b690a6909460a1b881939183b083a0839083a9b8a3b898b391b3a0b380b3b083
private theorem box22008_10_gram39_checked : box22008_10_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram39_run (by decide +kernel)

private def box22008_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram38_right.bind (run row22008Orientation.signs 13 0x9064908340b1b4a094a0a9b398b3a0b380b3a083908380b1b031))).map Grid.toRows)
private def box22008_10_gram40_run0 : Option (Grid 12) := box22008_10_gram40_run0Rows.map Grid.ofRows
private theorem box22008_10_gram40_run0_eq : (box22008_10_gram38_right.bind (run row22008Orientation.signs 13 0x9064908340b1b4a094a0a9b398b3a0b380b3a083908380b1b031)) = box22008_10_gram40_run0 := by decide +kernel

private theorem box22008_10_gram40_run : box22008_10_gram38_right.bind (run row22008Orientation.signs 13 0x9064908340b1b4a094a0a9b398b3a0b380b3a083908380b1b031) = box22008_10_gram40_run0 :=
  box22008_10_gram40_run0_eq

def box22008_10_gram40 : Tree 12 := .close 13 0x9064908340b1b4a094a0a9b398b3a0b380b3a083908380b1b031
private theorem box22008_10_gram40_checked : box22008_10_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram40_run (by decide +kernel)

def box22008_10_gram38 : Tree 12 := .split 3 0x80b1b083b051 3 11 (-122970640497626) box22008_10_gram39 box22008_10_gram40
private theorem box22008_10_gram38_checked : box22008_10_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram38_run box22008_10_gram38_left_eq box22008_10_gram38_right_eq box22008_10_gram39_checked box22008_10_gram40_checked

def box22008_10_gram36 : Tree 12 := .split 3 0xa3b8a9b398b3 1 11 (59641520997682) box22008_10_gram37 box22008_10_gram38
private theorem box22008_10_gram36_checked : box22008_10_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram36_run box22008_10_gram36_left_eq box22008_10_gram36_right_eq box22008_10_gram37_checked box22008_10_gram38_checked

private def box22008_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram35_right.bind (run row22008Orientation.signs 17 0xa164a19361b0b690a69091b3a0b39083a0b191b0a3b8a1b8a0b898b381b380b3b031))).map Grid.toRows)
private def box22008_10_gram41_run0 : Option (Grid 12) := box22008_10_gram41_run0Rows.map Grid.ofRows
private theorem box22008_10_gram41_run0_eq : (box22008_10_gram35_right.bind (run row22008Orientation.signs 17 0xa164a19361b0b690a69091b3a0b39083a0b191b0a3b8a1b8a0b898b381b380b3b031)) = box22008_10_gram41_run0 := by decide +kernel

private theorem box22008_10_gram41_run : box22008_10_gram35_right.bind (run row22008Orientation.signs 17 0xa164a19361b0b690a69091b3a0b39083a0b191b0a3b8a1b8a0b898b381b380b3b031) = box22008_10_gram41_run0 :=
  box22008_10_gram41_run0_eq

def box22008_10_gram41 : Tree 12 := .close 17 0xa164a19361b0b690a69091b3a0b39083a0b191b0a3b8a1b8a0b898b381b380b3b031
private theorem box22008_10_gram41_checked : box22008_10_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram41_run (by decide +kernel)

def box22008_10_gram35 : Tree 12 := .split 1 0xb051 3 11 (-114021368871962) box22008_10_gram36 box22008_10_gram41
private theorem box22008_10_gram35_checked : box22008_10_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram35_run box22008_10_gram35_left_eq box22008_10_gram35_right_eq box22008_10_gram36_checked box22008_10_gram41_checked

def box22008_10_gram31 : Tree 12 := .split 3 0xa283a3b8b083 1 11 (48623734493274) box22008_10_gram32 box22008_10_gram35
private theorem box22008_10_gram31_checked : box22008_10_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram31_run box22008_10_gram31_left_eq box22008_10_gram31_right_eq box22008_10_gram32_checked box22008_10_gram35_checked

private def box22008_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram30_right.bind (run row22008Orientation.signs 3 0x839773b598b3))).map Grid.toRows)
private def box22008_10_gram42_run0 : Option (Grid 12) := box22008_10_gram42_run0Rows.map Grid.ofRows
private theorem box22008_10_gram42_run0_eq : (box22008_10_gram30_right.bind (run row22008Orientation.signs 3 0x839773b598b3)) = box22008_10_gram42_run0 := by decide +kernel

private theorem box22008_10_gram42_run : box22008_10_gram30_right.bind (run row22008Orientation.signs 3 0x839773b598b3) = box22008_10_gram42_run0 :=
  box22008_10_gram42_run0_eq

def box22008_10_gram42 : Tree 12 := .close 3 0x839773b598b3
private theorem box22008_10_gram42_checked : box22008_10_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram42_run (by decide +kernel)

def box22008_10_gram30 : Tree 12 := .split 0 0x0 3 11 (-96122825620634) box22008_10_gram31 box22008_10_gram42
private theorem box22008_10_gram30_checked : box22008_10_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram30_run box22008_10_gram30_left_eq box22008_10_gram30_right_eq box22008_10_gram31_checked box22008_10_gram42_checked

private def box22008_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram29_right.bind (run row22008Orientation.signs 2 0x71b871b5))).map Grid.toRows)
private def box22008_10_gram43_run0 : Option (Grid 12) := box22008_10_gram43_run0Rows.map Grid.ofRows
private theorem box22008_10_gram43_run0_eq : (box22008_10_gram29_right.bind (run row22008Orientation.signs 2 0x71b871b5)) = box22008_10_gram43_run0 := by decide +kernel

private theorem box22008_10_gram43_run : box22008_10_gram29_right.bind (run row22008Orientation.signs 2 0x71b871b5) = box22008_10_gram43_run0 :=
  box22008_10_gram43_run0_eq

private def box22008_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram43_run0 0 0 3 11 (-96122825620634) false).map Grid.toRows)
private def box22008_10_gram43_left : Option (Grid 12) := box22008_10_gram43_leftRows.map Grid.ofRows
private theorem box22008_10_gram43_left_eq : splitChild? row22008Orientation.signs box22008_10_gram43_run0 0 0 3 11 (-96122825620634) false = box22008_10_gram43_left := by decide +kernel

private def box22008_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram43_run0 0 0 3 11 (-96122825620634) true).map Grid.toRows)
private def box22008_10_gram43_right : Option (Grid 12) := box22008_10_gram43_rightRows.map Grid.ofRows
private theorem box22008_10_gram43_right_eq : splitChild? row22008Orientation.signs box22008_10_gram43_run0 0 0 3 11 (-96122825620634) true = box22008_10_gram43_right := by decide +kernel

private def box22008_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram43_left.bind (run row22008Orientation.signs 2 0xa283a3b8))).map Grid.toRows)
private def box22008_10_gram44_run0 : Option (Grid 12) := box22008_10_gram44_run0Rows.map Grid.ofRows
private theorem box22008_10_gram44_run0_eq : (box22008_10_gram43_left.bind (run row22008Orientation.signs 2 0xa283a3b8)) = box22008_10_gram44_run0 := by decide +kernel

private theorem box22008_10_gram44_run : box22008_10_gram43_left.bind (run row22008Orientation.signs 2 0xa283a3b8) = box22008_10_gram44_run0 :=
  box22008_10_gram44_run0_eq

private def box22008_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram44_run0 0 0 1 11 (92694880510907) false).map Grid.toRows)
private def box22008_10_gram44_left : Option (Grid 12) := box22008_10_gram44_leftRows.map Grid.ofRows
private theorem box22008_10_gram44_left_eq : splitChild? row22008Orientation.signs box22008_10_gram44_run0 0 0 1 11 (92694880510907) false = box22008_10_gram44_left := by decide +kernel

private def box22008_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram44_run0 0 0 1 11 (92694880510907) true).map Grid.toRows)
private def box22008_10_gram44_right : Option (Grid 12) := box22008_10_gram44_rightRows.map Grid.ofRows
private theorem box22008_10_gram44_right_eq : splitChild? row22008Orientation.signs box22008_10_gram44_run0 0 0 1 11 (92694880510907) true = box22008_10_gram44_right := by decide +kernel

private theorem box22008_10_gram45_run : box22008_10_gram44_left.bind (run row22008Orientation.signs 0 0x0) = box22008_10_gram44_left :=
  run_from_zero row22008Orientation.signs 0 box22008_10_gram44_left

private def box22008_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram44_left 0 0 3 11 (-114021368871962) false).map Grid.toRows)
private def box22008_10_gram45_left : Option (Grid 12) := box22008_10_gram45_leftRows.map Grid.ofRows
private theorem box22008_10_gram45_left_eq : splitChild? row22008Orientation.signs box22008_10_gram44_left 0 0 3 11 (-114021368871962) false = box22008_10_gram45_left := by decide +kernel

private def box22008_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram44_left 0 0 3 11 (-114021368871962) true).map Grid.toRows)
private def box22008_10_gram45_right : Option (Grid 12) := box22008_10_gram45_rightRows.map Grid.ofRows
private theorem box22008_10_gram45_right_eq : splitChild? row22008Orientation.signs box22008_10_gram44_left 0 0 3 11 (-114021368871962) true = box22008_10_gram45_right := by decide +kernel

private def box22008_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram45_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3))).map Grid.toRows)
private def box22008_10_gram46_run0 : Option (Grid 12) := box22008_10_gram46_run0Rows.map Grid.ofRows
private theorem box22008_10_gram46_run0_eq : (box22008_10_gram45_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3)) = box22008_10_gram46_run0 := by decide +kernel

private theorem box22008_10_gram46_run : box22008_10_gram45_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3) = box22008_10_gram46_run0 :=
  box22008_10_gram46_run0_eq

private def box22008_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram46_run0 0 0 1 11 (81677094006499) false).map Grid.toRows)
private def box22008_10_gram46_left : Option (Grid 12) := box22008_10_gram46_leftRows.map Grid.ofRows
private theorem box22008_10_gram46_left_eq : splitChild? row22008Orientation.signs box22008_10_gram46_run0 0 0 1 11 (81677094006499) false = box22008_10_gram46_left := by decide +kernel

private def box22008_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram46_run0 0 0 1 11 (81677094006499) true).map Grid.toRows)
private def box22008_10_gram46_right : Option (Grid 12) := box22008_10_gram46_rightRows.map Grid.ofRows
private theorem box22008_10_gram46_right_eq : splitChild? row22008Orientation.signs box22008_10_gram46_run0 0 0 1 11 (81677094006499) true = box22008_10_gram46_right := by decide +kernel

private def box22008_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram46_left.bind (run row22008Orientation.signs 11 0xb276b6909460a0839083a1b880b3b08380b1b781b051))).map Grid.toRows)
private def box22008_10_gram47_run0 : Option (Grid 12) := box22008_10_gram47_run0Rows.map Grid.ofRows
private theorem box22008_10_gram47_run0_eq : (box22008_10_gram46_left.bind (run row22008Orientation.signs 11 0xb276b6909460a0839083a1b880b3b08380b1b781b051)) = box22008_10_gram47_run0 := by decide +kernel

private theorem box22008_10_gram47_run : box22008_10_gram46_left.bind (run row22008Orientation.signs 11 0xb276b6909460a0839083a1b880b3b08380b1b781b051) = box22008_10_gram47_run0 :=
  box22008_10_gram47_run0_eq

private def box22008_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram47_run0 0 0 3 11 (-122970640497626) false).map Grid.toRows)
private def box22008_10_gram47_left : Option (Grid 12) := box22008_10_gram47_leftRows.map Grid.ofRows
private theorem box22008_10_gram47_left_eq : splitChild? row22008Orientation.signs box22008_10_gram47_run0 0 0 3 11 (-122970640497626) false = box22008_10_gram47_left := by decide +kernel

private def box22008_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram47_run0 0 0 3 11 (-122970640497626) true).map Grid.toRows)
private def box22008_10_gram47_right : Option (Grid 12) := box22008_10_gram47_rightRows.map Grid.ofRows
private theorem box22008_10_gram47_right_eq : splitChild? row22008Orientation.signs box22008_10_gram47_run0 0 0 3 11 (-122970640497626) true = box22008_10_gram47_right := by decide +kernel

private def box22008_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram47_left.bind (run row22008Orientation.signs 32 0x3120219661a492a3a273a253a5b1a7917391619091603210a1b871b6217661a4819391839083b690a6906190a9b8a094a9b398b391b371b3a0b380b3b083b031))).map Grid.toRows)
private def box22008_10_gram48_run0 : Option (Grid 12) := box22008_10_gram48_run0Rows.map Grid.ofRows
private theorem box22008_10_gram48_run0_eq : (box22008_10_gram47_left.bind (run row22008Orientation.signs 32 0x3120219661a492a3a273a253a5b1a7917391619091603210a1b871b6217661a4819391839083b690a6906190a9b8a094a9b398b391b371b3a0b380b3b083b031)) = box22008_10_gram48_run0 := by decide +kernel

private theorem box22008_10_gram48_run : box22008_10_gram47_left.bind (run row22008Orientation.signs 32 0x3120219661a492a3a273a253a5b1a7917391619091603210a1b871b6217661a4819391839083b690a6906190a9b8a094a9b398b391b371b3a0b380b3b083b031) = box22008_10_gram48_run0 :=
  box22008_10_gram48_run0_eq

def box22008_10_gram48 : Tree 12 := .close 32 0x3120219661a492a3a273a253a5b1a7917391619091603210a1b871b6217661a4819391839083b690a6906190a9b8a094a9b398b391b371b3a0b380b3b083b031
private theorem box22008_10_gram48_checked : box22008_10_gram48.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram48_run (by decide +kernel)

private def box22008_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram47_right.bind (run row22008Orientation.signs 32 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690b49061909460916021303210219661a4a094a164a0b392a391839083a273a253a5b161b0a790a69073b9a9b8a3b873b8a094a9b398b3a2b3a1b391b3a0b3b083))).map Grid.toRows)
private def box22008_10_gram49_run0 : Option (Grid 12) := box22008_10_gram49_run0Rows.map Grid.ofRows
private theorem box22008_10_gram49_run0_eq : (box22008_10_gram47_right.bind (run row22008Orientation.signs 32 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690b49061909460916021303210219661a4a094a164a0b392a391839083a273a253a5b161b0a790a69073b9a9b8a3b873b8a094a9b398b3a2b3a1b391b3a0b3b083)) = box22008_10_gram49_run0 := by decide +kernel

private def box22008_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram49_run0.bind (run row22008Orientation.signs 25 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690))).map Grid.toRows)
private def box22008_10_gram49_run32 : Option (Grid 12) := box22008_10_gram49_run32Rows.map Grid.ofRows
private theorem box22008_10_gram49_run32_eq : (box22008_10_gram49_run0.bind (run row22008Orientation.signs 25 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690)) = box22008_10_gram49_run32 := by decide +kernel

private theorem box22008_10_gram49_run : box22008_10_gram47_right.bind (run row22008Orientation.signs 57 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690b49061909460916021303210219661a4a094a164a0b392a391839083a273a253a5b161b0a790a69073b9a9b8a3b873b8a094a9b398b3a2b3a1b391b3a0b3b083) = box22008_10_gram49_run32 :=
  run_from_eq row22008Orientation.signs 32 25 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690b49061909460916021303210219661a4a094a164a0b392a391839083a273a253a5b161b0a790a69073b9a9b8a3b873b8a094a9b398b3a2b3a1b391b3a0b3b083 box22008_10_gram49_run0_eq (box22008_10_gram49_run32_eq)

def box22008_10_gram49 : Tree 12 := .close 57 0xa43242b1b4a1b251a241a231432121303210a1b82196a27661a4a194a76492a38193a273a253a5b174b1b4a19461a641a690b49061909460916021303210219661a4a094a164a0b392a391839083a273a253a5b161b0a790a69073b9a9b8a3b873b8a094a9b398b3a2b3a1b391b3a0b3b083
private theorem box22008_10_gram49_checked : box22008_10_gram49.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram49_run (by decide +kernel)

def box22008_10_gram47 : Tree 12 := .split 11 0xb276b6909460a0839083a1b880b3b08380b1b781b051 3 11 (-122970640497626) box22008_10_gram48 box22008_10_gram49
private theorem box22008_10_gram47_checked : box22008_10_gram47.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram47_run box22008_10_gram47_left_eq box22008_10_gram47_right_eq box22008_10_gram48_checked box22008_10_gram49_checked

private def box22008_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram46_right.bind (run row22008Orientation.signs 15 0x9460a083908380b321538091b7815371a1b871b8a58771b5a7b391b3b051))).map Grid.toRows)
private def box22008_10_gram50_run0 : Option (Grid 12) := box22008_10_gram50_run0Rows.map Grid.ofRows
private theorem box22008_10_gram50_run0_eq : (box22008_10_gram46_right.bind (run row22008Orientation.signs 15 0x9460a083908380b321538091b7815371a1b871b8a58771b5a7b391b3b051)) = box22008_10_gram50_run0 := by decide +kernel

private theorem box22008_10_gram50_run : box22008_10_gram46_right.bind (run row22008Orientation.signs 15 0x9460a083908380b321538091b7815371a1b871b8a58771b5a7b391b3b051) = box22008_10_gram50_run0 :=
  box22008_10_gram50_run0_eq

private def box22008_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram50_run0 0 0 3 11 (-122970640497626) false).map Grid.toRows)
private def box22008_10_gram50_left : Option (Grid 12) := box22008_10_gram50_leftRows.map Grid.ofRows
private theorem box22008_10_gram50_left_eq : splitChild? row22008Orientation.signs box22008_10_gram50_run0 0 0 3 11 (-122970640497626) false = box22008_10_gram50_left := by decide +kernel

private def box22008_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram50_run0 0 0 3 11 (-122970640497626) true).map Grid.toRows)
private def box22008_10_gram50_right : Option (Grid 12) := box22008_10_gram50_rightRows.map Grid.ofRows
private theorem box22008_10_gram50_right_eq : splitChild? row22008Orientation.signs box22008_10_gram50_run0 0 0 3 11 (-122970640497626) true = box22008_10_gram50_right := by decide +kernel

private def box22008_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram50_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_10_gram51_run0 : Option (Grid 12) := box22008_10_gram51_run0Rows.map Grid.ofRows
private theorem box22008_10_gram51_run0_eq : (box22008_10_gram50_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_10_gram51_run0 := by decide +kernel

private theorem box22008_10_gram51_run : box22008_10_gram50_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_10_gram51_run0 :=
  box22008_10_gram51_run0_eq

def box22008_10_gram51 : Tree 12 := .close 1 0xb031
private theorem box22008_10_gram51_checked : box22008_10_gram51.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram51_run (by decide +kernel)

private def box22008_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram50_right.bind (run row22008Orientation.signs 32 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094a5b371b3a0b392a3819391839083a273a2536072a5b15371a690619021303210a9b8a3b873b8a094a9b398b3a1b391b371b3a0b370b3b083215373b121303210))).map Grid.toRows)
private def box22008_10_gram52_run0 : Option (Grid 12) := box22008_10_gram52_run0Rows.map Grid.ofRows
private theorem box22008_10_gram52_run0_eq : (box22008_10_gram50_right.bind (run row22008Orientation.signs 32 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094a5b371b3a0b392a3819391839083a273a2536072a5b15371a690619021303210a9b8a3b873b8a094a9b398b3a1b391b371b3a0b370b3b083215373b121303210)) = box22008_10_gram52_run0 := by decide +kernel

private def box22008_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram52_run0.bind (run row22008Orientation.signs 32 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094))).map Grid.toRows)
private def box22008_10_gram52_run32 : Option (Grid 12) := box22008_10_gram52_run32Rows.map Grid.ofRows
private theorem box22008_10_gram52_run32_eq : (box22008_10_gram52_run0.bind (run row22008Orientation.signs 32 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094)) = box22008_10_gram52_run32 := by decide +kernel

private theorem box22008_10_gram52_run : box22008_10_gram50_right.bind (run row22008Orientation.signs 64 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094a5b371b3a0b392a3819391839083a273a2536072a5b15371a690619021303210a9b8a3b873b8a094a9b398b3a1b391b371b3a0b370b3b083215373b121303210) = box22008_10_gram52_run32 :=
  run_from_eq row22008Orientation.signs 32 32 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094a5b371b3a0b392a3819391839083a273a2536072a5b15371a690619021303210a9b8a3b873b8a094a9b398b3a1b391b371b3a0b370b3b083215373b121303210 box22008_10_gram52_run0_eq (box22008_10_gram52_run32_eq)

def box22008_10_gram52 : Tree 12 := .close 64 0xa432a2b1b251a2414231432121303210a1b8219661a4a194a16492a381939183a273a25343a273b1b7815371a69061909460916021303210a1b8219661a4a094a5b371b3a0b392a3819391839083a273a2536072a5b15371a690619021303210a9b8a3b873b8a094a9b398b3a1b391b371b3a0b370b3b083215373b121303210
private theorem box22008_10_gram52_checked : box22008_10_gram52.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram52_run (by decide +kernel)

def box22008_10_gram50 : Tree 12 := .split 15 0x9460a083908380b321538091b7815371a1b871b8a58771b5a7b391b3b051 3 11 (-122970640497626) box22008_10_gram51 box22008_10_gram52
private theorem box22008_10_gram50_checked : box22008_10_gram50.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram50_run box22008_10_gram50_left_eq box22008_10_gram50_right_eq box22008_10_gram51_checked box22008_10_gram52_checked

def box22008_10_gram46 : Tree 12 := .split 5 0xb0838091a3b898b391b3 1 11 (81677094006499) box22008_10_gram47 box22008_10_gram50
private theorem box22008_10_gram46_checked : box22008_10_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram46_run box22008_10_gram46_left_eq box22008_10_gram46_right_eq box22008_10_gram47_checked box22008_10_gram50_checked

private def box22008_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram45_right.bind (run row22008Orientation.signs 8 0xb07373b9b75373b9a3b873b898b3b083))).map Grid.toRows)
private def box22008_10_gram53_run0 : Option (Grid 12) := box22008_10_gram53_run0Rows.map Grid.ofRows
private theorem box22008_10_gram53_run0_eq : (box22008_10_gram45_right.bind (run row22008Orientation.signs 8 0xb07373b9b75373b9a3b873b898b3b083)) = box22008_10_gram53_run0 := by decide +kernel

private theorem box22008_10_gram53_run : box22008_10_gram45_right.bind (run row22008Orientation.signs 8 0xb07373b9b75373b9a3b873b898b3b083) = box22008_10_gram53_run0 :=
  box22008_10_gram53_run0_eq

private def box22008_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram53_run0 0 0 1 11 (81677094006499) false).map Grid.toRows)
private def box22008_10_gram53_left : Option (Grid 12) := box22008_10_gram53_leftRows.map Grid.ofRows
private theorem box22008_10_gram53_left_eq : splitChild? row22008Orientation.signs box22008_10_gram53_run0 0 0 1 11 (81677094006499) false = box22008_10_gram53_left := by decide +kernel

private def box22008_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram53_run0 0 0 1 11 (81677094006499) true).map Grid.toRows)
private def box22008_10_gram53_right : Option (Grid 12) := box22008_10_gram53_rightRows.map Grid.ofRows
private theorem box22008_10_gram53_right_eq : splitChild? row22008Orientation.signs box22008_10_gram53_run0 0 0 1 11 (81677094006499) true = box22008_10_gram53_right := by decide +kernel

private def box22008_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram53_left.bind (run row22008Orientation.signs 22 0xa931a960a640a164a064a1b391b390a340b191b061b0b4a0b690a690b310a1b8a0b3a083908380b1b051b031))).map Grid.toRows)
private def box22008_10_gram54_run0 : Option (Grid 12) := box22008_10_gram54_run0Rows.map Grid.ofRows
private theorem box22008_10_gram54_run0_eq : (box22008_10_gram53_left.bind (run row22008Orientation.signs 22 0xa931a960a640a164a064a1b391b390a340b191b061b0b4a0b690a690b310a1b8a0b3a083908380b1b051b031)) = box22008_10_gram54_run0 := by decide +kernel

private theorem box22008_10_gram54_run : box22008_10_gram53_left.bind (run row22008Orientation.signs 22 0xa931a960a640a164a064a1b391b390a340b191b061b0b4a0b690a690b310a1b8a0b3a083908380b1b051b031) = box22008_10_gram54_run0 :=
  box22008_10_gram54_run0_eq

def box22008_10_gram54 : Tree 12 := .close 22 0xa931a960a640a164a064a1b391b390a340b191b061b0b4a0b690a690b310a1b8a0b3a083908380b1b051b031
private theorem box22008_10_gram54_checked : box22008_10_gram54.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box22008_10_gram54_run (by decide +kernel)

private def box22008_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram53_right.bind (run row22008Orientation.signs 21 0xa34242314321321021b5b273a27343a2321073b521a4a273a25373b9a7b3a5b3a5b1b7815371a1b871b5))).map Grid.toRows)
private def box22008_10_gram55_run0 : Option (Grid 12) := box22008_10_gram55_run0Rows.map Grid.ofRows
private theorem box22008_10_gram55_run0_eq : (box22008_10_gram53_right.bind (run row22008Orientation.signs 21 0xa34242314321321021b5b273a27343a2321073b521a4a273a25373b9a7b3a5b3a5b1b7815371a1b871b5)) = box22008_10_gram55_run0 := by decide +kernel

private theorem box22008_10_gram55_run : box22008_10_gram53_right.bind (run row22008Orientation.signs 21 0xa34242314321321021b5b273a27343a2321073b521a4a273a25373b9a7b3a5b3a5b1b7815371a1b871b5) = box22008_10_gram55_run0 :=
  box22008_10_gram55_run0_eq

def box22008_10_gram55 : Tree 12 := .close 21 0xa34242314321321021b5b273a27343a2321073b521a4a273a25373b9a7b3a5b3a5b1b7815371a1b871b5
private theorem box22008_10_gram55_checked : box22008_10_gram55.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram55_run (by decide +kernel)

def box22008_10_gram53 : Tree 12 := .split 8 0xb07373b9b75373b9a3b873b898b3b083 1 11 (81677094006499) box22008_10_gram54 box22008_10_gram55
private theorem box22008_10_gram53_checked : box22008_10_gram53.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram53_run box22008_10_gram53_left_eq box22008_10_gram53_right_eq box22008_10_gram54_checked box22008_10_gram55_checked

def box22008_10_gram45 : Tree 12 := .split 0 0x0 3 11 (-114021368871962) box22008_10_gram46 box22008_10_gram53
private theorem box22008_10_gram45_checked : box22008_10_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram45_run box22008_10_gram45_left_eq box22008_10_gram45_right_eq box22008_10_gram46_checked box22008_10_gram53_checked

private def box22008_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram44_right.bind (run row22008Orientation.signs 32 0x762121b561a421a4a2b3b2a3a24343a26172b251432121303210a68721b521a4a273a253a5b143815371b271a7b873b8a1b8a1b781b7b781a1b871b881b771b5a7b3))).map Grid.toRows)
private def box22008_10_gram56_run0 : Option (Grid 12) := box22008_10_gram56_run0Rows.map Grid.ofRows
private theorem box22008_10_gram56_run0_eq : (box22008_10_gram44_right.bind (run row22008Orientation.signs 32 0x762121b561a421a4a2b3b2a3a24343a26172b251432121303210a68721b521a4a273a253a5b143815371b271a7b873b8a1b8a1b781b7b781a1b871b881b771b5a7b3)) = box22008_10_gram56_run0 := by decide +kernel

private def box22008_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram56_run0.bind (run row22008Orientation.signs 1 0x7621))).map Grid.toRows)
private def box22008_10_gram56_run32 : Option (Grid 12) := box22008_10_gram56_run32Rows.map Grid.ofRows
private theorem box22008_10_gram56_run32_eq : (box22008_10_gram56_run0.bind (run row22008Orientation.signs 1 0x7621)) = box22008_10_gram56_run32 := by decide +kernel

private theorem box22008_10_gram56_run : box22008_10_gram44_right.bind (run row22008Orientation.signs 33 0x762121b561a421a4a2b3b2a3a24343a26172b251432121303210a68721b521a4a273a253a5b143815371b271a7b873b8a1b8a1b781b7b781a1b871b881b771b5a7b3) = box22008_10_gram56_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0x762121b561a421a4a2b3b2a3a24343a26172b251432121303210a68721b521a4a273a253a5b143815371b271a7b873b8a1b8a1b781b7b781a1b871b881b771b5a7b3 box22008_10_gram56_run0_eq (box22008_10_gram56_run32_eq)

def box22008_10_gram56 : Tree 12 := .close 33 0x762121b561a421a4a2b3b2a3a24343a26172b251432121303210a68721b521a4a273a253a5b143815371b271a7b873b8a1b8a1b781b7b781a1b871b881b771b5a7b3
private theorem box22008_10_gram56_checked : box22008_10_gram56.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram56_run (by decide +kernel)

def box22008_10_gram44 : Tree 12 := .split 2 0xa283a3b8 1 11 (92694880510907) box22008_10_gram45 box22008_10_gram56
private theorem box22008_10_gram44_checked : box22008_10_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram44_run box22008_10_gram44_left_eq box22008_10_gram44_right_eq box22008_10_gram45_checked box22008_10_gram56_checked

private def box22008_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram43_right.bind (run row22008Orientation.signs 3 0x839773b598b3))).map Grid.toRows)
private def box22008_10_gram57_run0 : Option (Grid 12) := box22008_10_gram57_run0Rows.map Grid.ofRows
private theorem box22008_10_gram57_run0_eq : (box22008_10_gram43_right.bind (run row22008Orientation.signs 3 0x839773b598b3)) = box22008_10_gram57_run0 := by decide +kernel

private theorem box22008_10_gram57_run : box22008_10_gram43_right.bind (run row22008Orientation.signs 3 0x839773b598b3) = box22008_10_gram57_run0 :=
  box22008_10_gram57_run0_eq

def box22008_10_gram57 : Tree 12 := .close 3 0x839773b598b3
private theorem box22008_10_gram57_checked : box22008_10_gram57.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram57_run (by decide +kernel)

def box22008_10_gram43 : Tree 12 := .split 2 0x71b871b5 3 11 (-96122825620634) box22008_10_gram44 box22008_10_gram57
private theorem box22008_10_gram43_checked : box22008_10_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram43_run box22008_10_gram43_left_eq box22008_10_gram43_right_eq box22008_10_gram44_checked box22008_10_gram57_checked

def box22008_10_gram29 : Tree 12 := .split 2 0x712073b8 1 11 (70659307502091) box22008_10_gram30 box22008_10_gram43
private theorem box22008_10_gram29_checked : box22008_10_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_10_gram29_run box22008_10_gram29_left_eq box22008_10_gram29_right_eq box22008_10_gram30_checked box22008_10_gram43_checked

def box22008_10_gram1 : Tree 12 := .split 15 0x213032102153213032102153321021303210215321303210215321303210 3 11 (-131919912123289) box22008_10_gram2 box22008_10_gram29
theorem box22008_10_gram1_checked : box22008_10_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_10_gram1_run box22008_10_gram1_left_eq box22008_10_gram1_right_eq box22008_10_gram2_checked box22008_10_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
