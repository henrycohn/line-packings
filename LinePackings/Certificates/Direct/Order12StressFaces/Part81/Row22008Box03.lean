module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box22008_3_start : Option (Grid 12) := box22008_3_startRows.map Grid.ofRows
private theorem box22008_3_start_eq : (some (angleStart row22008Pattern row22008Cuts (205635062673177, 206004498580110))) = box22008_3_start := by decide +kernel

private def box22008_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_start.bind (run row22008Orientation.signs 23 0x215321303210a587a7b521538051502121303210b3757183a57321532130321084ba95b773857185215394602130))).map Grid.toRows)
private def box22008_3_gram0_run0 : Option (Grid 12) := box22008_3_gram0_run0Rows.map Grid.ofRows
private theorem box22008_3_gram0_run0_eq : (box22008_3_start.bind (run row22008Orientation.signs 23 0x215321303210a587a7b521538051502121303210b3757183a57321532130321084ba95b773857185215394602130)) = box22008_3_gram0_run0 := by decide +kernel

private theorem box22008_3_gram0_run : box22008_3_start.bind (run row22008Orientation.signs 23 0x215321303210a587a7b521538051502121303210b3757183a57321532130321084ba95b773857185215394602130) = box22008_3_gram0_run0 :=
  box22008_3_gram0_run0_eq

private def box22008_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram0_run0 0 0 1 11 (107894108703199) false).map Grid.toRows)
private def box22008_3_gram0_left : Option (Grid 12) := box22008_3_gram0_leftRows.map Grid.ofRows
private theorem box22008_3_gram0_left_eq : splitChild? row22008Orientation.signs box22008_3_gram0_run0 0 0 1 11 (107894108703199) false = box22008_3_gram0_left := by decide +kernel

private def box22008_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram0_run0 0 0 1 11 (107894108703199) true).map Grid.toRows)
private def box22008_3_gram0_right : Option (Grid 12) := box22008_3_gram0_rightRows.map Grid.ofRows
private theorem box22008_3_gram0_right_eq : splitChild? row22008Orientation.signs box22008_3_gram0_run0 0 0 1 11 (107894108703199) true = box22008_3_gram0_right := by decide +kernel

private def box22008_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram0_left.bind (run row22008Orientation.signs 14 0x32108253215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22008_3_gram1_run0 : Option (Grid 12) := box22008_3_gram1_run0Rows.map Grid.ofRows
private theorem box22008_3_gram1_run0_eq : (box22008_3_gram0_left.bind (run row22008Orientation.signs 14 0x32108253215321303210215321303210215321303210215321303210)) = box22008_3_gram1_run0 := by decide +kernel

private theorem box22008_3_gram1_run : box22008_3_gram0_left.bind (run row22008Orientation.signs 14 0x32108253215321303210215321303210215321303210215321303210) = box22008_3_gram1_run0 :=
  box22008_3_gram1_run0_eq

private def box22008_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram1_run0 0 0 3 11 (-141373792078220) false).map Grid.toRows)
private def box22008_3_gram1_left : Option (Grid 12) := box22008_3_gram1_leftRows.map Grid.ofRows
private theorem box22008_3_gram1_left_eq : splitChild? row22008Orientation.signs box22008_3_gram1_run0 0 0 3 11 (-141373792078220) false = box22008_3_gram1_left := by decide +kernel

private def box22008_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram1_run0 0 0 3 11 (-141373792078220) true).map Grid.toRows)
private def box22008_3_gram1_right : Option (Grid 12) := box22008_3_gram1_rightRows.map Grid.ofRows
private theorem box22008_3_gram1_right_eq : splitChild? row22008Orientation.signs box22008_3_gram1_run0 0 0 3 11 (-141373792078220) true = box22008_3_gram1_right := by decide +kernel

private def box22008_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram1_left.bind (run row22008Orientation.signs 1 0x73b9))).map Grid.toRows)
private def box22008_3_gram2_run0 : Option (Grid 12) := box22008_3_gram2_run0Rows.map Grid.ofRows
private theorem box22008_3_gram2_run0_eq : (box22008_3_gram1_left.bind (run row22008Orientation.signs 1 0x73b9)) = box22008_3_gram2_run0 := by decide +kernel

private theorem box22008_3_gram2_run : box22008_3_gram1_left.bind (run row22008Orientation.signs 1 0x73b9) = box22008_3_gram2_run0 :=
  box22008_3_gram2_run0_eq

private def box22008_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram2_run0 0 0 1 11 (60482165491875) false).map Grid.toRows)
private def box22008_3_gram2_left : Option (Grid 12) := box22008_3_gram2_leftRows.map Grid.ofRows
private theorem box22008_3_gram2_left_eq : splitChild? row22008Orientation.signs box22008_3_gram2_run0 0 0 1 11 (60482165491875) false = box22008_3_gram2_left := by decide +kernel

private def box22008_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram2_run0 0 0 1 11 (60482165491875) true).map Grid.toRows)
private def box22008_3_gram2_right : Option (Grid 12) := box22008_3_gram2_rightRows.map Grid.ofRows
private theorem box22008_3_gram2_right_eq : splitChild? row22008Orientation.signs box22008_3_gram2_run0 0 0 1 11 (60482165491875) true = box22008_3_gram2_right := by decide +kernel

private def box22008_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram2_left.bind (run row22008Orientation.signs 3 0xa1b8a2b5b251))).map Grid.toRows)
private def box22008_3_gram3_run0 : Option (Grid 12) := box22008_3_gram3_run0Rows.map Grid.ofRows
private theorem box22008_3_gram3_run0_eq : (box22008_3_gram2_left.bind (run row22008Orientation.signs 3 0xa1b8a2b5b251)) = box22008_3_gram3_run0 := by decide +kernel

private theorem box22008_3_gram3_run : box22008_3_gram2_left.bind (run row22008Orientation.signs 3 0xa1b8a2b5b251) = box22008_3_gram3_run0 :=
  box22008_3_gram3_run0_eq

private def box22008_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram3_run0 0 0 3 11 (-173689145329165) false).map Grid.toRows)
private def box22008_3_gram3_left : Option (Grid 12) := box22008_3_gram3_leftRows.map Grid.ofRows
private theorem box22008_3_gram3_left_eq : splitChild? row22008Orientation.signs box22008_3_gram3_run0 0 0 3 11 (-173689145329165) false = box22008_3_gram3_left := by decide +kernel

private def box22008_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram3_run0 0 0 3 11 (-173689145329165) true).map Grid.toRows)
private def box22008_3_gram3_right : Option (Grid 12) := box22008_3_gram3_rightRows.map Grid.ofRows
private theorem box22008_3_gram3_right_eq : splitChild? row22008Orientation.signs box22008_3_gram3_run0 0 0 3 11 (-173689145329165) true = box22008_3_gram3_right := by decide +kernel

private def box22008_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram3_left.bind (run row22008Orientation.signs 3 0xb397738553b1))).map Grid.toRows)
private def box22008_3_gram4_run0 : Option (Grid 12) := box22008_3_gram4_run0Rows.map Grid.ofRows
private theorem box22008_3_gram4_run0_eq : (box22008_3_gram3_left.bind (run row22008Orientation.signs 3 0xb397738553b1)) = box22008_3_gram4_run0 := by decide +kernel

private theorem box22008_3_gram4_run : box22008_3_gram3_left.bind (run row22008Orientation.signs 3 0xb397738553b1) = box22008_3_gram4_run0 :=
  box22008_3_gram4_run0_eq

def box22008_3_gram4 : Tree 12 := .close 3 0xb397738553b1
private theorem box22008_3_gram4_checked : box22008_3_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_3_gram4_run (by decide +kernel)

private def box22008_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram3_right.bind (run row22008Orientation.signs 32 0x906494a390a3a04394a243a2a0424031a243a04343a2403143212130321043b821a492a3a25384a243a2842121303210a09821a4a0b3a27382738073a25373b9a3b898b3b083))).map Grid.toRows)
private def box22008_3_gram5_run0 : Option (Grid 12) := box22008_3_gram5_run0Rows.map Grid.ofRows
private theorem box22008_3_gram5_run0_eq : (box22008_3_gram3_right.bind (run row22008Orientation.signs 32 0x906494a390a3a04394a243a2a0424031a243a04343a2403143212130321043b821a492a3a25384a243a2842121303210a09821a4a0b3a27382738073a25373b9a3b898b3b083)) = box22008_3_gram5_run0 := by decide +kernel

private def box22008_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram5_run0.bind (run row22008Orientation.signs 3 0x906494a390a3))).map Grid.toRows)
private def box22008_3_gram5_run32 : Option (Grid 12) := box22008_3_gram5_run32Rows.map Grid.ofRows
private theorem box22008_3_gram5_run32_eq : (box22008_3_gram5_run0.bind (run row22008Orientation.signs 3 0x906494a390a3)) = box22008_3_gram5_run32 := by decide +kernel

private theorem box22008_3_gram5_run : box22008_3_gram3_right.bind (run row22008Orientation.signs 35 0x906494a390a3a04394a243a2a0424031a243a04343a2403143212130321043b821a492a3a25384a243a2842121303210a09821a4a0b3a27382738073a25373b9a3b898b3b083) = box22008_3_gram5_run32 :=
  run_from_eq row22008Orientation.signs 32 3 0x906494a390a3a04394a243a2a0424031a243a04343a2403143212130321043b821a492a3a25384a243a2842121303210a09821a4a0b3a27382738073a25373b9a3b898b3b083 box22008_3_gram5_run0_eq (box22008_3_gram5_run32_eq)

def box22008_3_gram5 : Tree 12 := .close 35 0x906494a390a3a04394a243a2a0424031a243a04343a2403143212130321043b821a492a3a25384a243a2842121303210a09821a4a0b3a27382738073a25373b9a3b898b3b083
private theorem box22008_3_gram5_checked : box22008_3_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box22008_3_gram5_run (by decide +kernel)

def box22008_3_gram3 : Tree 12 := .split 3 0xa1b8a2b5b251 3 11 (-173689145329165) box22008_3_gram4 box22008_3_gram5
private theorem box22008_3_gram3_checked : box22008_3_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_3_gram3_run box22008_3_gram3_left_eq box22008_3_gram3_right_eq box22008_3_gram4_checked box22008_3_gram5_checked

private def box22008_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram2_right.bind (run row22008Orientation.signs 6 0x73b8b73173b9b39771b5b381))).map Grid.toRows)
private def box22008_3_gram6_run0 : Option (Grid 12) := box22008_3_gram6_run0Rows.map Grid.ofRows
private theorem box22008_3_gram6_run0_eq : (box22008_3_gram2_right.bind (run row22008Orientation.signs 6 0x73b8b73173b9b39771b5b381)) = box22008_3_gram6_run0 := by decide +kernel

private theorem box22008_3_gram6_run : box22008_3_gram2_right.bind (run row22008Orientation.signs 6 0x73b8b73173b9b39771b5b381) = box22008_3_gram6_run0 :=
  box22008_3_gram6_run0_eq

def box22008_3_gram6 : Tree 12 := .close 6 0x73b8b73173b9b39771b5b381
private theorem box22008_3_gram6_checked : box22008_3_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_3_gram6_run (by decide +kernel)

def box22008_3_gram2 : Tree 12 := .split 1 0x73b9 1 11 (60482165491875) box22008_3_gram3 box22008_3_gram6
private theorem box22008_3_gram2_checked : box22008_3_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_3_gram2_run box22008_3_gram2_left_eq box22008_3_gram2_right_eq box22008_3_gram3_checked box22008_3_gram6_checked

private def box22008_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram1_right.bind (run row22008Orientation.signs 3 0x73b8a2b5b273))).map Grid.toRows)
private def box22008_3_gram7_run0 : Option (Grid 12) := box22008_3_gram7_run0Rows.map Grid.ofRows
private theorem box22008_3_gram7_run0_eq : (box22008_3_gram1_right.bind (run row22008Orientation.signs 3 0x73b8a2b5b273)) = box22008_3_gram7_run0 := by decide +kernel

private theorem box22008_3_gram7_run : box22008_3_gram1_right.bind (run row22008Orientation.signs 3 0x73b8a2b5b273) = box22008_3_gram7_run0 :=
  box22008_3_gram7_run0_eq

private def box22008_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram7_run0 0 0 1 11 (63438831470442) false).map Grid.toRows)
private def box22008_3_gram7_left : Option (Grid 12) := box22008_3_gram7_leftRows.map Grid.ofRows
private theorem box22008_3_gram7_left_eq : splitChild? row22008Orientation.signs box22008_3_gram7_run0 0 0 1 11 (63438831470442) false = box22008_3_gram7_left := by decide +kernel

private def box22008_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram7_run0 0 0 1 11 (63438831470442) true).map Grid.toRows)
private def box22008_3_gram7_right : Option (Grid 12) := box22008_3_gram7_rightRows.map Grid.ofRows
private theorem box22008_3_gram7_right_eq : splitChild? row22008Orientation.signs box22008_3_gram7_run0 0 0 1 11 (63438831470442) true = box22008_3_gram7_right := by decide +kernel

private def box22008_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram7_left.bind (run row22008Orientation.signs 1 0xa1b8))).map Grid.toRows)
private def box22008_3_gram8_run0 : Option (Grid 12) := box22008_3_gram8_run0Rows.map Grid.ofRows
private theorem box22008_3_gram8_run0_eq : (box22008_3_gram7_left.bind (run row22008Orientation.signs 1 0xa1b8)) = box22008_3_gram8_run0 := by decide +kernel

private theorem box22008_3_gram8_run : box22008_3_gram7_left.bind (run row22008Orientation.signs 1 0xa1b8) = box22008_3_gram8_run0 :=
  box22008_3_gram8_run0_eq

private def box22008_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram8_run0 0 0 3 11 (-110815429246939) false).map Grid.toRows)
private def box22008_3_gram8_left : Option (Grid 12) := box22008_3_gram8_leftRows.map Grid.ofRows
private theorem box22008_3_gram8_left_eq : splitChild? row22008Orientation.signs box22008_3_gram8_run0 0 0 3 11 (-110815429246939) false = box22008_3_gram8_left := by decide +kernel

private def box22008_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram8_run0 0 0 3 11 (-110815429246939) true).map Grid.toRows)
private def box22008_3_gram8_right : Option (Grid 12) := box22008_3_gram8_rightRows.map Grid.ofRows
private theorem box22008_3_gram8_right_eq : splitChild? row22008Orientation.signs box22008_3_gram8_run0 0 0 3 11 (-110815429246939) true = box22008_3_gram8_right := by decide +kernel

private def box22008_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram8_left.bind (run row22008Orientation.signs 27 0x906494a3403143212130321021a4a25343a22130a1b442313210b4a884a343a284212130321021a4a2538253321021a4a273a253a3b8))).map Grid.toRows)
private def box22008_3_gram9_run0 : Option (Grid 12) := box22008_3_gram9_run0Rows.map Grid.ofRows
private theorem box22008_3_gram9_run0_eq : (box22008_3_gram8_left.bind (run row22008Orientation.signs 27 0x906494a3403143212130321021a4a25343a22130a1b442313210b4a884a343a284212130321021a4a2538253321021a4a273a253a3b8)) = box22008_3_gram9_run0 := by decide +kernel

private theorem box22008_3_gram9_run : box22008_3_gram8_left.bind (run row22008Orientation.signs 27 0x906494a3403143212130321021a4a25343a22130a1b442313210b4a884a343a284212130321021a4a2538253321021a4a273a253a3b8) = box22008_3_gram9_run0 :=
  box22008_3_gram9_run0_eq

def box22008_3_gram9 : Tree 12 := .close 27 0x906494a3403143212130321021a4a25343a22130a1b442313210b4a884a343a284212130321021a4a2538253321021a4a273a253a3b8
private theorem box22008_3_gram9_checked : box22008_3_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box22008_3_gram9_run (by decide +kernel)

private def box22008_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram8_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231))).map Grid.toRows)
private def box22008_3_gram10_run0 : Option (Grid 12) := box22008_3_gram10_run0Rows.map Grid.ofRows
private theorem box22008_3_gram10_run0_eq : (box22008_3_gram8_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231)) = box22008_3_gram10_run0 := by decide +kernel

private theorem box22008_3_gram10_run : box22008_3_gram8_right.bind (run row22008Orientation.signs 5 0x32b5b27575b3b753b231) = box22008_3_gram10_run0 :=
  box22008_3_gram10_run0_eq

def box22008_3_gram10 : Tree 12 := .close 5 0x32b5b27575b3b753b231
private theorem box22008_3_gram10_checked : box22008_3_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box22008_3_gram10_run (by decide +kernel)

def box22008_3_gram8 : Tree 12 := .split 1 0xa1b8 3 11 (-110815429246939) box22008_3_gram9 box22008_3_gram10
private theorem box22008_3_gram8_checked : box22008_3_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box22008_3_gram8_run box22008_3_gram8_left_eq box22008_3_gram8_right_eq box22008_3_gram9_checked box22008_3_gram10_checked

private def box22008_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram7_right.bind (run row22008Orientation.signs 8 0xa273a253a3b8a7b5b37571b871b5b051))).map Grid.toRows)
private def box22008_3_gram11_run0 : Option (Grid 12) := box22008_3_gram11_run0Rows.map Grid.ofRows
private theorem box22008_3_gram11_run0_eq : (box22008_3_gram7_right.bind (run row22008Orientation.signs 8 0xa273a253a3b8a7b5b37571b871b5b051)) = box22008_3_gram11_run0 := by decide +kernel

private theorem box22008_3_gram11_run : box22008_3_gram7_right.bind (run row22008Orientation.signs 8 0xa273a253a3b8a7b5b37571b871b5b051) = box22008_3_gram11_run0 :=
  box22008_3_gram11_run0_eq

private def box22008_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram11_run0 0 0 3 11 (-111170621111194) false).map Grid.toRows)
private def box22008_3_gram11_left : Option (Grid 12) := box22008_3_gram11_leftRows.map Grid.ofRows
private theorem box22008_3_gram11_left_eq : splitChild? row22008Orientation.signs box22008_3_gram11_run0 0 0 3 11 (-111170621111194) false = box22008_3_gram11_left := by decide +kernel

private def box22008_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram11_run0 0 0 3 11 (-111170621111194) true).map Grid.toRows)
private def box22008_3_gram11_right : Option (Grid 12) := box22008_3_gram11_rightRows.map Grid.ofRows
private theorem box22008_3_gram11_right_eq : splitChild? row22008Orientation.signs box22008_3_gram11_run0 0 0 3 11 (-111170621111194) true = box22008_3_gram11_right := by decide +kernel

private def box22008_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram11_left.bind (run row22008Orientation.signs 32 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a88064908384bab4a8806484bab4a884bab4a884bab4a886756592b490946084bab4a895a384a392a39083a273a25343a2b49073b9a3b8869798b391b3b083))).map Grid.toRows)
private def box22008_3_gram12_run0 : Option (Grid 12) := box22008_3_gram12_run0Rows.map Grid.ofRows
private theorem box22008_3_gram12_run0_eq : (box22008_3_gram11_left.bind (run row22008Orientation.signs 32 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a88064908384bab4a8806484bab4a884bab4a884bab4a886756592b490946084bab4a895a384a392a39083a273a25343a2b49073b9a3b8869798b391b3b083)) = box22008_3_gram12_run0 := by decide +kernel

private def box22008_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram12_run0.bind (run row22008Orientation.signs 31 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084ba))).map Grid.toRows)
private def box22008_3_gram12_run32 : Option (Grid 12) := box22008_3_gram12_run32Rows.map Grid.ofRows
private theorem box22008_3_gram12_run32_eq : (box22008_3_gram12_run0.bind (run row22008Orientation.signs 31 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084ba)) = box22008_3_gram12_run32 := by decide +kernel

private theorem box22008_3_gram12_run : box22008_3_gram11_left.bind (run row22008Orientation.signs 63 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a88064908384bab4a8806484bab4a884bab4a884bab4a886756592b490946084bab4a895a384a392a39083a273a25343a2b49073b9a3b8869798b391b3b083) = box22008_3_gram12_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a88064908384bab4a8806484bab4a884bab4a884bab4a886756592b490946084bab4a895a384a392a39083a273a25343a2b49073b9a3b8869798b391b3b083 box22008_3_gram12_run0_eq (box22008_3_gram12_run32_eq)

private def box22008_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram12_run32 0 0 1 11 (85666470086820) false).map Grid.toRows)
private def box22008_3_gram12_left : Option (Grid 12) := box22008_3_gram12_leftRows.map Grid.ofRows
private theorem box22008_3_gram12_left_eq : splitChild? row22008Orientation.signs box22008_3_gram12_run32 0 0 1 11 (85666470086820) false = box22008_3_gram12_left := by decide +kernel

private def box22008_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_3_gram12_run32 0 0 1 11 (85666470086820) true).map Grid.toRows)
private def box22008_3_gram12_right : Option (Grid 12) := box22008_3_gram12_rightRows.map Grid.ofRows
private theorem box22008_3_gram12_right_eq : splitChild? row22008Orientation.signs box22008_3_gram12_run32 0 0 1 11 (85666470086820) true = box22008_3_gram12_right := by decide +kernel

private def box22008_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram12_left.bind (run row22008Orientation.signs 32 0x91a4a194a164a693a19391636372948194606310321084bab4a891b761b771b621a46184908361b0b690b490946084baa1b8b4a8a1b480649083b781b051b4909460))).map Grid.toRows)
private def box22008_3_gram13_run0 : Option (Grid 12) := box22008_3_gram13_run0Rows.map Grid.ofRows
private theorem box22008_3_gram13_run0_eq : (box22008_3_gram12_left.bind (run row22008Orientation.signs 32 0x91a4a194a164a693a19391636372948194606310321084bab4a891b761b771b621a46184908361b0b690b490946084baa1b8b4a8a1b480649083b781b051b4909460)) = box22008_3_gram13_run0 := by decide +kernel

private def box22008_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram13_run0.bind (run row22008Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box22008_3_gram13_run32 : Option (Grid 12) := box22008_3_gram13_run32Rows.map Grid.ofRows
private theorem box22008_3_gram13_run32_eq : (box22008_3_gram13_run0.bind (run row22008Orientation.signs 1 0x91a4)) = box22008_3_gram13_run32 := by decide +kernel

private theorem box22008_3_gram13_run : box22008_3_gram12_left.bind (run row22008Orientation.signs 33 0x91a4a194a164a693a19391636372948194606310321084bab4a891b761b771b621a46184908361b0b690b490946084baa1b8b4a8a1b480649083b781b051b4909460) = box22008_3_gram13_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0x91a4a194a164a693a19391636372948194606310321084bab4a891b761b771b621a46184908361b0b690b490946084baa1b8b4a8a1b480649083b781b051b4909460 box22008_3_gram13_run0_eq (box22008_3_gram13_run32_eq)

def box22008_3_gram13 : Tree 12 := .close 33 0x91a4a194a164a693a19391636372948194606310321084bab4a891b761b771b621a46184908361b0b690b490946084baa1b8b4a8a1b480649083b781b051b4909460
private theorem box22008_3_gram13_checked : box22008_3_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box22008_3_gram13_run (by decide +kernel)

private def box22008_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram12_right.bind (run row22008Orientation.signs 32 0x91b881b771b6b17671b591a46184a164a6936372753273b18491b7819481867161b0b690946084baa1b871b8b4a891b781b761b771b591b39083b781b051b690b490))).map Grid.toRows)
private def box22008_3_gram14_run0 : Option (Grid 12) := box22008_3_gram14_run0Rows.map Grid.ofRows
private theorem box22008_3_gram14_run0_eq : (box22008_3_gram12_right.bind (run row22008Orientation.signs 32 0x91b881b771b6b17671b591a46184a164a6936372753273b18491b7819481867161b0b690946084baa1b871b8b4a891b781b761b771b591b39083b781b051b690b490)) = box22008_3_gram14_run0 := by decide +kernel

private def box22008_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram14_run0.bind (run row22008Orientation.signs 1 0x91b8))).map Grid.toRows)
private def box22008_3_gram14_run32 : Option (Grid 12) := box22008_3_gram14_run32Rows.map Grid.ofRows
private theorem box22008_3_gram14_run32_eq : (box22008_3_gram14_run0.bind (run row22008Orientation.signs 1 0x91b8)) = box22008_3_gram14_run32 := by decide +kernel

private theorem box22008_3_gram14_run : box22008_3_gram12_right.bind (run row22008Orientation.signs 33 0x91b881b771b6b17671b591a46184a164a6936372753273b18491b7819481867161b0b690946084baa1b871b8b4a891b781b761b771b591b39083b781b051b690b490) = box22008_3_gram14_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0x91b881b771b6b17671b591a46184a164a6936372753273b18491b7819481867161b0b690946084baa1b871b8b4a891b781b761b771b591b39083b781b051b690b490 box22008_3_gram14_run0_eq (box22008_3_gram14_run32_eq)

def box22008_3_gram14 : Tree 12 := .close 33 0x91b881b771b6b17671b591a46184a164a6936372753273b18491b7819481867161b0b690946084baa1b871b8b4a891b781b761b771b591b39083b781b051b690b490
private theorem box22008_3_gram14_checked : box22008_3_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_3_gram14_run (by decide +kernel)

def box22008_3_gram12 : Tree 12 := .split 63 0x84bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a880649083b490946084bab4a88064908384bab4a8806484bab4a884bab4a884bab4a886756592b490946084bab4a895a384a392a39083a273a25343a2b49073b9a3b8869798b391b3b083 1 11 (85666470086820) box22008_3_gram13 box22008_3_gram14
private theorem box22008_3_gram12_checked : box22008_3_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box22008_3_gram12_run box22008_3_gram12_left_eq box22008_3_gram12_right_eq box22008_3_gram13_checked box22008_3_gram14_checked

private def box22008_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram11_right.bind (run row22008Orientation.signs 1 0x73b5))).map Grid.toRows)
private def box22008_3_gram15_run0 : Option (Grid 12) := box22008_3_gram15_run0Rows.map Grid.ofRows
private theorem box22008_3_gram15_run0_eq : (box22008_3_gram11_right.bind (run row22008Orientation.signs 1 0x73b5)) = box22008_3_gram15_run0 := by decide +kernel

private theorem box22008_3_gram15_run : box22008_3_gram11_right.bind (run row22008Orientation.signs 1 0x73b5) = box22008_3_gram15_run0 :=
  box22008_3_gram15_run0_eq

def box22008_3_gram15 : Tree 12 := .close 1 0x73b5
private theorem box22008_3_gram15_checked : box22008_3_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box22008_3_gram15_run (by decide +kernel)

def box22008_3_gram11 : Tree 12 := .split 8 0xa273a253a3b8a7b5b37571b871b5b051 3 11 (-111170621111194) box22008_3_gram12 box22008_3_gram15
private theorem box22008_3_gram11_checked : box22008_3_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box22008_3_gram11_run box22008_3_gram11_left_eq box22008_3_gram11_right_eq box22008_3_gram12_checked box22008_3_gram15_checked

def box22008_3_gram7 : Tree 12 := .split 3 0x73b8a2b5b273 1 11 (63438831470442) box22008_3_gram8 box22008_3_gram11
private theorem box22008_3_gram7_checked : box22008_3_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_3_gram7_run box22008_3_gram7_left_eq box22008_3_gram7_right_eq box22008_3_gram8_checked box22008_3_gram11_checked

def box22008_3_gram1 : Tree 12 := .split 14 0x32108253215321303210215321303210215321303210215321303210 3 11 (-141373792078220) box22008_3_gram2 box22008_3_gram7
private theorem box22008_3_gram1_checked : box22008_3_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_3_gram1_run box22008_3_gram1_left_eq box22008_3_gram1_right_eq box22008_3_gram2_checked box22008_3_gram7_checked

private def box22008_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_3_gram0_right.bind (run row22008Orientation.signs 4 0xb18771b5b153b351))).map Grid.toRows)
private def box22008_3_gram16_run0 : Option (Grid 12) := box22008_3_gram16_run0Rows.map Grid.ofRows
private theorem box22008_3_gram16_run0_eq : (box22008_3_gram0_right.bind (run row22008Orientation.signs 4 0xb18771b5b153b351)) = box22008_3_gram16_run0 := by decide +kernel

private theorem box22008_3_gram16_run : box22008_3_gram0_right.bind (run row22008Orientation.signs 4 0xb18771b5b153b351) = box22008_3_gram16_run0 :=
  box22008_3_gram16_run0_eq

def box22008_3_gram16 : Tree 12 := .close 4 0xb18771b5b153b351
private theorem box22008_3_gram16_checked : box22008_3_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_3_gram16_run (by decide +kernel)

def box22008_3_gram0 : Tree 12 := .split 23 0x215321303210a587a7b521538051502121303210b3757183a57321532130321084ba95b773857185215394602130 1 11 (107894108703199) box22008_3_gram1 box22008_3_gram16
private theorem box22008_3_gram0_checked : box22008_3_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_3_start = true :=
  Tree.checkToFrom_split_eq box22008_3_gram0_run box22008_3_gram0_left_eq box22008_3_gram0_right_eq box22008_3_gram1_checked box22008_3_gram16_checked

def box22008_3 : CoherenceTree 12 := .box box22008_3_gram0

theorem box22008_3_checked : box22008_3.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22008_3_gram0)
    box22008_3_start_eq box22008_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
