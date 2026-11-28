module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13233_8_start : Option (Grid 12) := box13233_8_startRows.map Grid.ofRows
private theorem box13233_8_start_eq : (some (angleStart row13233Pattern row13233Cuts (206743370393976, 207112806300908))) = box13233_8_start := by decide +kernel

private def box13233_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_start.bind (run row13233Orientation.signs 4 0xb197b791a9719174))).map Grid.toRows)
private def box13233_8_gram0_run0 : Option (Grid 12) := box13233_8_gram0_run0Rows.map Grid.ofRows
private theorem box13233_8_gram0_run0_eq : (box13233_8_start.bind (run row13233Orientation.signs 4 0xb197b791a9719174)) = box13233_8_gram0_run0 := by decide +kernel

private theorem box13233_8_gram0_run : box13233_8_start.bind (run row13233Orientation.signs 4 0xb197b791a9719174) = box13233_8_gram0_run0 :=
  box13233_8_gram0_run0_eq

private def box13233_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram0_run0 0 0 4 8 (113074563924144) false).map Grid.toRows)
private def box13233_8_gram0_left : Option (Grid 12) := box13233_8_gram0_leftRows.map Grid.ofRows
private theorem box13233_8_gram0_left_eq : splitChild? row13233Orientation.signs box13233_8_gram0_run0 0 0 4 8 (113074563924144) false = box13233_8_gram0_left := by decide +kernel

private def box13233_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram0_run0 0 0 4 8 (113074563924144) true).map Grid.toRows)
private def box13233_8_gram0_right : Option (Grid 12) := box13233_8_gram0_rightRows.map Grid.ofRows
private theorem box13233_8_gram0_right_eq : splitChild? row13233Orientation.signs box13233_8_gram0_run0 0 0 4 8 (113074563924144) true = box13233_8_gram0_right := by decide +kernel

private def box13233_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram0_left.bind (run row13233Orientation.signs 1 0x4387))).map Grid.toRows)
private def box13233_8_gram1_run0 : Option (Grid 12) := box13233_8_gram1_run0Rows.map Grid.ofRows
private theorem box13233_8_gram1_run0_eq : (box13233_8_gram0_left.bind (run row13233Orientation.signs 1 0x4387)) = box13233_8_gram1_run0 := by decide +kernel

private theorem box13233_8_gram1_run : box13233_8_gram0_left.bind (run row13233Orientation.signs 1 0x4387) = box13233_8_gram1_run0 :=
  box13233_8_gram1_run0_eq

private def box13233_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram1_run0 0 0 8 10 (-100266977152672) false).map Grid.toRows)
private def box13233_8_gram1_left : Option (Grid 12) := box13233_8_gram1_leftRows.map Grid.ofRows
private theorem box13233_8_gram1_left_eq : splitChild? row13233Orientation.signs box13233_8_gram1_run0 0 0 8 10 (-100266977152672) false = box13233_8_gram1_left := by decide +kernel

private def box13233_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram1_run0 0 0 8 10 (-100266977152672) true).map Grid.toRows)
private def box13233_8_gram1_right : Option (Grid 12) := box13233_8_gram1_rightRows.map Grid.ofRows
private theorem box13233_8_gram1_right_eq : splitChild? row13233Orientation.signs box13233_8_gram1_run0 0 0 8 10 (-100266977152672) true = box13233_8_gram1_right := by decide +kernel

private def box13233_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_8_gram2_run0 : Option (Grid 12) := box13233_8_gram2_run0Rows.map Grid.ofRows
private theorem box13233_8_gram2_run0_eq : (box13233_8_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_8_gram2_run0 := by decide +kernel

private theorem box13233_8_gram2_run : box13233_8_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_8_gram2_run0 :=
  box13233_8_gram2_run0_eq

def box13233_8_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_8_gram2_checked : box13233_8_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram2_run (by decide +kernel)

private def box13233_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram1_right.bind (run row13233Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box13233_8_gram3_run0 : Option (Grid 12) := box13233_8_gram3_run0Rows.map Grid.ofRows
private theorem box13233_8_gram3_run0_eq : (box13233_8_gram1_right.bind (run row13233Orientation.signs 6 0x431040314310403143104031)) = box13233_8_gram3_run0 := by decide +kernel

private theorem box13233_8_gram3_run : box13233_8_gram1_right.bind (run row13233Orientation.signs 6 0x431040314310403143104031) = box13233_8_gram3_run0 :=
  box13233_8_gram3_run0_eq

private def box13233_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram3_run0 0 0 4 8 (67652799161118) false).map Grid.toRows)
private def box13233_8_gram3_left : Option (Grid 12) := box13233_8_gram3_leftRows.map Grid.ofRows
private theorem box13233_8_gram3_left_eq : splitChild? row13233Orientation.signs box13233_8_gram3_run0 0 0 4 8 (67652799161118) false = box13233_8_gram3_left := by decide +kernel

private def box13233_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram3_run0 0 0 4 8 (67652799161118) true).map Grid.toRows)
private def box13233_8_gram3_right : Option (Grid 12) := box13233_8_gram3_rightRows.map Grid.ofRows
private theorem box13233_8_gram3_right_eq : splitChild? row13233Orientation.signs box13233_8_gram3_run0 0 0 4 8 (67652799161118) true = box13233_8_gram3_right := by decide +kernel

private def box13233_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram3_left.bind (run row13233Orientation.signs 6 0x807470434031431040314387))).map Grid.toRows)
private def box13233_8_gram4_run0 : Option (Grid 12) := box13233_8_gram4_run0Rows.map Grid.ofRows
private theorem box13233_8_gram4_run0_eq : (box13233_8_gram3_left.bind (run row13233Orientation.signs 6 0x807470434031431040314387)) = box13233_8_gram4_run0 := by decide +kernel

private theorem box13233_8_gram4_run : box13233_8_gram3_left.bind (run row13233Orientation.signs 6 0x807470434031431040314387) = box13233_8_gram4_run0 :=
  box13233_8_gram4_run0_eq

def box13233_8_gram4 : Tree 12 := .close 6 0x807470434031431040314387
private theorem box13233_8_gram4_checked : box13233_8_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram4_run (by decide +kernel)

private def box13233_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram3_right.bind (run row13233Orientation.signs 2 0x90414387))).map Grid.toRows)
private def box13233_8_gram5_run0 : Option (Grid 12) := box13233_8_gram5_run0Rows.map Grid.ofRows
private theorem box13233_8_gram5_run0_eq : (box13233_8_gram3_right.bind (run row13233Orientation.signs 2 0x90414387)) = box13233_8_gram5_run0 := by decide +kernel

private theorem box13233_8_gram5_run : box13233_8_gram3_right.bind (run row13233Orientation.signs 2 0x90414387) = box13233_8_gram5_run0 :=
  box13233_8_gram5_run0_eq

private def box13233_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram5_run0 0 0 8 10 (-61249005775382) false).map Grid.toRows)
private def box13233_8_gram5_left : Option (Grid 12) := box13233_8_gram5_leftRows.map Grid.ofRows
private theorem box13233_8_gram5_left_eq : splitChild? row13233Orientation.signs box13233_8_gram5_run0 0 0 8 10 (-61249005775382) false = box13233_8_gram5_left := by decide +kernel

private def box13233_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram5_run0 0 0 8 10 (-61249005775382) true).map Grid.toRows)
private def box13233_8_gram5_right : Option (Grid 12) := box13233_8_gram5_rightRows.map Grid.ofRows
private theorem box13233_8_gram5_right_eq : splitChild? row13233Orientation.signs box13233_8_gram5_run0 0 0 8 10 (-61249005775382) true = box13233_8_gram5_right := by decide +kernel

private def box13233_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram5_left.bind (run row13233Orientation.signs 6 0x8431431081a781a34031a387))).map Grid.toRows)
private def box13233_8_gram6_run0 : Option (Grid 12) := box13233_8_gram6_run0Rows.map Grid.ofRows
private theorem box13233_8_gram6_run0_eq : (box13233_8_gram5_left.bind (run row13233Orientation.signs 6 0x8431431081a781a34031a387)) = box13233_8_gram6_run0 := by decide +kernel

private theorem box13233_8_gram6_run : box13233_8_gram5_left.bind (run row13233Orientation.signs 6 0x8431431081a781a34031a387) = box13233_8_gram6_run0 :=
  box13233_8_gram6_run0_eq

def box13233_8_gram6 : Tree 12 := .close 6 0x8431431081a781a34031a387
private theorem box13233_8_gram6_checked : box13233_8_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram6_run (by decide +kernel)

private def box13233_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram5_right.bind (run row13233Orientation.signs 8 0x43104031431040314310b041a0414031))).map Grid.toRows)
private def box13233_8_gram7_run0 : Option (Grid 12) := box13233_8_gram7_run0Rows.map Grid.ofRows
private theorem box13233_8_gram7_run0_eq : (box13233_8_gram5_right.bind (run row13233Orientation.signs 8 0x43104031431040314310b041a0414031)) = box13233_8_gram7_run0 := by decide +kernel

private theorem box13233_8_gram7_run : box13233_8_gram5_right.bind (run row13233Orientation.signs 8 0x43104031431040314310b041a0414031) = box13233_8_gram7_run0 :=
  box13233_8_gram7_run0_eq

private def box13233_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram7_run0 0 0 4 8 (90363681542631) false).map Grid.toRows)
private def box13233_8_gram7_left : Option (Grid 12) := box13233_8_gram7_leftRows.map Grid.ofRows
private theorem box13233_8_gram7_left_eq : splitChild? row13233Orientation.signs box13233_8_gram7_run0 0 0 4 8 (90363681542631) false = box13233_8_gram7_left := by decide +kernel

private def box13233_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram7_run0 0 0 4 8 (90363681542631) true).map Grid.toRows)
private def box13233_8_gram7_right : Option (Grid 12) := box13233_8_gram7_rightRows.map Grid.ofRows
private theorem box13233_8_gram7_right_eq : splitChild? row13233Orientation.signs box13233_8_gram7_run0 0 0 4 8 (90363681542631) true = box13233_8_gram7_right := by decide +kernel

private def box13233_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram7_left.bind (run row13233Orientation.signs 5 0x30414387748343877483))).map Grid.toRows)
private def box13233_8_gram8_run0 : Option (Grid 12) := box13233_8_gram8_run0Rows.map Grid.ofRows
private theorem box13233_8_gram8_run0_eq : (box13233_8_gram7_left.bind (run row13233Orientation.signs 5 0x30414387748343877483)) = box13233_8_gram8_run0 := by decide +kernel

private theorem box13233_8_gram8_run : box13233_8_gram7_left.bind (run row13233Orientation.signs 5 0x30414387748343877483) = box13233_8_gram8_run0 :=
  box13233_8_gram8_run0_eq

def box13233_8_gram8 : Tree 12 := .close 5 0x30414387748343877483
private theorem box13233_8_gram8_checked : box13233_8_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram8_run (by decide +kernel)

private def box13233_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram7_right.bind (run row13233Orientation.signs 32 0x60b94387b096b0a4a0849084748380434031431060b94387b0a4a08440314310748340314310b0a84387a084908474838043403143104387748340314310438774834031431040314387b8a4))).map Grid.toRows)
private def box13233_8_gram9_run0 : Option (Grid 12) := box13233_8_gram9_run0Rows.map Grid.ofRows
private theorem box13233_8_gram9_run0_eq : (box13233_8_gram7_right.bind (run row13233Orientation.signs 32 0x60b94387b096b0a4a0849084748380434031431060b94387b0a4a08440314310748340314310b0a84387a084908474838043403143104387748340314310438774834031431040314387b8a4)) = box13233_8_gram9_run0 := by decide +kernel

private def box13233_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram9_run0.bind (run row13233Orientation.signs 6 0x60b94387b096b0a4a0849084))).map Grid.toRows)
private def box13233_8_gram9_run32 : Option (Grid 12) := box13233_8_gram9_run32Rows.map Grid.ofRows
private theorem box13233_8_gram9_run32_eq : (box13233_8_gram9_run0.bind (run row13233Orientation.signs 6 0x60b94387b096b0a4a0849084)) = box13233_8_gram9_run32 := by decide +kernel

private theorem box13233_8_gram9_run : box13233_8_gram7_right.bind (run row13233Orientation.signs 38 0x60b94387b096b0a4a0849084748380434031431060b94387b0a4a08440314310748340314310b0a84387a084908474838043403143104387748340314310438774834031431040314387b8a4) = box13233_8_gram9_run32 :=
  run_from_eq row13233Orientation.signs 32 6 0x60b94387b096b0a4a0849084748380434031431060b94387b0a4a08440314310748340314310b0a84387a084908474838043403143104387748340314310438774834031431040314387b8a4 box13233_8_gram9_run0_eq (box13233_8_gram9_run32_eq)

private def box13233_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram9_run32 0 0 8 10 (-41740020086737) false).map Grid.toRows)
private def box13233_8_gram9_left : Option (Grid 12) := box13233_8_gram9_leftRows.map Grid.ofRows
private theorem box13233_8_gram9_left_eq : splitChild? row13233Orientation.signs box13233_8_gram9_run32 0 0 8 10 (-41740020086737) false = box13233_8_gram9_left := by decide +kernel

private def box13233_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram9_run32 0 0 8 10 (-41740020086737) true).map Grid.toRows)
private def box13233_8_gram9_right : Option (Grid 12) := box13233_8_gram9_rightRows.map Grid.ofRows
private theorem box13233_8_gram9_right_eq : splitChild? row13233Orientation.signs box13233_8_gram9_run32 0 0 8 10 (-41740020086737) true = box13233_8_gram9_right := by decide +kernel

private def box13233_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram9_left.bind (run row13233Orientation.signs 2 0x83a7a384))).map Grid.toRows)
private def box13233_8_gram10_run0 : Option (Grid 12) := box13233_8_gram10_run0Rows.map Grid.ofRows
private theorem box13233_8_gram10_run0_eq : (box13233_8_gram9_left.bind (run row13233Orientation.signs 2 0x83a7a384)) = box13233_8_gram10_run0 := by decide +kernel

private theorem box13233_8_gram10_run : box13233_8_gram9_left.bind (run row13233Orientation.signs 2 0x83a7a384) = box13233_8_gram10_run0 :=
  box13233_8_gram10_run0_eq

def box13233_8_gram10 : Tree 12 := .close 2 0x83a7a384
private theorem box13233_8_gram10_checked : box13233_8_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram10_run (by decide +kernel)

private def box13233_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram9_right.bind (run row13233Orientation.signs 26 0x409890a6a0b4a084a974748380434031431060b9b0a8438790a6b096a0b4b9a4b8a4a984a0849084a974748380434031b8404310))).map Grid.toRows)
private def box13233_8_gram11_run0 : Option (Grid 12) := box13233_8_gram11_run0Rows.map Grid.ofRows
private theorem box13233_8_gram11_run0_eq : (box13233_8_gram9_right.bind (run row13233Orientation.signs 26 0x409890a6a0b4a084a974748380434031431060b9b0a8438790a6b096a0b4b9a4b8a4a984a0849084a974748380434031b8404310)) = box13233_8_gram11_run0 := by decide +kernel

private theorem box13233_8_gram11_run : box13233_8_gram9_right.bind (run row13233Orientation.signs 26 0x409890a6a0b4a084a974748380434031431060b9b0a8438790a6b096a0b4b9a4b8a4a984a0849084a974748380434031b8404310) = box13233_8_gram11_run0 :=
  box13233_8_gram11_run0_eq

def box13233_8_gram11 : Tree 12 := .close 26 0x409890a6a0b4a084a974748380434031431060b9b0a8438790a6b096a0b4b9a4b8a4a984a0849084a974748380434031b8404310
private theorem box13233_8_gram11_checked : box13233_8_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box13233_8_gram11_run (by decide +kernel)

def box13233_8_gram9 : Tree 12 := .split 38 0x60b94387b096b0a4a0849084748380434031431060b94387b0a4a08440314310748340314310b0a84387a084908474838043403143104387748340314310438774834031431040314387b8a4 8 10 (-41740020086737) box13233_8_gram10 box13233_8_gram11
private theorem box13233_8_gram9_checked : box13233_8_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram9_run box13233_8_gram9_left_eq box13233_8_gram9_right_eq box13233_8_gram10_checked box13233_8_gram11_checked

def box13233_8_gram7 : Tree 12 := .split 8 0x43104031431040314310b041a0414031 4 8 (90363681542631) box13233_8_gram8 box13233_8_gram9
private theorem box13233_8_gram7_checked : box13233_8_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram7_run box13233_8_gram7_left_eq box13233_8_gram7_right_eq box13233_8_gram8_checked box13233_8_gram9_checked

def box13233_8_gram5 : Tree 12 := .split 2 0x90414387 8 10 (-61249005775382) box13233_8_gram6 box13233_8_gram7
private theorem box13233_8_gram5_checked : box13233_8_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram5_run box13233_8_gram5_left_eq box13233_8_gram5_right_eq box13233_8_gram6_checked box13233_8_gram7_checked

def box13233_8_gram3 : Tree 12 := .split 6 0x431040314310403143104031 4 8 (67652799161118) box13233_8_gram4 box13233_8_gram5
private theorem box13233_8_gram3_checked : box13233_8_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram3_run box13233_8_gram3_left_eq box13233_8_gram3_right_eq box13233_8_gram4_checked box13233_8_gram5_checked

def box13233_8_gram1 : Tree 12 := .split 1 0x4387 8 10 (-100266977152672) box13233_8_gram2 box13233_8_gram3
private theorem box13233_8_gram1_checked : box13233_8_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_8_gram1_run box13233_8_gram1_left_eq box13233_8_gram1_right_eq box13233_8_gram2_checked box13233_8_gram3_checked

private def box13233_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram0_right.bind (run row13233Orientation.signs 14 0xb1a7b741b1a7b741b1a7b741b1a7b741b1a7b74184ba64a85487a894))).map Grid.toRows)
private def box13233_8_gram12_run0 : Option (Grid 12) := box13233_8_gram12_run0Rows.map Grid.ofRows
private theorem box13233_8_gram12_run0_eq : (box13233_8_gram0_right.bind (run row13233Orientation.signs 14 0xb1a7b741b1a7b741b1a7b741b1a7b741b1a7b74184ba64a85487a894)) = box13233_8_gram12_run0 := by decide +kernel

private theorem box13233_8_gram12_run : box13233_8_gram0_right.bind (run row13233Orientation.signs 14 0xb1a7b741b1a7b741b1a7b741b1a7b741b1a7b74184ba64a85487a894) = box13233_8_gram12_run0 :=
  box13233_8_gram12_run0_eq

private def box13233_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram12_run0 0 0 8 10 (-77963383657133) false).map Grid.toRows)
private def box13233_8_gram12_left : Option (Grid 12) := box13233_8_gram12_leftRows.map Grid.ofRows
private theorem box13233_8_gram12_left_eq : splitChild? row13233Orientation.signs box13233_8_gram12_run0 0 0 8 10 (-77963383657133) false = box13233_8_gram12_left := by decide +kernel

private def box13233_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram12_run0 0 0 8 10 (-77963383657133) true).map Grid.toRows)
private def box13233_8_gram12_right : Option (Grid 12) := box13233_8_gram12_rightRows.map Grid.ofRows
private theorem box13233_8_gram12_right_eq : splitChild? row13233Orientation.signs box13233_8_gram12_run0 0 0 8 10 (-77963383657133) true = box13233_8_gram12_right := by decide +kernel

private def box13233_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram12_left.bind (run row13233Orientation.signs 10 0x843184ba43b8b3a8b8a781a7a387b385b8a4b741))).map Grid.toRows)
private def box13233_8_gram13_run0 : Option (Grid 12) := box13233_8_gram13_run0Rows.map Grid.ofRows
private theorem box13233_8_gram13_run0_eq : (box13233_8_gram12_left.bind (run row13233Orientation.signs 10 0x843184ba43b8b3a8b8a781a7a387b385b8a4b741)) = box13233_8_gram13_run0 := by decide +kernel

private theorem box13233_8_gram13_run : box13233_8_gram12_left.bind (run row13233Orientation.signs 10 0x843184ba43b8b3a8b8a781a7a387b385b8a4b741) = box13233_8_gram13_run0 :=
  box13233_8_gram13_run0_eq

def box13233_8_gram13 : Tree 12 := .close 10 0x843184ba43b8b3a8b8a781a7a387b385b8a4b741
private theorem box13233_8_gram13_checked : box13233_8_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram13_run (by decide +kernel)

private def box13233_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram12_right.bind (run row13233Orientation.signs 1 0x84ba))).map Grid.toRows)
private def box13233_8_gram14_run0 : Option (Grid 12) := box13233_8_gram14_run0Rows.map Grid.ofRows
private theorem box13233_8_gram14_run0_eq : (box13233_8_gram12_right.bind (run row13233Orientation.signs 1 0x84ba)) = box13233_8_gram14_run0 := by decide +kernel

private theorem box13233_8_gram14_run : box13233_8_gram12_right.bind (run row13233Orientation.signs 1 0x84ba) = box13233_8_gram14_run0 :=
  box13233_8_gram14_run0_eq

private def box13233_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram14_run0 0 0 4 8 (142692449493030) false).map Grid.toRows)
private def box13233_8_gram14_left : Option (Grid 12) := box13233_8_gram14_leftRows.map Grid.ofRows
private theorem box13233_8_gram14_left_eq : splitChild? row13233Orientation.signs box13233_8_gram14_run0 0 0 4 8 (142692449493030) false = box13233_8_gram14_left := by decide +kernel

private def box13233_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram14_run0 0 0 4 8 (142692449493030) true).map Grid.toRows)
private def box13233_8_gram14_right : Option (Grid 12) := box13233_8_gram14_rightRows.map Grid.ofRows
private theorem box13233_8_gram14_right_eq : splitChild? row13233Orientation.signs box13233_8_gram14_run0 0 0 4 8 (142692449493030) true = box13233_8_gram14_right := by decide +kernel

private def box13233_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram14_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_8_gram15_run0 : Option (Grid 12) := box13233_8_gram15_run0Rows.map Grid.ofRows
private theorem box13233_8_gram15_run0_eq : (box13233_8_gram14_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_8_gram15_run0 := by decide +kernel

private theorem box13233_8_gram15_run : box13233_8_gram14_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_8_gram15_run0 :=
  box13233_8_gram15_run0_eq

private def box13233_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram15_run0 0 0 8 10 (-50097209027613) false).map Grid.toRows)
private def box13233_8_gram15_left : Option (Grid 12) := box13233_8_gram15_leftRows.map Grid.ofRows
private theorem box13233_8_gram15_left_eq : splitChild? row13233Orientation.signs box13233_8_gram15_run0 0 0 8 10 (-50097209027613) false = box13233_8_gram15_left := by decide +kernel

private def box13233_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram15_run0 0 0 8 10 (-50097209027613) true).map Grid.toRows)
private def box13233_8_gram15_right : Option (Grid 12) := box13233_8_gram15_rightRows.map Grid.ofRows
private theorem box13233_8_gram15_right_eq : splitChild? row13233Orientation.signs box13233_8_gram15_run0 0 0 8 10 (-50097209027613) true = box13233_8_gram15_right := by decide +kernel

private def box13233_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram15_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_8_gram16_run0 : Option (Grid 12) := box13233_8_gram16_run0Rows.map Grid.ofRows
private theorem box13233_8_gram16_run0_eq : (box13233_8_gram15_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_8_gram16_run0 := by decide +kernel

private theorem box13233_8_gram16_run : box13233_8_gram15_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_8_gram16_run0 :=
  box13233_8_gram16_run0_eq

def box13233_8_gram16 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_8_gram16_checked : box13233_8_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram16_run (by decide +kernel)

private theorem box13233_8_gram17_run : box13233_8_gram15_right.bind (run row13233Orientation.signs 0 0x0) = box13233_8_gram15_right :=
  run_from_zero row13233Orientation.signs 0 box13233_8_gram15_right

private def box13233_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram15_right 0 0 4 8 (127883506708587) false).map Grid.toRows)
private def box13233_8_gram17_left : Option (Grid 12) := box13233_8_gram17_leftRows.map Grid.ofRows
private theorem box13233_8_gram17_left_eq : splitChild? row13233Orientation.signs box13233_8_gram15_right 0 0 4 8 (127883506708587) false = box13233_8_gram17_left := by decide +kernel

private def box13233_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram15_right 0 0 4 8 (127883506708587) true).map Grid.toRows)
private def box13233_8_gram17_right : Option (Grid 12) := box13233_8_gram17_rightRows.map Grid.ofRows
private theorem box13233_8_gram17_right_eq : splitChild? row13233Orientation.signs box13233_8_gram15_right 0 0 4 8 (127883506708587) true = box13233_8_gram17_right := by decide +kernel

private def box13233_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram17_left.bind (run row13233Orientation.signs 10 0xa04140314310403143109041403186b94387b8a4))).map Grid.toRows)
private def box13233_8_gram18_run0 : Option (Grid 12) := box13233_8_gram18_run0Rows.map Grid.ofRows
private theorem box13233_8_gram18_run0_eq : (box13233_8_gram17_left.bind (run row13233Orientation.signs 10 0xa04140314310403143109041403186b94387b8a4)) = box13233_8_gram18_run0 := by decide +kernel

private theorem box13233_8_gram18_run : box13233_8_gram17_left.bind (run row13233Orientation.signs 10 0xa04140314310403143109041403186b94387b8a4) = box13233_8_gram18_run0 :=
  box13233_8_gram18_run0_eq

private def box13233_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram18_run0 0 0 8 10 (-36164121712853) false).map Grid.toRows)
private def box13233_8_gram18_left : Option (Grid 12) := box13233_8_gram18_leftRows.map Grid.ofRows
private theorem box13233_8_gram18_left_eq : splitChild? row13233Orientation.signs box13233_8_gram18_run0 0 0 8 10 (-36164121712853) false = box13233_8_gram18_left := by decide +kernel

private def box13233_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram18_run0 0 0 8 10 (-36164121712853) true).map Grid.toRows)
private def box13233_8_gram18_right : Option (Grid 12) := box13233_8_gram18_rightRows.map Grid.ofRows
private theorem box13233_8_gram18_right_eq : splitChild? row13233Orientation.signs box13233_8_gram18_run0 0 0 8 10 (-36164121712853) true = box13233_8_gram18_right := by decide +kernel

private def box13233_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_8_gram19_run0 : Option (Grid 12) := box13233_8_gram19_run0Rows.map Grid.ofRows
private theorem box13233_8_gram19_run0_eq : (box13233_8_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_8_gram19_run0 := by decide +kernel

private theorem box13233_8_gram19_run : box13233_8_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_8_gram19_run0 :=
  box13233_8_gram19_run0_eq

def box13233_8_gram19 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_8_gram19_checked : box13233_8_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram19_run (by decide +kernel)

private def box13233_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram18_right.bind (run row13233Orientation.signs 21 0xa940a91090a6a096a0869184a0849084608481a34031431086b964a843a8a387b9a4b8a4a98440314310))).map Grid.toRows)
private def box13233_8_gram20_run0 : Option (Grid 12) := box13233_8_gram20_run0Rows.map Grid.ofRows
private theorem box13233_8_gram20_run0_eq : (box13233_8_gram18_right.bind (run row13233Orientation.signs 21 0xa940a91090a6a096a0869184a0849084608481a34031431086b964a843a8a387b9a4b8a4a98440314310)) = box13233_8_gram20_run0 := by decide +kernel

private theorem box13233_8_gram20_run : box13233_8_gram18_right.bind (run row13233Orientation.signs 21 0xa940a91090a6a096a0869184a0849084608481a34031431086b964a843a8a387b9a4b8a4a98440314310) = box13233_8_gram20_run0 :=
  box13233_8_gram20_run0_eq

def box13233_8_gram20 : Tree 12 := .close 21 0xa940a91090a6a096a0869184a0849084608481a34031431086b964a843a8a387b9a4b8a4a98440314310
private theorem box13233_8_gram20_checked : box13233_8_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box13233_8_gram20_run (by decide +kernel)

def box13233_8_gram18 : Tree 12 := .split 10 0xa04140314310403143109041403186b94387b8a4 8 10 (-36164121712853) box13233_8_gram19 box13233_8_gram20
private theorem box13233_8_gram18_checked : box13233_8_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box13233_8_gram18_run box13233_8_gram18_left_eq box13233_8_gram18_right_eq box13233_8_gram19_checked box13233_8_gram20_checked

private def box13233_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram17_right.bind (run row13233Orientation.signs 26 0x4385548340314310438554834031431043855483a0414031431043855483403143104031431043859041403186b954874385b8a4))).map Grid.toRows)
private def box13233_8_gram21_run0 : Option (Grid 12) := box13233_8_gram21_run0Rows.map Grid.ofRows
private theorem box13233_8_gram21_run0_eq : (box13233_8_gram17_right.bind (run row13233Orientation.signs 26 0x4385548340314310438554834031431043855483a0414031431043855483403143104031431043859041403186b954874385b8a4)) = box13233_8_gram21_run0 := by decide +kernel

private theorem box13233_8_gram21_run : box13233_8_gram17_right.bind (run row13233Orientation.signs 26 0x4385548340314310438554834031431043855483a0414031431043855483403143104031431043859041403186b954874385b8a4) = box13233_8_gram21_run0 :=
  box13233_8_gram21_run0_eq

private def box13233_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram21_run0 0 0 8 10 (-36164121712853) false).map Grid.toRows)
private def box13233_8_gram21_left : Option (Grid 12) := box13233_8_gram21_leftRows.map Grid.ofRows
private theorem box13233_8_gram21_left_eq : splitChild? row13233Orientation.signs box13233_8_gram21_run0 0 0 8 10 (-36164121712853) false = box13233_8_gram21_left := by decide +kernel

private def box13233_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_8_gram21_run0 0 0 8 10 (-36164121712853) true).map Grid.toRows)
private def box13233_8_gram21_right : Option (Grid 12) := box13233_8_gram21_rightRows.map Grid.ofRows
private theorem box13233_8_gram21_right_eq : splitChild? row13233Orientation.signs box13233_8_gram21_run0 0 0 8 10 (-36164121712853) true = box13233_8_gram21_right := by decide +kernel

private def box13233_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram21_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_8_gram22_run0 : Option (Grid 12) := box13233_8_gram22_run0Rows.map Grid.ofRows
private theorem box13233_8_gram22_run0_eq : (box13233_8_gram21_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_8_gram22_run0 := by decide +kernel

private theorem box13233_8_gram22_run : box13233_8_gram21_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_8_gram22_run0 :=
  box13233_8_gram22_run0_eq

def box13233_8_gram22 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_8_gram22_checked : box13233_8_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_8_gram22_run (by decide +kernel)

private def box13233_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram21_right.bind (run row13233Orientation.signs 18 0xa810a096a0869084608481a3a0314031431086b964a843a8a387b9a4a984a08440314310))).map Grid.toRows)
private def box13233_8_gram23_run0 : Option (Grid 12) := box13233_8_gram23_run0Rows.map Grid.ofRows
private theorem box13233_8_gram23_run0_eq : (box13233_8_gram21_right.bind (run row13233Orientation.signs 18 0xa810a096a0869084608481a3a0314031431086b964a843a8a387b9a4a984a08440314310)) = box13233_8_gram23_run0 := by decide +kernel

private theorem box13233_8_gram23_run : box13233_8_gram21_right.bind (run row13233Orientation.signs 18 0xa810a096a0869084608481a3a0314031431086b964a843a8a387b9a4a984a08440314310) = box13233_8_gram23_run0 :=
  box13233_8_gram23_run0_eq

def box13233_8_gram23 : Tree 12 := .close 18 0xa810a096a0869084608481a3a0314031431086b964a843a8a387b9a4a984a08440314310
private theorem box13233_8_gram23_checked : box13233_8_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box13233_8_gram23_run (by decide +kernel)

def box13233_8_gram21 : Tree 12 := .split 26 0x4385548340314310438554834031431043855483a0414031431043855483403143104031431043859041403186b954874385b8a4 8 10 (-36164121712853) box13233_8_gram22 box13233_8_gram23
private theorem box13233_8_gram21_checked : box13233_8_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram21_run box13233_8_gram21_left_eq box13233_8_gram21_right_eq box13233_8_gram22_checked box13233_8_gram23_checked

def box13233_8_gram17 : Tree 12 := .split 0 0x0 4 8 (127883506708587) box13233_8_gram18 box13233_8_gram21
private theorem box13233_8_gram17_checked : box13233_8_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram17_run box13233_8_gram17_left_eq box13233_8_gram17_right_eq box13233_8_gram18_checked box13233_8_gram21_checked

def box13233_8_gram15 : Tree 12 := .split 1 0x8694 8 10 (-50097209027613) box13233_8_gram16 box13233_8_gram17
private theorem box13233_8_gram15_checked : box13233_8_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box13233_8_gram15_run box13233_8_gram15_left_eq box13233_8_gram15_right_eq box13233_8_gram16_checked box13233_8_gram17_checked

private def box13233_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_8_gram14_right.bind (run row13233Orientation.signs 17 0x304143855483431043854031431054ba4385a5b440315487538743874385a5847584))).map Grid.toRows)
private def box13233_8_gram24_run0 : Option (Grid 12) := box13233_8_gram24_run0Rows.map Grid.ofRows
private theorem box13233_8_gram24_run0_eq : (box13233_8_gram14_right.bind (run row13233Orientation.signs 17 0x304143855483431043854031431054ba4385a5b440315487538743874385a5847584)) = box13233_8_gram24_run0 := by decide +kernel

private theorem box13233_8_gram24_run : box13233_8_gram14_right.bind (run row13233Orientation.signs 17 0x304143855483431043854031431054ba4385a5b440315487538743874385a5847584) = box13233_8_gram24_run0 :=
  box13233_8_gram24_run0_eq

def box13233_8_gram24 : Tree 12 := .close 17 0x304143855483431043854031431054ba4385a5b440315487538743874385a5847584
private theorem box13233_8_gram24_checked : box13233_8_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box13233_8_gram24_run (by decide +kernel)

def box13233_8_gram14 : Tree 12 := .split 1 0x84ba 4 8 (142692449493030) box13233_8_gram15 box13233_8_gram24
private theorem box13233_8_gram14_checked : box13233_8_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram14_run box13233_8_gram14_left_eq box13233_8_gram14_right_eq box13233_8_gram15_checked box13233_8_gram24_checked

def box13233_8_gram12 : Tree 12 := .split 14 0xb1a7b741b1a7b741b1a7b741b1a7b741b1a7b74184ba64a85487a894 8 10 (-77963383657133) box13233_8_gram13 box13233_8_gram14
private theorem box13233_8_gram12_checked : box13233_8_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_8_gram12_run box13233_8_gram12_left_eq box13233_8_gram12_right_eq box13233_8_gram13_checked box13233_8_gram14_checked

def box13233_8_gram0 : Tree 12 := .split 4 0xb197b791a9719174 4 8 (113074563924144) box13233_8_gram1 box13233_8_gram12
private theorem box13233_8_gram0_checked : box13233_8_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_8_start = true :=
  Tree.checkToFrom_split_eq box13233_8_gram0_run box13233_8_gram0_left_eq box13233_8_gram0_right_eq box13233_8_gram1_checked box13233_8_gram12_checked

def box13233_8 : CoherenceTree 12 := .box box13233_8_gram0

theorem box13233_8_checked : box13233_8.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13233_8_gram0)
    box13233_8_start_eq box13233_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
