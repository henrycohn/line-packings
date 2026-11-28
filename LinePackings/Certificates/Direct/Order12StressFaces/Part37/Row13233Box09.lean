module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13233_9_start : Option (Grid 12) := box13233_9_startRows.map Grid.ofRows
private theorem box13233_9_start_eq : (some (angleStart row13233Pattern row13233Cuts (207112806300908, 207482242207841))) = box13233_9_start := by decide +kernel

private def box13233_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_start.bind (run row13233Orientation.signs 2 0xa9b69174))).map Grid.toRows)
private def box13233_9_gram0_run0 : Option (Grid 12) := box13233_9_gram0_run0Rows.map Grid.ofRows
private theorem box13233_9_gram0_run0_eq : (box13233_9_start.bind (run row13233Orientation.signs 2 0xa9b69174)) = box13233_9_gram0_run0 := by decide +kernel

private theorem box13233_9_gram0_run : box13233_9_start.bind (run row13233Orientation.signs 2 0xa9b69174) = box13233_9_gram0_run0 :=
  box13233_9_gram0_run0_eq

private def box13233_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram0_run0 0 0 4 8 (113265620188939) false).map Grid.toRows)
private def box13233_9_gram0_left : Option (Grid 12) := box13233_9_gram0_leftRows.map Grid.ofRows
private theorem box13233_9_gram0_left_eq : splitChild? row13233Orientation.signs box13233_9_gram0_run0 0 0 4 8 (113265620188939) false = box13233_9_gram0_left := by decide +kernel

private def box13233_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram0_run0 0 0 4 8 (113265620188939) true).map Grid.toRows)
private def box13233_9_gram0_right : Option (Grid 12) := box13233_9_gram0_rightRows.map Grid.ofRows
private theorem box13233_9_gram0_right_eq : splitChild? row13233Orientation.signs box13233_9_gram0_run0 0 0 4 8 (113265620188939) true = box13233_9_gram0_right := by decide +kernel

private def box13233_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram0_left.bind (run row13233Orientation.signs 1 0x4387))).map Grid.toRows)
private def box13233_9_gram1_run0 : Option (Grid 12) := box13233_9_gram1_run0Rows.map Grid.ofRows
private theorem box13233_9_gram1_run0_eq : (box13233_9_gram0_left.bind (run row13233Orientation.signs 1 0x4387)) = box13233_9_gram1_run0 := by decide +kernel

private theorem box13233_9_gram1_run : box13233_9_gram0_left.bind (run row13233Orientation.signs 1 0x4387) = box13233_9_gram1_run0 :=
  box13233_9_gram1_run0_eq

private def box13233_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram1_run0 0 0 8 10 (-102218446726382) false).map Grid.toRows)
private def box13233_9_gram1_left : Option (Grid 12) := box13233_9_gram1_leftRows.map Grid.ofRows
private theorem box13233_9_gram1_left_eq : splitChild? row13233Orientation.signs box13233_9_gram1_run0 0 0 8 10 (-102218446726382) false = box13233_9_gram1_left := by decide +kernel

private def box13233_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram1_run0 0 0 8 10 (-102218446726382) true).map Grid.toRows)
private def box13233_9_gram1_right : Option (Grid 12) := box13233_9_gram1_rightRows.map Grid.ofRows
private theorem box13233_9_gram1_right_eq : splitChild? row13233Orientation.signs box13233_9_gram1_run0 0 0 8 10 (-102218446726382) true = box13233_9_gram1_right := by decide +kernel

private def box13233_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_9_gram2_run0 : Option (Grid 12) := box13233_9_gram2_run0Rows.map Grid.ofRows
private theorem box13233_9_gram2_run0_eq : (box13233_9_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_9_gram2_run0 := by decide +kernel

private theorem box13233_9_gram2_run : box13233_9_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_9_gram2_run0 :=
  box13233_9_gram2_run0_eq

def box13233_9_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_9_gram2_checked : box13233_9_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram2_run (by decide +kernel)

private def box13233_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram1_right.bind (run row13233Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box13233_9_gram3_run0 : Option (Grid 12) := box13233_9_gram3_run0Rows.map Grid.ofRows
private theorem box13233_9_gram3_run0_eq : (box13233_9_gram1_right.bind (run row13233Orientation.signs 4 0x4310403143104031)) = box13233_9_gram3_run0 := by decide +kernel

private theorem box13233_9_gram3_run : box13233_9_gram1_right.bind (run row13233Orientation.signs 4 0x4310403143104031) = box13233_9_gram3_run0 :=
  box13233_9_gram3_run0_eq

private def box13233_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram3_run0 0 0 4 8 (68291513525426) false).map Grid.toRows)
private def box13233_9_gram3_left : Option (Grid 12) := box13233_9_gram3_leftRows.map Grid.ofRows
private theorem box13233_9_gram3_left_eq : splitChild? row13233Orientation.signs box13233_9_gram3_run0 0 0 4 8 (68291513525426) false = box13233_9_gram3_left := by decide +kernel

private def box13233_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram3_run0 0 0 4 8 (68291513525426) true).map Grid.toRows)
private def box13233_9_gram3_right : Option (Grid 12) := box13233_9_gram3_rightRows.map Grid.ofRows
private theorem box13233_9_gram3_right_eq : splitChild? row13233Orientation.signs box13233_9_gram3_run0 0 0 4 8 (68291513525426) true = box13233_9_gram3_right := by decide +kernel

private def box13233_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram3_left.bind (run row13233Orientation.signs 5 0x83747483431040314387))).map Grid.toRows)
private def box13233_9_gram4_run0 : Option (Grid 12) := box13233_9_gram4_run0Rows.map Grid.ofRows
private theorem box13233_9_gram4_run0_eq : (box13233_9_gram3_left.bind (run row13233Orientation.signs 5 0x83747483431040314387)) = box13233_9_gram4_run0 := by decide +kernel

private theorem box13233_9_gram4_run : box13233_9_gram3_left.bind (run row13233Orientation.signs 5 0x83747483431040314387) = box13233_9_gram4_run0 :=
  box13233_9_gram4_run0_eq

def box13233_9_gram4 : Tree 12 := .close 5 0x83747483431040314387
private theorem box13233_9_gram4_checked : box13233_9_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram4_run (by decide +kernel)

private def box13233_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387))).map Grid.toRows)
private def box13233_9_gram5_run0 : Option (Grid 12) := box13233_9_gram5_run0Rows.map Grid.ofRows
private theorem box13233_9_gram5_run0_eq : (box13233_9_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387)) = box13233_9_gram5_run0 := by decide +kernel

private theorem box13233_9_gram5_run : box13233_9_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387) = box13233_9_gram5_run0 :=
  box13233_9_gram5_run0_eq

private def box13233_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram5_run0 0 0 8 10 (-62767926794148) false).map Grid.toRows)
private def box13233_9_gram5_left : Option (Grid 12) := box13233_9_gram5_leftRows.map Grid.ofRows
private theorem box13233_9_gram5_left_eq : splitChild? row13233Orientation.signs box13233_9_gram5_run0 0 0 8 10 (-62767926794148) false = box13233_9_gram5_left := by decide +kernel

private def box13233_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram5_run0 0 0 8 10 (-62767926794148) true).map Grid.toRows)
private def box13233_9_gram5_right : Option (Grid 12) := box13233_9_gram5_rightRows.map Grid.ofRows
private theorem box13233_9_gram5_right_eq : splitChild? row13233Orientation.signs box13233_9_gram5_run0 0 0 8 10 (-62767926794148) true = box13233_9_gram5_right := by decide +kernel

private def box13233_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram5_left.bind (run row13233Orientation.signs 9 0x8431431081a781a340314310a38740314310))).map Grid.toRows)
private def box13233_9_gram6_run0 : Option (Grid 12) := box13233_9_gram6_run0Rows.map Grid.ofRows
private theorem box13233_9_gram6_run0_eq : (box13233_9_gram5_left.bind (run row13233Orientation.signs 9 0x8431431081a781a340314310a38740314310)) = box13233_9_gram6_run0 := by decide +kernel

private theorem box13233_9_gram6_run : box13233_9_gram5_left.bind (run row13233Orientation.signs 9 0x8431431081a781a340314310a38740314310) = box13233_9_gram6_run0 :=
  box13233_9_gram6_run0_eq

def box13233_9_gram6 : Tree 12 := .close 9 0x8431431081a781a340314310a38740314310
private theorem box13233_9_gram6_checked : box13233_9_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram6_run (by decide +kernel)

private def box13233_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram5_right.bind (run row13233Orientation.signs 8 0x43104031431040314310a04140314310))).map Grid.toRows)
private def box13233_9_gram7_run0 : Option (Grid 12) := box13233_9_gram7_run0Rows.map Grid.ofRows
private theorem box13233_9_gram7_run0_eq : (box13233_9_gram5_right.bind (run row13233Orientation.signs 8 0x43104031431040314310a04140314310)) = box13233_9_gram7_run0 := by decide +kernel

private theorem box13233_9_gram7_run : box13233_9_gram5_right.bind (run row13233Orientation.signs 8 0x43104031431040314310a04140314310) = box13233_9_gram7_run0 :=
  box13233_9_gram7_run0_eq

private def box13233_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram7_run0 0 0 4 8 (90778566857182) false).map Grid.toRows)
private def box13233_9_gram7_left : Option (Grid 12) := box13233_9_gram7_leftRows.map Grid.ofRows
private theorem box13233_9_gram7_left_eq : splitChild? row13233Orientation.signs box13233_9_gram7_run0 0 0 4 8 (90778566857182) false = box13233_9_gram7_left := by decide +kernel

private def box13233_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram7_run0 0 0 4 8 (90778566857182) true).map Grid.toRows)
private def box13233_9_gram7_right : Option (Grid 12) := box13233_9_gram7_rightRows.map Grid.ofRows
private theorem box13233_9_gram7_right_eq : splitChild? row13233Orientation.signs box13233_9_gram7_run0 0 0 4 8 (90778566857182) true = box13233_9_gram7_right := by decide +kernel

private def box13233_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram7_left.bind (run row13233Orientation.signs 32 0x4310409890a6a096a0b4a9849084a974a874b0747483847380737043b0414031a940431060b9b0a8b1a74387b7a4a0849084708474838043b0414031b7a8b1974387b8a47483))).map Grid.toRows)
private def box13233_9_gram8_run0 : Option (Grid 12) := box13233_9_gram8_run0Rows.map Grid.ofRows
private theorem box13233_9_gram8_run0_eq : (box13233_9_gram7_left.bind (run row13233Orientation.signs 32 0x4310409890a6a096a0b4a9849084a974a874b0747483847380737043b0414031a940431060b9b0a8b1a74387b7a4a0849084708474838043b0414031b7a8b1974387b8a47483)) = box13233_9_gram8_run0 := by decide +kernel

private def box13233_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram8_run0.bind (run row13233Orientation.signs 3 0x4310409890a6))).map Grid.toRows)
private def box13233_9_gram8_run32 : Option (Grid 12) := box13233_9_gram8_run32Rows.map Grid.ofRows
private theorem box13233_9_gram8_run32_eq : (box13233_9_gram8_run0.bind (run row13233Orientation.signs 3 0x4310409890a6)) = box13233_9_gram8_run32 := by decide +kernel

private theorem box13233_9_gram8_run : box13233_9_gram7_left.bind (run row13233Orientation.signs 35 0x4310409890a6a096a0b4a9849084a974a874b0747483847380737043b0414031a940431060b9b0a8b1a74387b7a4a0849084708474838043b0414031b7a8b1974387b8a47483) = box13233_9_gram8_run32 :=
  run_from_eq row13233Orientation.signs 32 3 0x4310409890a6a096a0b4a9849084a974a874b0747483847380737043b0414031a940431060b9b0a8b1a74387b7a4a0849084708474838043b0414031b7a8b1974387b8a47483 box13233_9_gram8_run0_eq (box13233_9_gram8_run32_eq)

def box13233_9_gram8 : Tree 12 := .close 35 0x4310409890a6a096a0b4a9849084a974a874b0747483847380737043b0414031a940431060b9b0a8b1a74387b7a4a0849084708474838043b0414031b7a8b1974387b8a47483
private theorem box13233_9_gram8_checked : box13233_9_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram8_run (by decide +kernel)

private def box13233_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram7_right.bind (run row13233Orientation.signs 32 0x438791847483814340314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431043879174748340314310438774834031431040314387b094))).map Grid.toRows)
private def box13233_9_gram9_run0 : Option (Grid 12) := box13233_9_gram9_run0Rows.map Grid.ofRows
private theorem box13233_9_gram9_run0_eq : (box13233_9_gram7_right.bind (run row13233Orientation.signs 32 0x438791847483814340314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431043879174748340314310438774834031431040314387b094)) = box13233_9_gram9_run0 := by decide +kernel

private def box13233_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram9_run0.bind (run row13233Orientation.signs 14 0x43879184748381434031431043877483403143104387748340314310))).map Grid.toRows)
private def box13233_9_gram9_run32 : Option (Grid 12) := box13233_9_gram9_run32Rows.map Grid.ofRows
private theorem box13233_9_gram9_run32_eq : (box13233_9_gram9_run0.bind (run row13233Orientation.signs 14 0x43879184748381434031431043877483403143104387748340314310)) = box13233_9_gram9_run32 := by decide +kernel

private theorem box13233_9_gram9_run : box13233_9_gram7_right.bind (run row13233Orientation.signs 46 0x438791847483814340314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431043879174748340314310438774834031431040314387b094) = box13233_9_gram9_run32 :=
  run_from_eq row13233Orientation.signs 32 14 0x438791847483814340314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431043879174748340314310438774834031431040314387b094 box13233_9_gram9_run0_eq (box13233_9_gram9_run32_eq)

private def box13233_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram9_run32 0 0 8 10 (-43042666828031) false).map Grid.toRows)
private def box13233_9_gram9_left : Option (Grid 12) := box13233_9_gram9_leftRows.map Grid.ofRows
private theorem box13233_9_gram9_left_eq : splitChild? row13233Orientation.signs box13233_9_gram9_run32 0 0 8 10 (-43042666828031) false = box13233_9_gram9_left := by decide +kernel

private def box13233_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram9_run32 0 0 8 10 (-43042666828031) true).map Grid.toRows)
private def box13233_9_gram9_right : Option (Grid 12) := box13233_9_gram9_rightRows.map Grid.ofRows
private theorem box13233_9_gram9_right_eq : splitChild? row13233Orientation.signs box13233_9_gram9_run32 0 0 8 10 (-43042666828031) true = box13233_9_gram9_right := by decide +kernel

private def box13233_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_9_gram10_run0 : Option (Grid 12) := box13233_9_gram10_run0Rows.map Grid.ofRows
private theorem box13233_9_gram10_run0_eq : (box13233_9_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_9_gram10_run0 := by decide +kernel

private theorem box13233_9_gram10_run : box13233_9_gram9_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_9_gram10_run0 :=
  box13233_9_gram10_run0_eq

def box13233_9_gram10 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_9_gram10_checked : box13233_9_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram10_run (by decide +kernel)

private def box13233_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram9_right.bind (run row13233Orientation.signs 32 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b990a6a0b4a08460b990a6b096908480434031431060b9b0a8438790a6a084748380434031431060b9b0a84387b9a4b8a4a984a084908474838043a97140314310))).map Grid.toRows)
private def box13233_9_gram11_run0 : Option (Grid 12) := box13233_9_gram11_run0Rows.map Grid.ofRows
private theorem box13233_9_gram11_run0_eq : (box13233_9_gram9_right.bind (run row13233Orientation.signs 32 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b990a6a0b4a08460b990a6b096908480434031431060b9b0a8438790a6a084748380434031431060b9b0a84387b9a4b8a4a984a084908474838043a97140314310)) = box13233_9_gram11_run0 := by decide +kernel

private def box13233_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram11_run0.bind (run row13233Orientation.signs 25 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b9))).map Grid.toRows)
private def box13233_9_gram11_run32 : Option (Grid 12) := box13233_9_gram11_run32Rows.map Grid.ofRows
private theorem box13233_9_gram11_run32_eq : (box13233_9_gram11_run0.bind (run row13233Orientation.signs 25 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b9)) = box13233_9_gram11_run32 := by decide +kernel

private theorem box13233_9_gram11_run : box13233_9_gram9_right.bind (run row13233Orientation.signs 57 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b990a6a0b4a08460b990a6b096908480434031431060b9b0a8438790a6a084748380434031431060b9b0a84387b9a4b8a4a984a084908474838043a97140314310) = box13233_9_gram11_run32 :=
  run_from_eq row13233Orientation.signs 32 25 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b990a6a0b4a08460b990a6b096908480434031431060b9b0a8438790a6a084748380434031431060b9b0a84387b9a4b8a4a984a084908474838043a97140314310 box13233_9_gram11_run0_eq (box13233_9_gram11_run32_eq)

def box13233_9_gram11 : Tree 12 := .close 57 0x43104098438790a6a984a0847483804340318490431060b9b0a8438790a6b9a4b8a4a094a98490847483849060b990a660b990a6a0b4a08460b990a6b096908480434031431060b9b0a8438790a6a084748380434031431060b9b0a84387b9a4b8a4a984a084908474838043a97140314310
private theorem box13233_9_gram11_checked : box13233_9_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box13233_9_gram11_run (by decide +kernel)

def box13233_9_gram9 : Tree 12 := .split 46 0x438791847483814340314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431043879174748340314310438774834031431040314387b094 8 10 (-43042666828031) box13233_9_gram10 box13233_9_gram11
private theorem box13233_9_gram9_checked : box13233_9_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram9_run box13233_9_gram9_left_eq box13233_9_gram9_right_eq box13233_9_gram10_checked box13233_9_gram11_checked

def box13233_9_gram7 : Tree 12 := .split 8 0x43104031431040314310a04140314310 4 8 (90778566857182) box13233_9_gram8 box13233_9_gram9
private theorem box13233_9_gram7_checked : box13233_9_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram7_run box13233_9_gram7_left_eq box13233_9_gram7_right_eq box13233_9_gram8_checked box13233_9_gram9_checked

def box13233_9_gram5 : Tree 12 := .split 3 0x904140314387 8 10 (-62767926794148) box13233_9_gram6 box13233_9_gram7
private theorem box13233_9_gram5_checked : box13233_9_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram5_run box13233_9_gram5_left_eq box13233_9_gram5_right_eq box13233_9_gram6_checked box13233_9_gram7_checked

def box13233_9_gram3 : Tree 12 := .split 4 0x4310403143104031 4 8 (68291513525426) box13233_9_gram4 box13233_9_gram5
private theorem box13233_9_gram3_checked : box13233_9_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram3_run box13233_9_gram3_left_eq box13233_9_gram3_right_eq box13233_9_gram4_checked box13233_9_gram5_checked

def box13233_9_gram1 : Tree 12 := .split 1 0x4387 8 10 (-102218446726382) box13233_9_gram2 box13233_9_gram3
private theorem box13233_9_gram1_checked : box13233_9_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_9_gram1_run box13233_9_gram1_left_eq box13233_9_gram1_right_eq box13233_9_gram2_checked box13233_9_gram3_checked

private def box13233_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram0_right.bind (run row13233Orientation.signs 4 0x84ba64a881a4a894))).map Grid.toRows)
private def box13233_9_gram12_run0 : Option (Grid 12) := box13233_9_gram12_run0Rows.map Grid.ofRows
private theorem box13233_9_gram12_run0_eq : (box13233_9_gram0_right.bind (run row13233Orientation.signs 4 0x84ba64a881a4a894)) = box13233_9_gram12_run0 := by decide +kernel

private theorem box13233_9_gram12_run : box13233_9_gram0_right.bind (run row13233Orientation.signs 4 0x84ba64a881a4a894) = box13233_9_gram12_run0 :=
  box13233_9_gram12_run0_eq

private def box13233_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram12_run0 0 0 8 10 (-80467954278456) false).map Grid.toRows)
private def box13233_9_gram12_left : Option (Grid 12) := box13233_9_gram12_leftRows.map Grid.ofRows
private theorem box13233_9_gram12_left_eq : splitChild? row13233Orientation.signs box13233_9_gram12_run0 0 0 8 10 (-80467954278456) false = box13233_9_gram12_left := by decide +kernel

private def box13233_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram12_run0 0 0 8 10 (-80467954278456) true).map Grid.toRows)
private def box13233_9_gram12_right : Option (Grid 12) := box13233_9_gram12_rightRows.map Grid.ofRows
private theorem box13233_9_gram12_right_eq : splitChild? row13233Orientation.signs box13233_9_gram12_run0 0 0 8 10 (-80467954278456) true = box13233_9_gram12_right := by decide +kernel

private def box13233_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram12_left.bind (run row13233Orientation.signs 6 0x918393a1a38791a481a4a984))).map Grid.toRows)
private def box13233_9_gram13_run0 : Option (Grid 12) := box13233_9_gram13_run0Rows.map Grid.ofRows
private theorem box13233_9_gram13_run0_eq : (box13233_9_gram12_left.bind (run row13233Orientation.signs 6 0x918393a1a38791a481a4a984)) = box13233_9_gram13_run0 := by decide +kernel

private theorem box13233_9_gram13_run : box13233_9_gram12_left.bind (run row13233Orientation.signs 6 0x918393a1a38791a481a4a984) = box13233_9_gram13_run0 :=
  box13233_9_gram13_run0_eq

def box13233_9_gram13 : Tree 12 := .close 6 0x918393a1a38791a481a4a984
private theorem box13233_9_gram13_checked : box13233_9_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram13_run (by decide +kernel)

private theorem box13233_9_gram14_run : box13233_9_gram12_right.bind (run row13233Orientation.signs 0 0x0) = box13233_9_gram12_right :=
  run_from_zero row13233Orientation.signs 0 box13233_9_gram12_right

private def box13233_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram12_right 0 0 4 8 (142341341358420) false).map Grid.toRows)
private def box13233_9_gram14_left : Option (Grid 12) := box13233_9_gram14_leftRows.map Grid.ofRows
private theorem box13233_9_gram14_left_eq : splitChild? row13233Orientation.signs box13233_9_gram12_right 0 0 4 8 (142341341358420) false = box13233_9_gram14_left := by decide +kernel

private def box13233_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram12_right 0 0 4 8 (142341341358420) true).map Grid.toRows)
private def box13233_9_gram14_right : Option (Grid 12) := box13233_9_gram14_rightRows.map Grid.ofRows
private theorem box13233_9_gram14_right_eq : splitChild? row13233Orientation.signs box13233_9_gram12_right 0 0 4 8 (142341341358420) true = box13233_9_gram14_right := by decide +kernel

private def box13233_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram14_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_9_gram15_run0 : Option (Grid 12) := box13233_9_gram15_run0Rows.map Grid.ofRows
private theorem box13233_9_gram15_run0_eq : (box13233_9_gram14_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_9_gram15_run0 := by decide +kernel

private theorem box13233_9_gram15_run : box13233_9_gram14_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_9_gram15_run0 :=
  box13233_9_gram15_run0_eq

private def box13233_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram15_run0 0 0 8 10 (-51892680570185) false).map Grid.toRows)
private def box13233_9_gram15_left : Option (Grid 12) := box13233_9_gram15_leftRows.map Grid.ofRows
private theorem box13233_9_gram15_left_eq : splitChild? row13233Orientation.signs box13233_9_gram15_run0 0 0 8 10 (-51892680570185) false = box13233_9_gram15_left := by decide +kernel

private def box13233_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram15_run0 0 0 8 10 (-51892680570185) true).map Grid.toRows)
private def box13233_9_gram15_right : Option (Grid 12) := box13233_9_gram15_rightRows.map Grid.ofRows
private theorem box13233_9_gram15_right_eq : splitChild? row13233Orientation.signs box13233_9_gram15_run0 0 0 8 10 (-51892680570185) true = box13233_9_gram15_right := by decide +kernel

private def box13233_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram15_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_9_gram16_run0 : Option (Grid 12) := box13233_9_gram16_run0Rows.map Grid.ofRows
private theorem box13233_9_gram16_run0_eq : (box13233_9_gram15_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_9_gram16_run0 := by decide +kernel

private theorem box13233_9_gram16_run : box13233_9_gram15_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_9_gram16_run0 :=
  box13233_9_gram16_run0_eq

def box13233_9_gram16 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_9_gram16_checked : box13233_9_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram16_run (by decide +kernel)

private def box13233_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram15_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4))).map Grid.toRows)
private def box13233_9_gram17_run0 : Option (Grid 12) := box13233_9_gram17_run0Rows.map Grid.ofRows
private theorem box13233_9_gram17_run0_eq : (box13233_9_gram15_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4)) = box13233_9_gram17_run0 := by decide +kernel

private theorem box13233_9_gram17_run : box13233_9_gram15_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4) = box13233_9_gram17_run0 :=
  box13233_9_gram17_run0_eq

private def box13233_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram17_run0 0 0 4 8 (127803480773679) false).map Grid.toRows)
private def box13233_9_gram17_left : Option (Grid 12) := box13233_9_gram17_leftRows.map Grid.ofRows
private theorem box13233_9_gram17_left_eq : splitChild? row13233Orientation.signs box13233_9_gram17_run0 0 0 4 8 (127803480773679) false = box13233_9_gram17_left := by decide +kernel

private def box13233_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram17_run0 0 0 4 8 (127803480773679) true).map Grid.toRows)
private def box13233_9_gram17_right : Option (Grid 12) := box13233_9_gram17_rightRows.map Grid.ofRows
private theorem box13233_9_gram17_right_eq : splitChild? row13233Orientation.signs box13233_9_gram17_run0 0 0 4 8 (127803480773679) true = box13233_9_gram17_right := by decide +kernel

private theorem box13233_9_gram18_run : box13233_9_gram17_left.bind (run row13233Orientation.signs 0 0x0) = box13233_9_gram17_left :=
  run_from_zero row13233Orientation.signs 0 box13233_9_gram17_left

private def box13233_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram17_left 0 0 8 10 (-37605043716050) false).map Grid.toRows)
private def box13233_9_gram18_left : Option (Grid 12) := box13233_9_gram18_leftRows.map Grid.ofRows
private theorem box13233_9_gram18_left_eq : splitChild? row13233Orientation.signs box13233_9_gram17_left 0 0 8 10 (-37605043716050) false = box13233_9_gram18_left := by decide +kernel

private def box13233_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram17_left 0 0 8 10 (-37605043716050) true).map Grid.toRows)
private def box13233_9_gram18_right : Option (Grid 12) := box13233_9_gram18_rightRows.map Grid.ofRows
private theorem box13233_9_gram18_right_eq : splitChild? row13233Orientation.signs box13233_9_gram17_left 0 0 8 10 (-37605043716050) true = box13233_9_gram18_right := by decide +kernel

private def box13233_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_9_gram19_run0 : Option (Grid 12) := box13233_9_gram19_run0Rows.map Grid.ofRows
private theorem box13233_9_gram19_run0_eq : (box13233_9_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_9_gram19_run0 := by decide +kernel

private theorem box13233_9_gram19_run : box13233_9_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_9_gram19_run0 :=
  box13233_9_gram19_run0_eq

def box13233_9_gram19 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_9_gram19_checked : box13233_9_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram19_run (by decide +kernel)

private def box13233_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram18_right.bind (run row13233Orientation.signs 30 0x409890a6a086a094809460848043906292a1403121304310321021a964a860a8a29692869184a08481a3a041403186b943a8a38792a6b9a4b8a4a984))).map Grid.toRows)
private def box13233_9_gram20_run0 : Option (Grid 12) := box13233_9_gram20_run0Rows.map Grid.ofRows
private theorem box13233_9_gram20_run0_eq : (box13233_9_gram18_right.bind (run row13233Orientation.signs 30 0x409890a6a086a094809460848043906292a1403121304310321021a964a860a8a29692869184a08481a3a041403186b943a8a38792a6b9a4b8a4a984)) = box13233_9_gram20_run0 := by decide +kernel

private theorem box13233_9_gram20_run : box13233_9_gram18_right.bind (run row13233Orientation.signs 30 0x409890a6a086a094809460848043906292a1403121304310321021a964a860a8a29692869184a08481a3a041403186b943a8a38792a6b9a4b8a4a984) = box13233_9_gram20_run0 :=
  box13233_9_gram20_run0_eq

def box13233_9_gram20 : Tree 12 := .close 30 0x409890a6a086a094809460848043906292a1403121304310321021a964a860a8a29692869184a08481a3a041403186b943a8a38792a6b9a4b8a4a984
private theorem box13233_9_gram20_checked : box13233_9_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box13233_9_gram20_run (by decide +kernel)

def box13233_9_gram18 : Tree 12 := .split 0 0x0 8 10 (-37605043716050) box13233_9_gram19 box13233_9_gram20
private theorem box13233_9_gram18_checked : box13233_9_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box13233_9_gram18_run box13233_9_gram18_left_eq box13233_9_gram18_right_eq box13233_9_gram19_checked box13233_9_gram20_checked

private def box13233_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram17_right.bind (run row13233Orientation.signs 32 0x4385b1935483b3414031431040314310438593845483403143104385548340314310438554834031431043855483403143104385548340314310403143104385403154ba4385a5b4903186b9a9b8b3a8639854874387b8a491a481a4a984a5849384))).map Grid.toRows)
private def box13233_9_gram21_run0 : Option (Grid 12) := box13233_9_gram21_run0Rows.map Grid.ofRows
private theorem box13233_9_gram21_run0_eq : (box13233_9_gram17_right.bind (run row13233Orientation.signs 32 0x4385b1935483b3414031431040314310438593845483403143104385548340314310438554834031431043855483403143104385548340314310403143104385403154ba4385a5b4903186b9a9b8b3a8639854874387b8a491a481a4a984a5849384)) = box13233_9_gram21_run0 := by decide +kernel

private def box13233_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram21_run0.bind (run row13233Orientation.signs 17 0x4385b1935483b3414031431040314310438593845483403143104385548340314310))).map Grid.toRows)
private def box13233_9_gram21_run32 : Option (Grid 12) := box13233_9_gram21_run32Rows.map Grid.ofRows
private theorem box13233_9_gram21_run32_eq : (box13233_9_gram21_run0.bind (run row13233Orientation.signs 17 0x4385b1935483b3414031431040314310438593845483403143104385548340314310)) = box13233_9_gram21_run32 := by decide +kernel

private theorem box13233_9_gram21_run : box13233_9_gram17_right.bind (run row13233Orientation.signs 49 0x4385b1935483b3414031431040314310438593845483403143104385548340314310438554834031431043855483403143104385548340314310403143104385403154ba4385a5b4903186b9a9b8b3a8639854874387b8a491a481a4a984a5849384) = box13233_9_gram21_run32 :=
  run_from_eq row13233Orientation.signs 32 17 0x4385b1935483b3414031431040314310438593845483403143104385548340314310438554834031431043855483403143104385548340314310403143104385403154ba4385a5b4903186b9a9b8b3a8639854874387b8a491a481a4a984a5849384 box13233_9_gram21_run0_eq (box13233_9_gram21_run32_eq)

private def box13233_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram21_run32 0 0 8 10 (-37605043716050) false).map Grid.toRows)
private def box13233_9_gram21_left : Option (Grid 12) := box13233_9_gram21_leftRows.map Grid.ofRows
private theorem box13233_9_gram21_left_eq : splitChild? row13233Orientation.signs box13233_9_gram21_run32 0 0 8 10 (-37605043716050) false = box13233_9_gram21_left := by decide +kernel

private def box13233_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_9_gram21_run32 0 0 8 10 (-37605043716050) true).map Grid.toRows)
private def box13233_9_gram21_right : Option (Grid 12) := box13233_9_gram21_rightRows.map Grid.ofRows
private theorem box13233_9_gram21_right_eq : splitChild? row13233Orientation.signs box13233_9_gram21_run32 0 0 8 10 (-37605043716050) true = box13233_9_gram21_right := by decide +kernel

private def box13233_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram21_left.bind (run row13233Orientation.signs 2 0xa831a387))).map Grid.toRows)
private def box13233_9_gram22_run0 : Option (Grid 12) := box13233_9_gram22_run0Rows.map Grid.ofRows
private theorem box13233_9_gram22_run0_eq : (box13233_9_gram21_left.bind (run row13233Orientation.signs 2 0xa831a387)) = box13233_9_gram22_run0 := by decide +kernel

private theorem box13233_9_gram22_run : box13233_9_gram21_left.bind (run row13233Orientation.signs 2 0xa831a387) = box13233_9_gram22_run0 :=
  box13233_9_gram22_run0_eq

def box13233_9_gram22 : Tree 12 := .close 2 0xa831a387
private theorem box13233_9_gram22_checked : box13233_9_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_9_gram22_run (by decide +kernel)

private def box13233_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram21_right.bind (run row13233Orientation.signs 32 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a0969286a08691a49384a18491849084608481a3b341a03140316130431086b963b9b6a864a8b3a843a8a38792a6b9a4b8a4a984a0846084b193b341a04140314310))).map Grid.toRows)
private def box13233_9_gram23_run0 : Option (Grid 12) := box13233_9_gram23_run0Rows.map Grid.ofRows
private theorem box13233_9_gram23_run0_eq : (box13233_9_gram21_right.bind (run row13233Orientation.signs 32 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a0969286a08691a49384a18491849084608481a3b341a03140316130431086b963b9b6a864a8b3a843a8a38792a6b9a4b8a4a984a0846084b193b341a04140314310)) = box13233_9_gram23_run0 := by decide +kernel

private def box13233_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram23_run0.bind (run row13233Orientation.signs 21 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a096))).map Grid.toRows)
private def box13233_9_gram23_run32 : Option (Grid 12) := box13233_9_gram23_run32Rows.map Grid.ofRows
private theorem box13233_9_gram23_run32_eq : (box13233_9_gram23_run0.bind (run row13233Orientation.signs 21 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a096)) = box13233_9_gram23_run32 := by decide +kernel

private theorem box13233_9_gram23_run : box13233_9_gram21_right.bind (run row13233Orientation.signs 53 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a0969286a08691a49384a18491849084608481a3b341a03140316130431086b963b9b6a864a8b3a843a8a38792a6b9a4b8a4a984a0846084b193b341a04140314310) = box13233_9_gram23_run32 :=
  run_from_eq row13233Orientation.signs 32 21 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a0969286a08691a49384a18491849084608481a3b341a03140316130431086b963b9b6a864a8b3a843a8a38792a6b9a4b8a4a984a0846084b193b341a04140314310 box13233_9_gram23_run0_eq (box13233_9_gram23_run32_eq)

def box13233_9_gram23 : Tree 12 := .close 53 0x932132a091a0a2902160a940a13061302130a910a310321063b921a9b6a863a861a860a890a6a296a0969286a08691a49384a18491849084608481a3b341a03140316130431086b963b9b6a864a8b3a843a8a38792a6b9a4b8a4a984a0846084b193b341a04140314310
private theorem box13233_9_gram23_checked : box13233_9_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box13233_9_gram23_run (by decide +kernel)

def box13233_9_gram21 : Tree 12 := .split 49 0x4385b1935483b3414031431040314310438593845483403143104385548340314310438554834031431043855483403143104385548340314310403143104385403154ba4385a5b4903186b9a9b8b3a8639854874387b8a491a481a4a984a5849384 8 10 (-37605043716050) box13233_9_gram22 box13233_9_gram23
private theorem box13233_9_gram21_checked : box13233_9_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram21_run box13233_9_gram21_left_eq box13233_9_gram21_right_eq box13233_9_gram22_checked box13233_9_gram23_checked

def box13233_9_gram17 : Tree 12 := .split 3 0xa387b385b8a4 4 8 (127803480773679) box13233_9_gram18 box13233_9_gram21
private theorem box13233_9_gram17_checked : box13233_9_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram17_run box13233_9_gram17_left_eq box13233_9_gram17_right_eq box13233_9_gram18_checked box13233_9_gram21_checked

def box13233_9_gram15 : Tree 12 := .split 1 0x8694 8 10 (-51892680570185) box13233_9_gram16 box13233_9_gram17
private theorem box13233_9_gram15_checked : box13233_9_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box13233_9_gram15_run box13233_9_gram15_left_eq box13233_9_gram15_right_eq box13233_9_gram16_checked box13233_9_gram17_checked

private def box13233_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_9_gram14_right.bind (run row13233Orientation.signs 8 0x3041438554baa5b454baa5b454baa584))).map Grid.toRows)
private def box13233_9_gram24_run0 : Option (Grid 12) := box13233_9_gram24_run0Rows.map Grid.ofRows
private theorem box13233_9_gram24_run0_eq : (box13233_9_gram14_right.bind (run row13233Orientation.signs 8 0x3041438554baa5b454baa5b454baa584)) = box13233_9_gram24_run0 := by decide +kernel

private theorem box13233_9_gram24_run : box13233_9_gram14_right.bind (run row13233Orientation.signs 8 0x3041438554baa5b454baa5b454baa584) = box13233_9_gram24_run0 :=
  box13233_9_gram24_run0_eq

def box13233_9_gram24 : Tree 12 := .close 8 0x3041438554baa5b454baa5b454baa584
private theorem box13233_9_gram24_checked : box13233_9_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box13233_9_gram24_run (by decide +kernel)

def box13233_9_gram14 : Tree 12 := .split 0 0x0 4 8 (142341341358420) box13233_9_gram15 box13233_9_gram24
private theorem box13233_9_gram14_checked : box13233_9_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram14_run box13233_9_gram14_left_eq box13233_9_gram14_right_eq box13233_9_gram15_checked box13233_9_gram24_checked

def box13233_9_gram12 : Tree 12 := .split 4 0x84ba64a881a4a894 8 10 (-80467954278456) box13233_9_gram13 box13233_9_gram14
private theorem box13233_9_gram12_checked : box13233_9_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_9_gram12_run box13233_9_gram12_left_eq box13233_9_gram12_right_eq box13233_9_gram13_checked box13233_9_gram14_checked

def box13233_9_gram0 : Tree 12 := .split 2 0xa9b69174 4 8 (113265620188939) box13233_9_gram1 box13233_9_gram12
private theorem box13233_9_gram0_checked : box13233_9_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_9_start = true :=
  Tree.checkToFrom_split_eq box13233_9_gram0_run box13233_9_gram0_left_eq box13233_9_gram0_right_eq box13233_9_gram1_checked box13233_9_gram12_checked

def box13233_9 : CoherenceTree 12 := .box box13233_9_gram0

theorem box13233_9_checked : box13233_9.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13233_9_gram0)
    box13233_9_start_eq box13233_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
