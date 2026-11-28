module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18838_7_start : Option (Grid 12) := box18838_7_startRows.map Grid.ofRows
private theorem box18838_7_start_eq : (some (angleStart row18838Pattern row18838Cuts (206373934487043, 206743370393976))) = box18838_7_start := by decide +kernel

private def box18838_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_start.bind (run row18838Orientation.signs 21 0x21536152653221303210215321303210215321303210215321303210a386726321533260814021303210))).map Grid.toRows)
private def box18838_7_gram0_run0 : Option (Grid 12) := box18838_7_gram0_run0Rows.map Grid.ofRows
private theorem box18838_7_gram0_run0_eq : (box18838_7_start.bind (run row18838Orientation.signs 21 0x21536152653221303210215321303210215321303210215321303210a386726321533260814021303210)) = box18838_7_gram0_run0 := by decide +kernel

private theorem box18838_7_gram0_run : box18838_7_start.bind (run row18838Orientation.signs 21 0x21536152653221303210215321303210215321303210215321303210a386726321533260814021303210) = box18838_7_gram0_run0 :=
  box18838_7_gram0_run0_eq

private def box18838_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram0_run0 0 0 8 9 (113188284582429) false).map Grid.toRows)
private def box18838_7_gram0_left : Option (Grid 12) := box18838_7_gram0_leftRows.map Grid.ofRows
private theorem box18838_7_gram0_left_eq : splitChild? row18838Orientation.signs box18838_7_gram0_run0 0 0 8 9 (113188284582429) false = box18838_7_gram0_left := by decide +kernel

private def box18838_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram0_run0 0 0 8 9 (113188284582429) true).map Grid.toRows)
private def box18838_7_gram0_right : Option (Grid 12) := box18838_7_gram0_rightRows.map Grid.ofRows
private theorem box18838_7_gram0_right_eq : splitChild? row18838Orientation.signs box18838_7_gram0_run0 0 0 8 9 (113188284582429) true = box18838_7_gram0_right := by decide +kernel

private def box18838_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram0_left.bind (run row18838Orientation.signs 15 0x653261323210a365a2652153213032102153603221303210215321303210))).map Grid.toRows)
private def box18838_7_gram1_run0 : Option (Grid 12) := box18838_7_gram1_run0Rows.map Grid.ofRows
private theorem box18838_7_gram1_run0_eq : (box18838_7_gram0_left.bind (run row18838Orientation.signs 15 0x653261323210a365a2652153213032102153603221303210215321303210)) = box18838_7_gram1_run0 := by decide +kernel

private theorem box18838_7_gram1_run : box18838_7_gram0_left.bind (run row18838Orientation.signs 15 0x653261323210a365a2652153213032102153603221303210215321303210) = box18838_7_gram1_run0 :=
  box18838_7_gram1_run0_eq

private def box18838_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram1_run0 0 0 7 8 (115383091528045) false).map Grid.toRows)
private def box18838_7_gram1_left : Option (Grid 12) := box18838_7_gram1_leftRows.map Grid.ofRows
private theorem box18838_7_gram1_left_eq : splitChild? row18838Orientation.signs box18838_7_gram1_run0 0 0 7 8 (115383091528045) false = box18838_7_gram1_left := by decide +kernel

private def box18838_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram1_run0 0 0 7 8 (115383091528045) true).map Grid.toRows)
private def box18838_7_gram1_right : Option (Grid 12) := box18838_7_gram1_rightRows.map Grid.ofRows
private theorem box18838_7_gram1_right_eq : splitChild? row18838Orientation.signs box18838_7_gram1_run0 0 0 7 8 (115383091528045) true = box18838_7_gram1_right := by decide +kernel

private def box18838_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_7_gram2_run0 : Option (Grid 12) := box18838_7_gram2_run0Rows.map Grid.ofRows
private theorem box18838_7_gram2_run0_eq : (box18838_7_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_7_gram2_run0 := by decide +kernel

private theorem box18838_7_gram2_run : box18838_7_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_7_gram2_run0 :=
  box18838_7_gram2_run0_eq

private def box18838_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram2_run0 0 0 8 9 (67167443027604) false).map Grid.toRows)
private def box18838_7_gram2_left : Option (Grid 12) := box18838_7_gram2_leftRows.map Grid.ofRows
private theorem box18838_7_gram2_left_eq : splitChild? row18838Orientation.signs box18838_7_gram2_run0 0 0 8 9 (67167443027604) false = box18838_7_gram2_left := by decide +kernel

private def box18838_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram2_run0 0 0 8 9 (67167443027604) true).map Grid.toRows)
private def box18838_7_gram2_right : Option (Grid 12) := box18838_7_gram2_rightRows.map Grid.ofRows
private theorem box18838_7_gram2_right_eq : splitChild? row18838Orientation.signs box18838_7_gram2_run0 0 0 8 9 (67167443027604) true = box18838_7_gram2_right := by decide +kernel

private def box18838_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram2_left.bind (run row18838Orientation.signs 11 0x64989864649898646498986464989864649898646498))).map Grid.toRows)
private def box18838_7_gram3_run0 : Option (Grid 12) := box18838_7_gram3_run0Rows.map Grid.ofRows
private theorem box18838_7_gram3_run0_eq : (box18838_7_gram2_left.bind (run row18838Orientation.signs 11 0x64989864649898646498986464989864649898646498)) = box18838_7_gram3_run0 := by decide +kernel

private theorem box18838_7_gram3_run : box18838_7_gram2_left.bind (run row18838Orientation.signs 11 0x64989864649898646498986464989864649898646498) = box18838_7_gram3_run0 :=
  box18838_7_gram3_run0_eq

def box18838_7_gram3 : Tree 12 := .close 11 0x64989864649898646498986464989864649898646498
private theorem box18838_7_gram3_checked : box18838_7_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_7_gram3_run (by decide +kernel)

private def box18838_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram2_right.bind (run row18838Orientation.signs 2 0x61846498))).map Grid.toRows)
private def box18838_7_gram4_run0 : Option (Grid 12) := box18838_7_gram4_run0Rows.map Grid.ofRows
private theorem box18838_7_gram4_run0_eq : (box18838_7_gram2_right.bind (run row18838Orientation.signs 2 0x61846498)) = box18838_7_gram4_run0 := by decide +kernel

private theorem box18838_7_gram4_run : box18838_7_gram2_right.bind (run row18838Orientation.signs 2 0x61846498) = box18838_7_gram4_run0 :=
  box18838_7_gram4_run0_eq

private def box18838_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram4_run0 0 0 7 8 (70459653446028) false).map Grid.toRows)
private def box18838_7_gram4_left : Option (Grid 12) := box18838_7_gram4_leftRows.map Grid.ofRows
private theorem box18838_7_gram4_left_eq : splitChild? row18838Orientation.signs box18838_7_gram4_run0 0 0 7 8 (70459653446028) false = box18838_7_gram4_left := by decide +kernel

private def box18838_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram4_run0 0 0 7 8 (70459653446028) true).map Grid.toRows)
private def box18838_7_gram4_right : Option (Grid 12) := box18838_7_gram4_rightRows.map Grid.ofRows
private theorem box18838_7_gram4_right_eq : splitChild? row18838Orientation.signs box18838_7_gram4_run0 0 0 7 8 (70459653446028) true = box18838_7_gram4_right := by decide +kernel

private def box18838_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram4_left.bind (run row18838Orientation.signs 5 0x81979187918481748173))).map Grid.toRows)
private def box18838_7_gram5_run0 : Option (Grid 12) := box18838_7_gram5_run0Rows.map Grid.ofRows
private theorem box18838_7_gram5_run0_eq : (box18838_7_gram4_left.bind (run row18838Orientation.signs 5 0x81979187918481748173)) = box18838_7_gram5_run0 := by decide +kernel

private theorem box18838_7_gram5_run : box18838_7_gram4_left.bind (run row18838Orientation.signs 5 0x81979187918481748173) = box18838_7_gram5_run0 :=
  box18838_7_gram5_run0_eq

def box18838_7_gram5 : Tree 12 := .close 5 0x81979187918481748173
private theorem box18838_7_gram5_checked : box18838_7_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_7_gram5_run (by decide +kernel)

private def box18838_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram4_right.bind (run row18838Orientation.signs 1 0xb387))).map Grid.toRows)
private def box18838_7_gram6_run0 : Option (Grid 12) := box18838_7_gram6_run0Rows.map Grid.ofRows
private theorem box18838_7_gram6_run0_eq : (box18838_7_gram4_right.bind (run row18838Orientation.signs 1 0xb387)) = box18838_7_gram6_run0 := by decide +kernel

private theorem box18838_7_gram6_run : box18838_7_gram4_right.bind (run row18838Orientation.signs 1 0xb387) = box18838_7_gram6_run0 :=
  box18838_7_gram6_run0_eq

private def box18838_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram6_run0 0 0 8 9 (90177863805016) false).map Grid.toRows)
private def box18838_7_gram6_left : Option (Grid 12) := box18838_7_gram6_leftRows.map Grid.ofRows
private theorem box18838_7_gram6_left_eq : splitChild? row18838Orientation.signs box18838_7_gram6_run0 0 0 8 9 (90177863805016) false = box18838_7_gram6_left := by decide +kernel

private def box18838_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram6_run0 0 0 8 9 (90177863805016) true).map Grid.toRows)
private def box18838_7_gram6_right : Option (Grid 12) := box18838_7_gram6_rightRows.map Grid.ofRows
private theorem box18838_7_gram6_right_eq : splitChild? row18838Orientation.signs box18838_7_gram6_run0 0 0 8 9 (90177863805016) true = box18838_7_gram6_right := by decide +kernel

private def box18838_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram6_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_7_gram7_run0 : Option (Grid 12) := box18838_7_gram7_run0Rows.map Grid.ofRows
private theorem box18838_7_gram7_run0_eq : (box18838_7_gram6_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_7_gram7_run0 := by decide +kernel

private theorem box18838_7_gram7_run : box18838_7_gram6_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_7_gram7_run0 :=
  box18838_7_gram7_run0_eq

private def box18838_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram7_run0 0 0 7 8 (92921372487036) false).map Grid.toRows)
private def box18838_7_gram7_left : Option (Grid 12) := box18838_7_gram7_leftRows.map Grid.ofRows
private theorem box18838_7_gram7_left_eq : splitChild? row18838Orientation.signs box18838_7_gram7_run0 0 0 7 8 (92921372487036) false = box18838_7_gram7_left := by decide +kernel

private def box18838_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram7_run0 0 0 7 8 (92921372487036) true).map Grid.toRows)
private def box18838_7_gram7_right : Option (Grid 12) := box18838_7_gram7_rightRows.map Grid.ofRows
private theorem box18838_7_gram7_right_eq : splitChild? row18838Orientation.signs box18838_7_gram7_run0 0 0 7 8 (92921372487036) true = box18838_7_gram7_right := by decide +kernel

private def box18838_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram7_left.bind (run row18838Orientation.signs 8 0x21602130321021636031618481748173))).map Grid.toRows)
private def box18838_7_gram8_run0 : Option (Grid 12) := box18838_7_gram8_run0Rows.map Grid.ofRows
private theorem box18838_7_gram8_run0_eq : (box18838_7_gram7_left.bind (run row18838Orientation.signs 8 0x21602130321021636031618481748173)) = box18838_7_gram8_run0 := by decide +kernel

private theorem box18838_7_gram8_run : box18838_7_gram7_left.bind (run row18838Orientation.signs 8 0x21602130321021636031618481748173) = box18838_7_gram8_run0 :=
  box18838_7_gram8_run0_eq

def box18838_7_gram8 : Tree 12 := .close 8 0x21602130321021636031618481748173
private theorem box18838_7_gram8_checked : box18838_7_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_7_gram8_run (by decide +kernel)

private def box18838_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram7_right.bind (run row18838Orientation.signs 16 0x312032a621a6a263a163a653a25365323210a3b7a1652163a798b38761848174))).map Grid.toRows)
private def box18838_7_gram9_run0 : Option (Grid 12) := box18838_7_gram9_run0Rows.map Grid.ofRows
private theorem box18838_7_gram9_run0_eq : (box18838_7_gram7_right.bind (run row18838Orientation.signs 16 0x312032a621a6a263a163a653a25365323210a3b7a1652163a798b38761848174)) = box18838_7_gram9_run0 := by decide +kernel

private theorem box18838_7_gram9_run : box18838_7_gram7_right.bind (run row18838Orientation.signs 16 0x312032a621a6a263a163a653a25365323210a3b7a1652163a798b38761848174) = box18838_7_gram9_run0 :=
  box18838_7_gram9_run0_eq

def box18838_7_gram9 : Tree 12 := .close 16 0x312032a621a6a263a163a653a25365323210a3b7a1652163a798b38761848174
private theorem box18838_7_gram9_checked : box18838_7_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box18838_7_gram9_run (by decide +kernel)

def box18838_7_gram7 : Tree 12 := .split 1 0x6498 7 8 (92921372487036) box18838_7_gram8 box18838_7_gram9
private theorem box18838_7_gram7_checked : box18838_7_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_7_gram7_run box18838_7_gram7_left_eq box18838_7_gram7_right_eq box18838_7_gram8_checked box18838_7_gram9_checked

private def box18838_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram6_right.bind (run row18838Orientation.signs 29 0x6021216021306120321021a6a176a16561848174a253a7917691a361a261603171a9a3b7a1978196a165918461747691a7987698649881969184))).map Grid.toRows)
private def box18838_7_gram10_run0 : Option (Grid 12) := box18838_7_gram10_run0Rows.map Grid.ofRows
private theorem box18838_7_gram10_run0_eq : (box18838_7_gram6_right.bind (run row18838Orientation.signs 29 0x6021216021306120321021a6a176a16561848174a253a7917691a361a261603171a9a3b7a1978196a165918461747691a7987698649881969184)) = box18838_7_gram10_run0 := by decide +kernel

private theorem box18838_7_gram10_run : box18838_7_gram6_right.bind (run row18838Orientation.signs 29 0x6021216021306120321021a6a176a16561848174a253a7917691a361a261603171a9a3b7a1978196a165918461747691a7987698649881969184) = box18838_7_gram10_run0 :=
  box18838_7_gram10_run0_eq

def box18838_7_gram10 : Tree 12 := .close 29 0x6021216021306120321021a6a176a16561848174a253a7917691a361a261603171a9a3b7a1978196a165918461747691a7987698649881969184
private theorem box18838_7_gram10_checked : box18838_7_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box18838_7_gram10_run (by decide +kernel)

def box18838_7_gram6 : Tree 12 := .split 1 0xb387 8 9 (90177863805016) box18838_7_gram7 box18838_7_gram10
private theorem box18838_7_gram6_checked : box18838_7_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_7_gram6_run box18838_7_gram6_left_eq box18838_7_gram6_right_eq box18838_7_gram7_checked box18838_7_gram10_checked

def box18838_7_gram4 : Tree 12 := .split 2 0x61846498 7 8 (70459653446028) box18838_7_gram5 box18838_7_gram6
private theorem box18838_7_gram4_checked : box18838_7_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_7_gram4_run box18838_7_gram4_left_eq box18838_7_gram4_right_eq box18838_7_gram5_checked box18838_7_gram6_checked

def box18838_7_gram2 : Tree 12 := .split 1 0x8173 8 9 (67167443027604) box18838_7_gram3 box18838_7_gram4
private theorem box18838_7_gram2_checked : box18838_7_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_7_gram2_run box18838_7_gram2_left_eq box18838_7_gram2_right_eq box18838_7_gram3_checked box18838_7_gram4_checked

private theorem box18838_7_gram11_run : box18838_7_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_7_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_7_gram1_right

private def box18838_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram1_right 0 0 8 9 (67167443027604) false).map Grid.toRows)
private def box18838_7_gram11_left : Option (Grid 12) := box18838_7_gram11_leftRows.map Grid.ofRows
private theorem box18838_7_gram11_left_eq : splitChild? row18838Orientation.signs box18838_7_gram1_right 0 0 8 9 (67167443027604) false = box18838_7_gram11_left := by decide +kernel

private def box18838_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram1_right 0 0 8 9 (67167443027604) true).map Grid.toRows)
private def box18838_7_gram11_right : Option (Grid 12) := box18838_7_gram11_rightRows.map Grid.ofRows
private theorem box18838_7_gram11_right_eq : splitChild? row18838Orientation.signs box18838_7_gram1_right 0 0 8 9 (67167443027604) true = box18838_7_gram11_right := by decide +kernel

private def box18838_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram11_left.bind (run row18838Orientation.signs 11 0x64989864649898646498986464989864649898646498))).map Grid.toRows)
private def box18838_7_gram12_run0 : Option (Grid 12) := box18838_7_gram12_run0Rows.map Grid.ofRows
private theorem box18838_7_gram12_run0_eq : (box18838_7_gram11_left.bind (run row18838Orientation.signs 11 0x64989864649898646498986464989864649898646498)) = box18838_7_gram12_run0 := by decide +kernel

private theorem box18838_7_gram12_run : box18838_7_gram11_left.bind (run row18838Orientation.signs 11 0x64989864649898646498986464989864649898646498) = box18838_7_gram12_run0 :=
  box18838_7_gram12_run0_eq

def box18838_7_gram12 : Tree 12 := .close 11 0x64989864649898646498986464989864649898646498
private theorem box18838_7_gram12_checked : box18838_7_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box18838_7_gram12_run (by decide +kernel)

private def box18838_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram11_right.bind (run row18838Orientation.signs 2 0xa7986498))).map Grid.toRows)
private def box18838_7_gram13_run0 : Option (Grid 12) := box18838_7_gram13_run0Rows.map Grid.ofRows
private theorem box18838_7_gram13_run0_eq : (box18838_7_gram11_right.bind (run row18838Orientation.signs 2 0xa7986498)) = box18838_7_gram13_run0 := by decide +kernel

private theorem box18838_7_gram13_run : box18838_7_gram11_right.bind (run row18838Orientation.signs 2 0xa7986498) = box18838_7_gram13_run0 :=
  box18838_7_gram13_run0_eq

private def box18838_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram13_run0 0 0 7 8 (160306529610061) false).map Grid.toRows)
private def box18838_7_gram13_left : Option (Grid 12) := box18838_7_gram13_leftRows.map Grid.ofRows
private theorem box18838_7_gram13_left_eq : splitChild? row18838Orientation.signs box18838_7_gram13_run0 0 0 7 8 (160306529610061) false = box18838_7_gram13_left := by decide +kernel

private def box18838_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_7_gram13_run0 0 0 7 8 (160306529610061) true).map Grid.toRows)
private def box18838_7_gram13_right : Option (Grid 12) := box18838_7_gram13_rightRows.map Grid.ofRows
private theorem box18838_7_gram13_right_eq : splitChild? row18838Orientation.signs box18838_7_gram13_run0 0 0 7 8 (160306529610061) true = box18838_7_gram13_right := by decide +kernel

private def box18838_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram13_left.bind (run row18838Orientation.signs 30 0x74327241324142314321213072a87298a8b743b632a682964296928692a382a3a783a253b6a893a8a8b7a3b7b3a5a365a783b563b6a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_7_gram14_run0 : Option (Grid 12) := box18838_7_gram14_run0Rows.map Grid.ofRows
private theorem box18838_7_gram14_run0_eq : (box18838_7_gram13_left.bind (run row18838Orientation.signs 30 0x74327241324142314321213072a87298a8b743b632a682964296928692a382a3a783a253b6a893a8a8b7a3b7b3a5a365a783b563b6a8a8b7a3b7b387)) = box18838_7_gram14_run0 := by decide +kernel

private theorem box18838_7_gram14_run : box18838_7_gram13_left.bind (run row18838Orientation.signs 30 0x74327241324142314321213072a87298a8b743b632a682964296928692a382a3a783a253b6a893a8a8b7a3b7b3a5a365a783b563b6a8a8b7a3b7b387) = box18838_7_gram14_run0 :=
  box18838_7_gram14_run0_eq

def box18838_7_gram14 : Tree 12 := .close 30 0x74327241324142314321213072a87298a8b743b632a682964296928692a382a3a783a253b6a893a8a8b7a3b7b3a5a365a783b563b6a8a8b7a3b7b387
private theorem box18838_7_gram14_checked : box18838_7_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box18838_7_gram14_run (by decide +kernel)

private def box18838_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram13_right.bind (run row18838Orientation.signs 2 0x98767684))).map Grid.toRows)
private def box18838_7_gram15_run0 : Option (Grid 12) := box18838_7_gram15_run0Rows.map Grid.ofRows
private theorem box18838_7_gram15_run0_eq : (box18838_7_gram13_right.bind (run row18838Orientation.signs 2 0x98767684)) = box18838_7_gram15_run0 := by decide +kernel

private theorem box18838_7_gram15_run : box18838_7_gram13_right.bind (run row18838Orientation.signs 2 0x98767684) = box18838_7_gram15_run0 :=
  box18838_7_gram15_run0_eq

def box18838_7_gram15 : Tree 12 := .close 2 0x98767684
private theorem box18838_7_gram15_checked : box18838_7_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box18838_7_gram15_run (by decide +kernel)

def box18838_7_gram13 : Tree 12 := .split 2 0xa7986498 7 8 (160306529610061) box18838_7_gram14 box18838_7_gram15
private theorem box18838_7_gram13_checked : box18838_7_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box18838_7_gram13_run box18838_7_gram13_left_eq box18838_7_gram13_right_eq box18838_7_gram14_checked box18838_7_gram15_checked

def box18838_7_gram11 : Tree 12 := .split 0 0x0 8 9 (67167443027604) box18838_7_gram12 box18838_7_gram13
private theorem box18838_7_gram11_checked : box18838_7_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_7_gram11_run box18838_7_gram11_left_eq box18838_7_gram11_right_eq box18838_7_gram12_checked box18838_7_gram13_checked

def box18838_7_gram1 : Tree 12 := .split 15 0x653261323210a365a2652153213032102153603221303210215321303210 7 8 (115383091528045) box18838_7_gram2 box18838_7_gram11
private theorem box18838_7_gram1_checked : box18838_7_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_7_gram1_run box18838_7_gram1_left_eq box18838_7_gram1_right_eq box18838_7_gram2_checked box18838_7_gram11_checked

private def box18838_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_7_gram0_right.bind (run row18838Orientation.signs 20 0x91a8a19781966194918498a3a3b78196a36561949184a798b398a896819681946194918461323210))).map Grid.toRows)
private def box18838_7_gram16_run0 : Option (Grid 12) := box18838_7_gram16_run0Rows.map Grid.ofRows
private theorem box18838_7_gram16_run0_eq : (box18838_7_gram0_right.bind (run row18838Orientation.signs 20 0x91a8a19781966194918498a3a3b78196a36561949184a798b398a896819681946194918461323210)) = box18838_7_gram16_run0 := by decide +kernel

private theorem box18838_7_gram16_run : box18838_7_gram0_right.bind (run row18838Orientation.signs 20 0x91a8a19781966194918498a3a3b78196a36561949184a798b398a896819681946194918461323210) = box18838_7_gram16_run0 :=
  box18838_7_gram16_run0_eq

def box18838_7_gram16 : Tree 12 := .close 20 0x91a8a19781966194918498a3a3b78196a36561949184a798b398a896819681946194918461323210
private theorem box18838_7_gram16_checked : box18838_7_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_7_gram16_run (by decide +kernel)

def box18838_7_gram0 : Tree 12 := .split 21 0x21536152653221303210215321303210215321303210215321303210a386726321533260814021303210 8 9 (113188284582429) box18838_7_gram1 box18838_7_gram16
private theorem box18838_7_gram0_checked : box18838_7_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_7_start = true :=
  Tree.checkToFrom_split_eq box18838_7_gram0_run box18838_7_gram0_left_eq box18838_7_gram0_right_eq box18838_7_gram1_checked box18838_7_gram16_checked

def box18838_7 : CoherenceTree 12 := .box box18838_7_gram0

theorem box18838_7_checked : box18838_7.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18838_7_gram0)
    box18838_7_start_eq box18838_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
