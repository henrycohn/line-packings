module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27660_8_start : Option (Grid 12) := box27660_8_startRows.map Grid.ofRows
private theorem box27660_8_start_eq : (some (angleStart row27660Pattern row27660Cuts (206743370393976, 207112806300908))) = box27660_8_start := by decide +kernel

private def box27660_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_start.bind (run row27660Orientation.signs 4 0xb398b5a285315021))).map Grid.toRows)
private def box27660_8_gram0_run0 : Option (Grid 12) := box27660_8_gram0_run0Rows.map Grid.ofRows
private theorem box27660_8_gram0_run0_eq : (box27660_8_start.bind (run row27660Orientation.signs 4 0xb398b5a285315021)) = box27660_8_gram0_run0 := by decide +kernel

private theorem box27660_8_gram0_run : box27660_8_start.bind (run row27660Orientation.signs 4 0xb398b5a285315021) = box27660_8_gram0_run0 :=
  box27660_8_gram0_run0_eq

private def box27660_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram0_run0 0 0 1 7 (-114671920349500) false).map Grid.toRows)
private def box27660_8_gram0_left : Option (Grid 12) := box27660_8_gram0_leftRows.map Grid.ofRows
private theorem box27660_8_gram0_left_eq : splitChild? row27660Orientation.signs box27660_8_gram0_run0 0 0 1 7 (-114671920349500) false = box27660_8_gram0_left := by decide +kernel

private def box27660_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram0_run0 0 0 1 7 (-114671920349500) true).map Grid.toRows)
private def box27660_8_gram0_right : Option (Grid 12) := box27660_8_gram0_rightRows.map Grid.ofRows
private theorem box27660_8_gram0_right_eq : splitChild? row27660Orientation.signs box27660_8_gram0_run0 0 0 1 7 (-114671920349500) true = box27660_8_gram0_right := by decide +kernel

private def box27660_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_8_gram1_run0 : Option (Grid 12) := box27660_8_gram1_run0Rows.map Grid.ofRows
private theorem box27660_8_gram1_run0_eq : (box27660_8_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_8_gram1_run0 := by decide +kernel

private theorem box27660_8_gram1_run : box27660_8_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_8_gram1_run0 :=
  box27660_8_gram1_run0_eq

private def box27660_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram1_run0 0 0 3 4 (129366020148848) false).map Grid.toRows)
private def box27660_8_gram1_left : Option (Grid 12) := box27660_8_gram1_leftRows.map Grid.ofRows
private theorem box27660_8_gram1_left_eq : splitChild? row27660Orientation.signs box27660_8_gram1_run0 0 0 3 4 (129366020148848) false = box27660_8_gram1_left := by decide +kernel

private def box27660_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram1_run0 0 0 3 4 (129366020148848) true).map Grid.toRows)
private def box27660_8_gram1_right : Option (Grid 12) := box27660_8_gram1_rightRows.map Grid.ofRows
private theorem box27660_8_gram1_right_eq : splitChild? row27660Orientation.signs box27660_8_gram1_run0 0 0 3 4 (129366020148848) true = box27660_8_gram1_right := by decide +kernel

private def box27660_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram1_left.bind (run row27660Orientation.signs 25 0xb120b1757194b084b083b253b54391433210b3844381849021808230321082b7819391438043438140818741849021508043))).map Grid.toRows)
private def box27660_8_gram2_run0 : Option (Grid 12) := box27660_8_gram2_run0Rows.map Grid.ofRows
private theorem box27660_8_gram2_run0_eq : (box27660_8_gram1_left.bind (run row27660Orientation.signs 25 0xb120b1757194b084b083b253b54391433210b3844381849021808230321082b7819391438043438140818741849021508043)) = box27660_8_gram2_run0 := by decide +kernel

private theorem box27660_8_gram2_run : box27660_8_gram1_left.bind (run row27660Orientation.signs 25 0xb120b1757194b084b083b253b54391433210b3844381849021808230321082b7819391438043438140818741849021508043) = box27660_8_gram2_run0 :=
  box27660_8_gram2_run0_eq

def box27660_8_gram2 : Tree 12 := .close 25 0xb120b1757194b084b083b253b54391433210b3844381849021808230321082b7819391438043438140818741849021508043
private theorem box27660_8_gram2_checked : box27660_8_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram2_run (by decide +kernel)

private theorem box27660_8_gram3_run : box27660_8_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_8_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_8_gram1_right

private def box27660_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram1_right 0 0 1 7 (-160892363325204) false).map Grid.toRows)
private def box27660_8_gram3_left : Option (Grid 12) := box27660_8_gram3_leftRows.map Grid.ofRows
private theorem box27660_8_gram3_left_eq : splitChild? row27660Orientation.signs box27660_8_gram1_right 0 0 1 7 (-160892363325204) false = box27660_8_gram3_left := by decide +kernel

private def box27660_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram1_right 0 0 1 7 (-160892363325204) true).map Grid.toRows)
private def box27660_8_gram3_right : Option (Grid 12) := box27660_8_gram3_rightRows.map Grid.ofRows
private theorem box27660_8_gram3_right_eq : splitChild? row27660Orientation.signs box27660_8_gram1_right 0 0 1 7 (-160892363325204) true = box27660_8_gram3_right := by decide +kernel

private theorem box27660_8_gram4_run : box27660_8_gram3_left.bind (run row27660Orientation.signs 0 0x0) = box27660_8_gram3_left :=
  run_from_zero row27660Orientation.signs 0 box27660_8_gram3_left

private def box27660_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram3_left 0 0 3 4 (168239413224878) false).map Grid.toRows)
private def box27660_8_gram4_left : Option (Grid 12) := box27660_8_gram4_leftRows.map Grid.ofRows
private theorem box27660_8_gram4_left_eq : splitChild? row27660Orientation.signs box27660_8_gram3_left 0 0 3 4 (168239413224878) false = box27660_8_gram4_left := by decide +kernel

private def box27660_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram3_left 0 0 3 4 (168239413224878) true).map Grid.toRows)
private def box27660_8_gram4_right : Option (Grid 12) := box27660_8_gram4_rightRows.map Grid.ofRows
private theorem box27660_8_gram4_right_eq : splitChild? row27660Orientation.signs box27660_8_gram3_left 0 0 3 4 (168239413224878) true = box27660_8_gram4_right := by decide +kernel

private def box27660_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram4_left.bind (run row27660Orientation.signs 12 0x80b780b4b084b054b0738043547187417341714070414031))).map Grid.toRows)
private def box27660_8_gram5_run0 : Option (Grid 12) := box27660_8_gram5_run0Rows.map Grid.ofRows
private theorem box27660_8_gram5_run0_eq : (box27660_8_gram4_left.bind (run row27660Orientation.signs 12 0x80b780b4b084b054b0738043547187417341714070414031)) = box27660_8_gram5_run0 := by decide +kernel

private theorem box27660_8_gram5_run : box27660_8_gram4_left.bind (run row27660Orientation.signs 12 0x80b780b4b084b054b0738043547187417341714070414031) = box27660_8_gram5_run0 :=
  box27660_8_gram5_run0_eq

def box27660_8_gram5 : Tree 12 := .close 12 0x80b780b4b084b054b0738043547187417341714070414031
private theorem box27660_8_gram5_checked : box27660_8_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram5_run (by decide +kernel)

private def box27660_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram4_right.bind (run row27660Orientation.signs 8 0x42314297219797408493914370414031))).map Grid.toRows)
private def box27660_8_gram6_run0 : Option (Grid 12) := box27660_8_gram6_run0Rows.map Grid.ofRows
private theorem box27660_8_gram6_run0_eq : (box27660_8_gram4_right.bind (run row27660Orientation.signs 8 0x42314297219797408493914370414031)) = box27660_8_gram6_run0 := by decide +kernel

private theorem box27660_8_gram6_run : box27660_8_gram4_right.bind (run row27660Orientation.signs 8 0x42314297219797408493914370414031) = box27660_8_gram6_run0 :=
  box27660_8_gram6_run0_eq

private def box27660_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram6_run0 0 0 1 7 (-183360706272231) false).map Grid.toRows)
private def box27660_8_gram6_left : Option (Grid 12) := box27660_8_gram6_leftRows.map Grid.ofRows
private theorem box27660_8_gram6_left_eq : splitChild? row27660Orientation.signs box27660_8_gram6_run0 0 0 1 7 (-183360706272231) false = box27660_8_gram6_left := by decide +kernel

private def box27660_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram6_run0 0 0 1 7 (-183360706272231) true).map Grid.toRows)
private def box27660_8_gram6_right : Option (Grid 12) := box27660_8_gram6_rightRows.map Grid.ofRows
private theorem box27660_8_gram6_right_eq : splitChild? row27660Orientation.signs box27660_8_gram6_run0 0 0 1 7 (-183360706272231) true = box27660_8_gram6_right := by decide +kernel

private def box27660_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram6_left.bind (run row27660Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27660_8_gram7_run0 : Option (Grid 12) := box27660_8_gram7_run0Rows.map Grid.ofRows
private theorem box27660_8_gram7_run0_eq : (box27660_8_gram6_left.bind (run row27660Orientation.signs 1 0x7210)) = box27660_8_gram7_run0 := by decide +kernel

private theorem box27660_8_gram7_run : box27660_8_gram6_left.bind (run row27660Orientation.signs 1 0x7210) = box27660_8_gram7_run0 :=
  box27660_8_gram7_run0_eq

def box27660_8_gram7 : Tree 12 := .close 1 0x7210
private theorem box27660_8_gram7_checked : box27660_8_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram7_run (by decide +kernel)

private def box27660_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram6_right.bind (run row27660Orientation.signs 17 0x73b8b375b584b542548185b7b254b5424251423132102197b2548793547187417341))).map Grid.toRows)
private def box27660_8_gram8_run0 : Option (Grid 12) := box27660_8_gram8_run0Rows.map Grid.ofRows
private theorem box27660_8_gram8_run0_eq : (box27660_8_gram6_right.bind (run row27660Orientation.signs 17 0x73b8b375b584b542548185b7b254b5424251423132102197b2548793547187417341)) = box27660_8_gram8_run0 := by decide +kernel

private theorem box27660_8_gram8_run : box27660_8_gram6_right.bind (run row27660Orientation.signs 17 0x73b8b375b584b542548185b7b254b5424251423132102197b2548793547187417341) = box27660_8_gram8_run0 :=
  box27660_8_gram8_run0_eq

def box27660_8_gram8 : Tree 12 := .close 17 0x73b8b375b584b542548185b7b254b5424251423132102197b2548793547187417341
private theorem box27660_8_gram8_checked : box27660_8_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram8_run (by decide +kernel)

def box27660_8_gram6 : Tree 12 := .split 8 0x42314297219797408493914370414031 1 7 (-183360706272231) box27660_8_gram7 box27660_8_gram8
private theorem box27660_8_gram6_checked : box27660_8_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram6_run box27660_8_gram6_left_eq box27660_8_gram6_right_eq box27660_8_gram7_checked box27660_8_gram8_checked

def box27660_8_gram4 : Tree 12 := .split 0 0x0 3 4 (168239413224878) box27660_8_gram5 box27660_8_gram6
private theorem box27660_8_gram4_checked : box27660_8_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram4_run box27660_8_gram4_left_eq box27660_8_gram4_right_eq box27660_8_gram5_checked box27660_8_gram6_checked

private def box27660_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram3_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_8_gram9_run0 : Option (Grid 12) := box27660_8_gram9_run0Rows.map Grid.ofRows
private theorem box27660_8_gram9_run0_eq : (box27660_8_gram3_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_8_gram9_run0 := by decide +kernel

private theorem box27660_8_gram9_run : box27660_8_gram3_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_8_gram9_run0 :=
  box27660_8_gram9_run0_eq

private def box27660_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram9_run0 0 0 3 4 (168239413224878) false).map Grid.toRows)
private def box27660_8_gram9_left : Option (Grid 12) := box27660_8_gram9_leftRows.map Grid.ofRows
private theorem box27660_8_gram9_left_eq : splitChild? row27660Orientation.signs box27660_8_gram9_run0 0 0 3 4 (168239413224878) false = box27660_8_gram9_left := by decide +kernel

private def box27660_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram9_run0 0 0 3 4 (168239413224878) true).map Grid.toRows)
private def box27660_8_gram9_right : Option (Grid 12) := box27660_8_gram9_rightRows.map Grid.ofRows
private theorem box27660_8_gram9_right_eq : splitChild? row27660Orientation.signs box27660_8_gram9_run0 0 0 3 4 (168239413224878) true = box27660_8_gram9_right := by decide +kernel

private def box27660_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram9_left.bind (run row27660Orientation.signs 6 0x50212150b074849380434031))).map Grid.toRows)
private def box27660_8_gram10_run0 : Option (Grid 12) := box27660_8_gram10_run0Rows.map Grid.ofRows
private theorem box27660_8_gram10_run0_eq : (box27660_8_gram9_left.bind (run row27660Orientation.signs 6 0x50212150b074849380434031)) = box27660_8_gram10_run0 := by decide +kernel

private theorem box27660_8_gram10_run : box27660_8_gram9_left.bind (run row27660Orientation.signs 6 0x50212150b074849380434031) = box27660_8_gram10_run0 :=
  box27660_8_gram10_run0_eq

private def box27660_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram10_run0 0 0 1 7 (-137782141837352) false).map Grid.toRows)
private def box27660_8_gram10_left : Option (Grid 12) := box27660_8_gram10_leftRows.map Grid.ofRows
private theorem box27660_8_gram10_left_eq : splitChild? row27660Orientation.signs box27660_8_gram10_run0 0 0 1 7 (-137782141837352) false = box27660_8_gram10_left := by decide +kernel

private def box27660_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram10_run0 0 0 1 7 (-137782141837352) true).map Grid.toRows)
private def box27660_8_gram10_right : Option (Grid 12) := box27660_8_gram10_rightRows.map Grid.ofRows
private theorem box27660_8_gram10_right_eq : splitChild? row27660Orientation.signs box27660_8_gram10_run0 0 0 1 7 (-137782141837352) true = box27660_8_gram10_right := by decide +kernel

private def box27660_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041))).map Grid.toRows)
private def box27660_8_gram11_run0 : Option (Grid 12) := box27660_8_gram11_run0Rows.map Grid.ofRows
private theorem box27660_8_gram11_run0_eq : (box27660_8_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041)) = box27660_8_gram11_run0 := by decide +kernel

private theorem box27660_8_gram11_run : box27660_8_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041) = box27660_8_gram11_run0 :=
  box27660_8_gram11_run0_eq

def box27660_8_gram11 : Tree 12 := .close 8 0x80b7b084b054b0735471874173417041
private theorem box27660_8_gram11_checked : box27660_8_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram11_run (by decide +kernel)

private def box27660_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram10_right.bind (run row27660Orientation.signs 10 0x73b8b375b3545341b540b0735471874173417041))).map Grid.toRows)
private def box27660_8_gram12_run0 : Option (Grid 12) := box27660_8_gram12_run0Rows.map Grid.ofRows
private theorem box27660_8_gram12_run0_eq : (box27660_8_gram10_right.bind (run row27660Orientation.signs 10 0x73b8b375b3545341b540b0735471874173417041)) = box27660_8_gram12_run0 := by decide +kernel

private theorem box27660_8_gram12_run : box27660_8_gram10_right.bind (run row27660Orientation.signs 10 0x73b8b375b3545341b540b0735471874173417041) = box27660_8_gram12_run0 :=
  box27660_8_gram12_run0_eq

def box27660_8_gram12 : Tree 12 := .close 10 0x73b8b375b3545341b540b0735471874173417041
private theorem box27660_8_gram12_checked : box27660_8_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram12_run (by decide +kernel)

def box27660_8_gram10 : Tree 12 := .split 6 0x50212150b074849380434031 1 7 (-137782141837352) box27660_8_gram11 box27660_8_gram12
private theorem box27660_8_gram10_checked : box27660_8_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram10_run box27660_8_gram10_left_eq box27660_8_gram10_right_eq box27660_8_gram11_checked box27660_8_gram12_checked

private def box27660_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_8_gram13_run0 : Option (Grid 12) := box27660_8_gram13_run0Rows.map Grid.ofRows
private theorem box27660_8_gram13_run0_eq : (box27660_8_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_8_gram13_run0 := by decide +kernel

private theorem box27660_8_gram13_run : box27660_8_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_8_gram13_run0 :=
  box27660_8_gram13_run0_eq

private def box27660_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram13_run0 0 0 1 7 (-137782141837352) false).map Grid.toRows)
private def box27660_8_gram13_left : Option (Grid 12) := box27660_8_gram13_leftRows.map Grid.ofRows
private theorem box27660_8_gram13_left_eq : splitChild? row27660Orientation.signs box27660_8_gram13_run0 0 0 1 7 (-137782141837352) false = box27660_8_gram13_left := by decide +kernel

private def box27660_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram13_run0 0 0 1 7 (-137782141837352) true).map Grid.toRows)
private def box27660_8_gram13_right : Option (Grid 12) := box27660_8_gram13_rightRows.map Grid.ofRows
private theorem box27660_8_gram13_right_eq : splitChild? row27660Orientation.signs box27660_8_gram13_run0 0 0 1 7 (-137782141837352) true = box27660_8_gram13_right := by decide +kernel

private def box27660_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram13_left.bind (run row27660Orientation.signs 13 0x73b8b37573b8b375b5a273b8b354b25442515341547187417341))).map Grid.toRows)
private def box27660_8_gram14_run0 : Option (Grid 12) := box27660_8_gram14_run0Rows.map Grid.ofRows
private theorem box27660_8_gram14_run0_eq : (box27660_8_gram13_left.bind (run row27660Orientation.signs 13 0x73b8b37573b8b375b5a273b8b354b25442515341547187417341)) = box27660_8_gram14_run0 := by decide +kernel

private theorem box27660_8_gram14_run : box27660_8_gram13_left.bind (run row27660Orientation.signs 13 0x73b8b37573b8b375b5a273b8b354b25442515341547187417341) = box27660_8_gram14_run0 :=
  box27660_8_gram14_run0_eq

def box27660_8_gram14 : Tree 12 := .close 13 0x73b8b37573b8b375b5a273b8b354b25442515341547187417341
private theorem box27660_8_gram14_checked : box27660_8_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram14_run (by decide +kernel)

private def box27660_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram13_right.bind (run row27660Orientation.signs 4 0x5341b07454718741))).map Grid.toRows)
private def box27660_8_gram15_run0 : Option (Grid 12) := box27660_8_gram15_run0Rows.map Grid.ofRows
private theorem box27660_8_gram15_run0_eq : (box27660_8_gram13_right.bind (run row27660Orientation.signs 4 0x5341b07454718741)) = box27660_8_gram15_run0 := by decide +kernel

private theorem box27660_8_gram15_run : box27660_8_gram13_right.bind (run row27660Orientation.signs 4 0x5341b07454718741) = box27660_8_gram15_run0 :=
  box27660_8_gram15_run0_eq

private def box27660_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram15_run0 0 0 3 4 (187676109762893) false).map Grid.toRows)
private def box27660_8_gram15_left : Option (Grid 12) := box27660_8_gram15_leftRows.map Grid.ofRows
private theorem box27660_8_gram15_left_eq : splitChild? row27660Orientation.signs box27660_8_gram15_run0 0 0 3 4 (187676109762893) false = box27660_8_gram15_left := by decide +kernel

private def box27660_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram15_run0 0 0 3 4 (187676109762893) true).map Grid.toRows)
private def box27660_8_gram15_right : Option (Grid 12) := box27660_8_gram15_rightRows.map Grid.ofRows
private theorem box27660_8_gram15_right_eq : splitChild? row27660Orientation.signs box27660_8_gram15_run0 0 0 3 4 (187676109762893) true = box27660_8_gram15_right := by decide +kernel

private def box27660_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram15_left.bind (run row27660Orientation.signs 16 0x80b4b084b0738043804173b8b398b375b984b054849373415341704150414031))).map Grid.toRows)
private def box27660_8_gram16_run0 : Option (Grid 12) := box27660_8_gram16_run0Rows.map Grid.ofRows
private theorem box27660_8_gram16_run0_eq : (box27660_8_gram15_left.bind (run row27660Orientation.signs 16 0x80b4b084b0738043804173b8b398b375b984b054849373415341704150414031)) = box27660_8_gram16_run0 := by decide +kernel

private theorem box27660_8_gram16_run : box27660_8_gram15_left.bind (run row27660Orientation.signs 16 0x80b4b084b0738043804173b8b398b375b984b054849373415341704150414031) = box27660_8_gram16_run0 :=
  box27660_8_gram16_run0_eq

def box27660_8_gram16 : Tree 12 := .close 16 0x80b4b084b0738043804173b8b398b375b984b054849373415341704150414031
private theorem box27660_8_gram16_checked : box27660_8_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram16_run (by decide +kernel)

private def box27660_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram15_right.bind (run row27660Orientation.signs 16 0x5493958354818541954085b781938741b5409184b05484938193914350414031))).map Grid.toRows)
private def box27660_8_gram17_run0 : Option (Grid 12) := box27660_8_gram17_run0Rows.map Grid.ofRows
private theorem box27660_8_gram17_run0_eq : (box27660_8_gram15_right.bind (run row27660Orientation.signs 16 0x5493958354818541954085b781938741b5409184b05484938193914350414031)) = box27660_8_gram17_run0 := by decide +kernel

private theorem box27660_8_gram17_run : box27660_8_gram15_right.bind (run row27660Orientation.signs 16 0x5493958354818541954085b781938741b5409184b05484938193914350414031) = box27660_8_gram17_run0 :=
  box27660_8_gram17_run0_eq

def box27660_8_gram17 : Tree 12 := .close 16 0x5493958354818541954085b781938741b5409184b05484938193914350414031
private theorem box27660_8_gram17_checked : box27660_8_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram17_run (by decide +kernel)

def box27660_8_gram15 : Tree 12 := .split 4 0x5341b07454718741 3 4 (187676109762893) box27660_8_gram16 box27660_8_gram17
private theorem box27660_8_gram15_checked : box27660_8_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram15_run box27660_8_gram15_left_eq box27660_8_gram15_right_eq box27660_8_gram16_checked box27660_8_gram17_checked

def box27660_8_gram13 : Tree 12 := .split 3 0x918484934031 1 7 (-137782141837352) box27660_8_gram14 box27660_8_gram15
private theorem box27660_8_gram13_checked : box27660_8_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram13_run box27660_8_gram13_left_eq box27660_8_gram13_right_eq box27660_8_gram14_checked box27660_8_gram15_checked

def box27660_8_gram9 : Tree 12 := .split 2 0x95415471 3 4 (168239413224878) box27660_8_gram10 box27660_8_gram13
private theorem box27660_8_gram9_checked : box27660_8_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram9_run box27660_8_gram9_left_eq box27660_8_gram9_right_eq box27660_8_gram10_checked box27660_8_gram13_checked

def box27660_8_gram3 : Tree 12 := .split 0 0x0 1 7 (-160892363325204) box27660_8_gram4 box27660_8_gram9
private theorem box27660_8_gram3_checked : box27660_8_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram3_run box27660_8_gram3_left_eq box27660_8_gram3_right_eq box27660_8_gram4_checked box27660_8_gram9_checked

def box27660_8_gram1 : Tree 12 := .split 1 0x9174 3 4 (129366020148848) box27660_8_gram2 box27660_8_gram3
private theorem box27660_8_gram1_checked : box27660_8_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram1_run box27660_8_gram1_left_eq box27660_8_gram1_right_eq box27660_8_gram2_checked box27660_8_gram3_checked

private theorem box27660_8_gram18_run : box27660_8_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_8_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_8_gram0_right

private def box27660_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram0_right 0 0 3 4 (129366020148848) false).map Grid.toRows)
private def box27660_8_gram18_left : Option (Grid 12) := box27660_8_gram18_leftRows.map Grid.ofRows
private theorem box27660_8_gram18_left_eq : splitChild? row27660Orientation.signs box27660_8_gram0_right 0 0 3 4 (129366020148848) false = box27660_8_gram18_left := by decide +kernel

private def box27660_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram0_right 0 0 3 4 (129366020148848) true).map Grid.toRows)
private def box27660_8_gram18_right : Option (Grid 12) := box27660_8_gram18_rightRows.map Grid.ofRows
private theorem box27660_8_gram18_right_eq : splitChild? row27660Orientation.signs box27660_8_gram0_right 0 0 3 4 (129366020148848) true = box27660_8_gram18_right := by decide +kernel

private def box27660_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram18_left.bind (run row27660Orientation.signs 12 0xb17571b4b184b193b983b183b543b3848490408191438043))).map Grid.toRows)
private def box27660_8_gram19_run0 : Option (Grid 12) := box27660_8_gram19_run0Rows.map Grid.ofRows
private theorem box27660_8_gram19_run0_eq : (box27660_8_gram18_left.bind (run row27660Orientation.signs 12 0xb17571b4b184b193b983b183b543b3848490408191438043)) = box27660_8_gram19_run0 := by decide +kernel

private theorem box27660_8_gram19_run : box27660_8_gram18_left.bind (run row27660Orientation.signs 12 0xb17571b4b184b193b983b183b543b3848490408191438043) = box27660_8_gram19_run0 :=
  box27660_8_gram19_run0_eq

def box27660_8_gram19 : Tree 12 := .close 12 0xb17571b4b184b193b983b183b543b3848490408191438043
private theorem box27660_8_gram19_checked : box27660_8_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram19_run (by decide +kernel)

private theorem box27660_8_gram20_run : box27660_8_gram18_right.bind (run row27660Orientation.signs 0 0x0) = box27660_8_gram18_right :=
  run_from_zero row27660Orientation.signs 0 box27660_8_gram18_right

private def box27660_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram18_right 0 0 1 7 (-68451477373796) false).map Grid.toRows)
private def box27660_8_gram20_left : Option (Grid 12) := box27660_8_gram20_leftRows.map Grid.ofRows
private theorem box27660_8_gram20_left_eq : splitChild? row27660Orientation.signs box27660_8_gram18_right 0 0 1 7 (-68451477373796) false = box27660_8_gram20_left := by decide +kernel

private def box27660_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram18_right 0 0 1 7 (-68451477373796) true).map Grid.toRows)
private def box27660_8_gram20_right : Option (Grid 12) := box27660_8_gram20_rightRows.map Grid.ofRows
private theorem box27660_8_gram20_right_eq : splitChild? row27660Orientation.signs box27660_8_gram18_right 0 0 1 7 (-68451477373796) true = box27660_8_gram20_right := by decide +kernel

private theorem box27660_8_gram21_run : box27660_8_gram20_left.bind (run row27660Orientation.signs 0 0x0) = box27660_8_gram20_left :=
  run_from_zero row27660Orientation.signs 0 box27660_8_gram20_left

private def box27660_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram20_left 0 0 3 4 (168239413224878) false).map Grid.toRows)
private def box27660_8_gram21_left : Option (Grid 12) := box27660_8_gram21_leftRows.map Grid.ofRows
private theorem box27660_8_gram21_left_eq : splitChild? row27660Orientation.signs box27660_8_gram20_left 0 0 3 4 (168239413224878) false = box27660_8_gram21_left := by decide +kernel

private def box27660_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram20_left 0 0 3 4 (168239413224878) true).map Grid.toRows)
private def box27660_8_gram21_right : Option (Grid 12) := box27660_8_gram21_rightRows.map Grid.ofRows
private theorem box27660_8_gram21_right_eq : splitChild? row27660Orientation.signs box27660_8_gram20_left 0 0 3 4 (168239413224878) true = box27660_8_gram21_right := by decide +kernel

private def box27660_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram21_left.bind (run row27660Orientation.signs 6 0x819391408493914380434031))).map Grid.toRows)
private def box27660_8_gram22_run0 : Option (Grid 12) := box27660_8_gram22_run0Rows.map Grid.ofRows
private theorem box27660_8_gram22_run0_eq : (box27660_8_gram21_left.bind (run row27660Orientation.signs 6 0x819391408493914380434031)) = box27660_8_gram22_run0 := by decide +kernel

private theorem box27660_8_gram22_run : box27660_8_gram21_left.bind (run row27660Orientation.signs 6 0x819391408493914380434031) = box27660_8_gram22_run0 :=
  box27660_8_gram22_run0_eq

private def box27660_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram22_run0 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27660_8_gram22_left : Option (Grid 12) := box27660_8_gram22_leftRows.map Grid.ofRows
private theorem box27660_8_gram22_left_eq : splitChild? row27660Orientation.signs box27660_8_gram22_run0 0 0 1 7 (-91561698861648) false = box27660_8_gram22_left := by decide +kernel

private def box27660_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram22_run0 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27660_8_gram22_right : Option (Grid 12) := box27660_8_gram22_rightRows.map Grid.ofRows
private theorem box27660_8_gram22_right_eq : splitChild? row27660Orientation.signs box27660_8_gram22_run0 0 0 1 7 (-91561698861648) true = box27660_8_gram22_right := by decide +kernel

private def box27660_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram22_left.bind (run row27660Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27660_8_gram23_run0 : Option (Grid 12) := box27660_8_gram23_run0Rows.map Grid.ofRows
private theorem box27660_8_gram23_run0_eq : (box27660_8_gram22_left.bind (run row27660Orientation.signs 1 0xb175)) = box27660_8_gram23_run0 := by decide +kernel

private theorem box27660_8_gram23_run : box27660_8_gram22_left.bind (run row27660Orientation.signs 1 0xb175) = box27660_8_gram23_run0 :=
  box27660_8_gram23_run0_eq

private def box27660_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram23_run0 0 0 3 4 (148802716686863) false).map Grid.toRows)
private def box27660_8_gram23_left : Option (Grid 12) := box27660_8_gram23_leftRows.map Grid.ofRows
private theorem box27660_8_gram23_left_eq : splitChild? row27660Orientation.signs box27660_8_gram23_run0 0 0 3 4 (148802716686863) false = box27660_8_gram23_left := by decide +kernel

private def box27660_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram23_run0 0 0 3 4 (148802716686863) true).map Grid.toRows)
private def box27660_8_gram23_right : Option (Grid 12) := box27660_8_gram23_rightRows.map Grid.ofRows
private theorem box27660_8_gram23_right_eq : splitChild? row27660Orientation.signs box27660_8_gram23_run0 0 0 3 4 (148802716686863) true = box27660_8_gram23_right := by decide +kernel

private def box27660_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram23_left.bind (run row27660Orientation.signs 6 0x31b8b384b184849381939143))).map Grid.toRows)
private def box27660_8_gram24_run0 : Option (Grid 12) := box27660_8_gram24_run0Rows.map Grid.ofRows
private theorem box27660_8_gram24_run0_eq : (box27660_8_gram23_left.bind (run row27660Orientation.signs 6 0x31b8b384b184849381939143)) = box27660_8_gram24_run0 := by decide +kernel

private theorem box27660_8_gram24_run : box27660_8_gram23_left.bind (run row27660Orientation.signs 6 0x31b8b384b184849381939143) = box27660_8_gram24_run0 :=
  box27660_8_gram24_run0_eq

def box27660_8_gram24 : Tree 12 := .close 6 0x31b8b384b184849381939143
private theorem box27660_8_gram24_checked : box27660_8_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram24_run (by decide +kernel)

private def box27660_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram23_right.bind (run row27660Orientation.signs 15 0x80b4b094b983b0738043b381b398b984b184849381939143734170414031))).map Grid.toRows)
private def box27660_8_gram25_run0 : Option (Grid 12) := box27660_8_gram25_run0Rows.map Grid.ofRows
private theorem box27660_8_gram25_run0_eq : (box27660_8_gram23_right.bind (run row27660Orientation.signs 15 0x80b4b094b983b0738043b381b398b984b184849381939143734170414031)) = box27660_8_gram25_run0 := by decide +kernel

private theorem box27660_8_gram25_run : box27660_8_gram23_right.bind (run row27660Orientation.signs 15 0x80b4b094b983b0738043b381b398b984b184849381939143734170414031) = box27660_8_gram25_run0 :=
  box27660_8_gram25_run0_eq

def box27660_8_gram25 : Tree 12 := .close 15 0x80b4b094b983b0738043b381b398b984b184849381939143734170414031
private theorem box27660_8_gram25_checked : box27660_8_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram25_run (by decide +kernel)

def box27660_8_gram23 : Tree 12 := .split 1 0xb175 3 4 (148802716686863) box27660_8_gram24 box27660_8_gram25
private theorem box27660_8_gram23_checked : box27660_8_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram23_run box27660_8_gram23_left_eq box27660_8_gram23_right_eq box27660_8_gram24_checked box27660_8_gram25_checked

private def box27660_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram22_right.bind (run row27660Orientation.signs 13 0xb14343b1b341b130b398b084b983b381b0717031b184b1747341))).map Grid.toRows)
private def box27660_8_gram26_run0 : Option (Grid 12) := box27660_8_gram26_run0Rows.map Grid.ofRows
private theorem box27660_8_gram26_run0_eq : (box27660_8_gram22_right.bind (run row27660Orientation.signs 13 0xb14343b1b341b130b398b084b983b381b0717031b184b1747341)) = box27660_8_gram26_run0 := by decide +kernel

private theorem box27660_8_gram26_run : box27660_8_gram22_right.bind (run row27660Orientation.signs 13 0xb14343b1b341b130b398b084b983b381b0717031b184b1747341) = box27660_8_gram26_run0 :=
  box27660_8_gram26_run0_eq

def box27660_8_gram26 : Tree 12 := .close 13 0xb14343b1b341b130b398b084b983b381b0717031b184b1747341
private theorem box27660_8_gram26_checked : box27660_8_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram26_run (by decide +kernel)

def box27660_8_gram22 : Tree 12 := .split 6 0x819391408493914380434031 1 7 (-91561698861648) box27660_8_gram23 box27660_8_gram26
private theorem box27660_8_gram22_checked : box27660_8_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram22_run box27660_8_gram22_left_eq box27660_8_gram22_right_eq box27660_8_gram23_checked box27660_8_gram26_checked

private def box27660_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram21_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_8_gram27_run0 : Option (Grid 12) := box27660_8_gram27_run0Rows.map Grid.ofRows
private theorem box27660_8_gram27_run0_eq : (box27660_8_gram21_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_8_gram27_run0 := by decide +kernel

private theorem box27660_8_gram27_run : box27660_8_gram21_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_8_gram27_run0 :=
  box27660_8_gram27_run0_eq

private def box27660_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram27_run0 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27660_8_gram27_left : Option (Grid 12) := box27660_8_gram27_leftRows.map Grid.ofRows
private theorem box27660_8_gram27_left_eq : splitChild? row27660Orientation.signs box27660_8_gram27_run0 0 0 1 7 (-91561698861648) false = box27660_8_gram27_left := by decide +kernel

private def box27660_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram27_run0 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27660_8_gram27_right : Option (Grid 12) := box27660_8_gram27_rightRows.map Grid.ofRows
private theorem box27660_8_gram27_right_eq : splitChild? row27660Orientation.signs box27660_8_gram27_run0 0 0 1 7 (-91561698861648) true = box27660_8_gram27_right := by decide +kernel

private def box27660_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram27_left.bind (run row27660Orientation.signs 5 0x5341b175b07454717041))).map Grid.toRows)
private def box27660_8_gram28_run0 : Option (Grid 12) := box27660_8_gram28_run0Rows.map Grid.ofRows
private theorem box27660_8_gram28_run0_eq : (box27660_8_gram27_left.bind (run row27660Orientation.signs 5 0x5341b175b07454717041)) = box27660_8_gram28_run0 := by decide +kernel

private theorem box27660_8_gram28_run : box27660_8_gram27_left.bind (run row27660Orientation.signs 5 0x5341b175b07454717041) = box27660_8_gram28_run0 :=
  box27660_8_gram28_run0_eq

private def box27660_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram28_run0 0 0 3 4 (187676109762893) false).map Grid.toRows)
private def box27660_8_gram28_left : Option (Grid 12) := box27660_8_gram28_leftRows.map Grid.ofRows
private theorem box27660_8_gram28_left_eq : splitChild? row27660Orientation.signs box27660_8_gram28_run0 0 0 3 4 (187676109762893) false = box27660_8_gram28_left := by decide +kernel

private def box27660_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram28_run0 0 0 3 4 (187676109762893) true).map Grid.toRows)
private def box27660_8_gram28_right : Option (Grid 12) := box27660_8_gram28_rightRows.map Grid.ofRows
private theorem box27660_8_gram28_right_eq : splitChild? row27660Orientation.signs box27660_8_gram28_run0 0 0 3 4 (187676109762893) true = box27660_8_gram28_right := by decide +kernel

private def box27660_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram28_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b07187418041b184819391408493914370414031))).map Grid.toRows)
private def box27660_8_gram29_run0 : Option (Grid 12) := box27660_8_gram29_run0Rows.map Grid.ofRows
private theorem box27660_8_gram29_run0_eq : (box27660_8_gram28_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b07187418041b184819391408493914370414031)) = box27660_8_gram29_run0 := by decide +kernel

private theorem box27660_8_gram29_run : box27660_8_gram28_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b07187418041b184819391408493914370414031) = box27660_8_gram29_run0 :=
  box27660_8_gram29_run0_eq

def box27660_8_gram29 : Tree 12 := .close 13 0x80b780b4b084b07187418041b184819391408493914370414031
private theorem box27660_8_gram29_checked : box27660_8_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram29_run (by decide +kernel)

private def box27660_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram28_right.bind (run row27660Orientation.signs 18 0x9054958354818541954085b78193908387418041b5409184b05484938193914350414031))).map Grid.toRows)
private def box27660_8_gram30_run0 : Option (Grid 12) := box27660_8_gram30_run0Rows.map Grid.ofRows
private theorem box27660_8_gram30_run0_eq : (box27660_8_gram28_right.bind (run row27660Orientation.signs 18 0x9054958354818541954085b78193908387418041b5409184b05484938193914350414031)) = box27660_8_gram30_run0 := by decide +kernel

private theorem box27660_8_gram30_run : box27660_8_gram28_right.bind (run row27660Orientation.signs 18 0x9054958354818541954085b78193908387418041b5409184b05484938193914350414031) = box27660_8_gram30_run0 :=
  box27660_8_gram30_run0_eq

def box27660_8_gram30 : Tree 12 := .close 18 0x9054958354818541954085b78193908387418041b5409184b05484938193914350414031
private theorem box27660_8_gram30_checked : box27660_8_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram30_run (by decide +kernel)

def box27660_8_gram28 : Tree 12 := .split 5 0x5341b175b07454717041 3 4 (187676109762893) box27660_8_gram29 box27660_8_gram30
private theorem box27660_8_gram28_checked : box27660_8_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram28_run box27660_8_gram28_left_eq box27660_8_gram28_right_eq box27660_8_gram29_checked box27660_8_gram30_checked

private def box27660_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram27_right.bind (run row27660Orientation.signs 4 0x7031b17454717341))).map Grid.toRows)
private def box27660_8_gram31_run0 : Option (Grid 12) := box27660_8_gram31_run0Rows.map Grid.ofRows
private theorem box27660_8_gram31_run0_eq : (box27660_8_gram27_right.bind (run row27660Orientation.signs 4 0x7031b17454717341)) = box27660_8_gram31_run0 := by decide +kernel

private theorem box27660_8_gram31_run : box27660_8_gram27_right.bind (run row27660Orientation.signs 4 0x7031b17454717341) = box27660_8_gram31_run0 :=
  box27660_8_gram31_run0_eq

private def box27660_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram31_run0 0 0 3 4 (187676109762893) false).map Grid.toRows)
private def box27660_8_gram31_left : Option (Grid 12) := box27660_8_gram31_leftRows.map Grid.ofRows
private theorem box27660_8_gram31_left_eq : splitChild? row27660Orientation.signs box27660_8_gram31_run0 0 0 3 4 (187676109762893) false = box27660_8_gram31_left := by decide +kernel

private def box27660_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram31_run0 0 0 3 4 (187676109762893) true).map Grid.toRows)
private def box27660_8_gram31_right : Option (Grid 12) := box27660_8_gram31_rightRows.map Grid.ofRows
private theorem box27660_8_gram31_right_eq : splitChild? row27660Orientation.signs box27660_8_gram31_run0 0 0 3 4 (187676109762893) true = box27660_8_gram31_right := by decide +kernel

private def box27660_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram31_left.bind (run row27660Orientation.signs 12 0x80b7b084874180b4b084b074849381939143804370414031))).map Grid.toRows)
private def box27660_8_gram32_run0 : Option (Grid 12) := box27660_8_gram32_run0Rows.map Grid.ofRows
private theorem box27660_8_gram32_run0_eq : (box27660_8_gram31_left.bind (run row27660Orientation.signs 12 0x80b7b084874180b4b084b074849381939143804370414031)) = box27660_8_gram32_run0 := by decide +kernel

private theorem box27660_8_gram32_run : box27660_8_gram31_left.bind (run row27660Orientation.signs 12 0x80b7b084874180b4b084b074849381939143804370414031) = box27660_8_gram32_run0 :=
  box27660_8_gram32_run0_eq

def box27660_8_gram32 : Tree 12 := .close 12 0x80b7b084874180b4b084b074849381939143804370414031
private theorem box27660_8_gram32_checked : box27660_8_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram32_run (by decide +kernel)

private def box27660_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram31_right.bind (run row27660Orientation.signs 32 0x21b3b193b273b173b372b231b2702130732070b8b39880b780b4b184b084819380437032b091b981b381874180413250b984b1849184b07484938193914373415341704150414031))).map Grid.toRows)
private def box27660_8_gram33_run0 : Option (Grid 12) := box27660_8_gram33_run0Rows.map Grid.ofRows
private theorem box27660_8_gram33_run0_eq : (box27660_8_gram31_right.bind (run row27660Orientation.signs 32 0x21b3b193b273b173b372b231b2702130732070b8b39880b780b4b184b084819380437032b091b981b381874180413250b984b1849184b07484938193914373415341704150414031)) = box27660_8_gram33_run0 := by decide +kernel

private def box27660_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram33_run0.bind (run row27660Orientation.signs 4 0x21b3b193b273b173))).map Grid.toRows)
private def box27660_8_gram33_run32 : Option (Grid 12) := box27660_8_gram33_run32Rows.map Grid.ofRows
private theorem box27660_8_gram33_run32_eq : (box27660_8_gram33_run0.bind (run row27660Orientation.signs 4 0x21b3b193b273b173)) = box27660_8_gram33_run32 := by decide +kernel

private theorem box27660_8_gram33_run : box27660_8_gram31_right.bind (run row27660Orientation.signs 36 0x21b3b193b273b173b372b231b2702130732070b8b39880b780b4b184b084819380437032b091b981b381874180413250b984b1849184b07484938193914373415341704150414031) = box27660_8_gram33_run32 :=
  run_from_eq row27660Orientation.signs 32 4 0x21b3b193b273b173b372b231b2702130732070b8b39880b780b4b184b084819380437032b091b981b381874180413250b984b1849184b07484938193914373415341704150414031 box27660_8_gram33_run0_eq (box27660_8_gram33_run32_eq)

def box27660_8_gram33 : Tree 12 := .close 36 0x21b3b193b273b173b372b231b2702130732070b8b39880b780b4b184b084819380437032b091b981b381874180413250b984b1849184b07484938193914373415341704150414031
private theorem box27660_8_gram33_checked : box27660_8_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram33_run (by decide +kernel)

def box27660_8_gram31 : Tree 12 := .split 4 0x7031b17454717341 3 4 (187676109762893) box27660_8_gram32 box27660_8_gram33
private theorem box27660_8_gram31_checked : box27660_8_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram31_run box27660_8_gram31_left_eq box27660_8_gram31_right_eq box27660_8_gram32_checked box27660_8_gram33_checked

def box27660_8_gram27 : Tree 12 := .split 3 0x918484934031 1 7 (-91561698861648) box27660_8_gram28 box27660_8_gram31
private theorem box27660_8_gram27_checked : box27660_8_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram27_run box27660_8_gram27_left_eq box27660_8_gram27_right_eq box27660_8_gram28_checked box27660_8_gram31_checked

def box27660_8_gram21 : Tree 12 := .split 0 0x0 3 4 (168239413224878) box27660_8_gram22 box27660_8_gram27
private theorem box27660_8_gram21_checked : box27660_8_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27660_8_gram21_run box27660_8_gram21_left_eq box27660_8_gram21_right_eq box27660_8_gram22_checked box27660_8_gram27_checked

private def box27660_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram20_right.bind (run row27660Orientation.signs 24 0xb39850717031b1547154b983b5a25471b2717341b3987154b9835471b3987154b983b3815471b184b174715454717351))).map Grid.toRows)
private def box27660_8_gram34_run0 : Option (Grid 12) := box27660_8_gram34_run0Rows.map Grid.ofRows
private theorem box27660_8_gram34_run0_eq : (box27660_8_gram20_right.bind (run row27660Orientation.signs 24 0xb39850717031b1547154b983b5a25471b2717341b3987154b9835471b3987154b983b3815471b184b174715454717351)) = box27660_8_gram34_run0 := by decide +kernel

private theorem box27660_8_gram34_run : box27660_8_gram20_right.bind (run row27660Orientation.signs 24 0xb39850717031b1547154b983b5a25471b2717341b3987154b9835471b3987154b983b3815471b184b174715454717351) = box27660_8_gram34_run0 :=
  box27660_8_gram34_run0_eq

private def box27660_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram34_run0 0 0 3 4 (168239413224878) false).map Grid.toRows)
private def box27660_8_gram34_left : Option (Grid 12) := box27660_8_gram34_leftRows.map Grid.ofRows
private theorem box27660_8_gram34_left_eq : splitChild? row27660Orientation.signs box27660_8_gram34_run0 0 0 3 4 (168239413224878) false = box27660_8_gram34_left := by decide +kernel

private def box27660_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_8_gram34_run0 0 0 3 4 (168239413224878) true).map Grid.toRows)
private def box27660_8_gram34_right : Option (Grid 12) := box27660_8_gram34_rightRows.map Grid.ofRows
private theorem box27660_8_gram34_right_eq : splitChild? row27660Orientation.signs box27660_8_gram34_run0 0 0 3 4 (168239413224878) true = box27660_8_gram34_right := by decide +kernel

private def box27660_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram34_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848493b0738043b0718741734170414031))).map Grid.toRows)
private def box27660_8_gram35_run0 : Option (Grid 12) := box27660_8_gram35_run0Rows.map Grid.ofRows
private theorem box27660_8_gram35_run0_eq : (box27660_8_gram34_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848493b0738043b0718741734170414031)) = box27660_8_gram35_run0 := by decide +kernel

private theorem box27660_8_gram35_run : box27660_8_gram34_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848493b0738043b0718741734170414031) = box27660_8_gram35_run0 :=
  box27660_8_gram35_run0_eq

def box27660_8_gram35 : Tree 12 := .close 11 0x80b780b4b0848493b0738043b0718741734170414031
private theorem box27660_8_gram35_checked : box27660_8_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27660_8_gram35_run (by decide +kernel)

private def box27660_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_8_gram34_right.bind (run row27660Orientation.signs 31 0x73b8b375b593b983b571874173419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540))).map Grid.toRows)
private def box27660_8_gram36_run0 : Option (Grid 12) := box27660_8_gram36_run0Rows.map Grid.ofRows
private theorem box27660_8_gram36_run0_eq : (box27660_8_gram34_right.bind (run row27660Orientation.signs 31 0x73b8b375b593b983b571874173419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540)) = box27660_8_gram36_run0 := by decide +kernel

private theorem box27660_8_gram36_run : box27660_8_gram34_right.bind (run row27660Orientation.signs 31 0x73b8b375b593b983b571874173419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540) = box27660_8_gram36_run0 :=
  box27660_8_gram36_run0_eq

def box27660_8_gram36 : Tree 12 := .close 31 0x73b8b375b593b983b571874173419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540
private theorem box27660_8_gram36_checked : box27660_8_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27660_8_gram36_run (by decide +kernel)

def box27660_8_gram34 : Tree 12 := .split 24 0xb39850717031b1547154b983b5a25471b2717341b3987154b9835471b3987154b983b3815471b184b174715454717351 3 4 (168239413224878) box27660_8_gram35 box27660_8_gram36
private theorem box27660_8_gram34_checked : box27660_8_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram34_run box27660_8_gram34_left_eq box27660_8_gram34_right_eq box27660_8_gram35_checked box27660_8_gram36_checked

def box27660_8_gram20 : Tree 12 := .split 0 0x0 1 7 (-68451477373796) box27660_8_gram21 box27660_8_gram34
private theorem box27660_8_gram20_checked : box27660_8_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram20_run box27660_8_gram20_left_eq box27660_8_gram20_right_eq box27660_8_gram21_checked box27660_8_gram34_checked

def box27660_8_gram18 : Tree 12 := .split 0 0x0 3 4 (129366020148848) box27660_8_gram19 box27660_8_gram20
private theorem box27660_8_gram18_checked : box27660_8_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_8_gram18_run box27660_8_gram18_left_eq box27660_8_gram18_right_eq box27660_8_gram19_checked box27660_8_gram20_checked

def box27660_8_gram0 : Tree 12 := .split 4 0xb398b5a285315021 1 7 (-114671920349500) box27660_8_gram1 box27660_8_gram18
private theorem box27660_8_gram0_checked : box27660_8_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_8_start = true :=
  Tree.checkToFrom_split_eq box27660_8_gram0_run box27660_8_gram0_left_eq box27660_8_gram0_right_eq box27660_8_gram1_checked box27660_8_gram18_checked

def box27660_8 : CoherenceTree 12 := .box box27660_8_gram0

theorem box27660_8_checked : box27660_8.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27660_8_gram0)
    box27660_8_start_eq box27660_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
