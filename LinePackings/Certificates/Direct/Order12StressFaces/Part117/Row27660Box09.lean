module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27660_9_start : Option (Grid 12) := box27660_9_startRows.map Grid.ofRows
private theorem box27660_9_start_eq : (some (angleStart row27660Pattern row27660Cuts (207112806300908, 207482242207841))) = box27660_9_start := by decide +kernel

private def box27660_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531))).map Grid.toRows)
private def box27660_9_gram0_run0 : Option (Grid 12) := box27660_9_gram0_run0Rows.map Grid.ofRows
private theorem box27660_9_gram0_run0_eq : (box27660_9_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531)) = box27660_9_gram0_run0 := by decide +kernel

private theorem box27660_9_gram0_run : box27660_9_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531) = box27660_9_gram0_run0 :=
  box27660_9_gram0_run0_eq

private def box27660_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram0_run0 0 0 1 7 (-115399824534878) false).map Grid.toRows)
private def box27660_9_gram0_left : Option (Grid 12) := box27660_9_gram0_leftRows.map Grid.ofRows
private theorem box27660_9_gram0_left_eq : splitChild? row27660Orientation.signs box27660_9_gram0_run0 0 0 1 7 (-115399824534878) false = box27660_9_gram0_left := by decide +kernel

private def box27660_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram0_run0 0 0 1 7 (-115399824534878) true).map Grid.toRows)
private def box27660_9_gram0_right : Option (Grid 12) := box27660_9_gram0_rightRows.map Grid.ofRows
private theorem box27660_9_gram0_right_eq : splitChild? row27660Orientation.signs box27660_9_gram0_run0 0 0 1 7 (-115399824534878) true = box27660_9_gram0_right := by decide +kernel

private def box27660_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_9_gram1_run0 : Option (Grid 12) := box27660_9_gram1_run0Rows.map Grid.ofRows
private theorem box27660_9_gram1_run0_eq : (box27660_9_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_9_gram1_run0 := by decide +kernel

private theorem box27660_9_gram1_run : box27660_9_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_9_gram1_run0 :=
  box27660_9_gram1_run0_eq

private def box27660_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram1_run0 0 0 3 4 (130003205782059) false).map Grid.toRows)
private def box27660_9_gram1_left : Option (Grid 12) := box27660_9_gram1_leftRows.map Grid.ofRows
private theorem box27660_9_gram1_left_eq : splitChild? row27660Orientation.signs box27660_9_gram1_run0 0 0 3 4 (130003205782059) false = box27660_9_gram1_left := by decide +kernel

private def box27660_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram1_run0 0 0 3 4 (130003205782059) true).map Grid.toRows)
private def box27660_9_gram1_right : Option (Grid 12) := box27660_9_gram1_rightRows.map Grid.ofRows
private theorem box27660_9_gram1_right_eq : splitChild? row27660Orientation.signs box27660_9_gram1_run0 0 0 3 4 (130003205782059) true = box27660_9_gram1_right := by decide +kernel

private def box27660_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram1_left.bind (run row27660Orientation.signs 23 0xb120b175b084b083b253b5433210b384849021808230321082b74381408187418490215071948193914380435043))).map Grid.toRows)
private def box27660_9_gram2_run0 : Option (Grid 12) := box27660_9_gram2_run0Rows.map Grid.ofRows
private theorem box27660_9_gram2_run0_eq : (box27660_9_gram1_left.bind (run row27660Orientation.signs 23 0xb120b175b084b083b253b5433210b384849021808230321082b74381408187418490215071948193914380435043)) = box27660_9_gram2_run0 := by decide +kernel

private theorem box27660_9_gram2_run : box27660_9_gram1_left.bind (run row27660Orientation.signs 23 0xb120b175b084b083b253b5433210b384849021808230321082b74381408187418490215071948193914380435043) = box27660_9_gram2_run0 :=
  box27660_9_gram2_run0_eq

def box27660_9_gram2 : Tree 12 := .close 23 0xb120b175b084b083b253b5433210b384849021808230321082b74381408187418490215071948193914380435043
private theorem box27660_9_gram2_checked : box27660_9_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram2_run (by decide +kernel)

private theorem box27660_9_gram3_run : box27660_9_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_9_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_9_gram1_right

private def box27660_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram1_right 0 0 1 7 (-161441033371360) false).map Grid.toRows)
private def box27660_9_gram3_left : Option (Grid 12) := box27660_9_gram3_leftRows.map Grid.ofRows
private theorem box27660_9_gram3_left_eq : splitChild? row27660Orientation.signs box27660_9_gram1_right 0 0 1 7 (-161441033371360) false = box27660_9_gram3_left := by decide +kernel

private def box27660_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram1_right 0 0 1 7 (-161441033371360) true).map Grid.toRows)
private def box27660_9_gram3_right : Option (Grid 12) := box27660_9_gram3_rightRows.map Grid.ofRows
private theorem box27660_9_gram3_right_eq : splitChild? row27660Orientation.signs box27660_9_gram1_right 0 0 1 7 (-161441033371360) true = box27660_9_gram3_right := by decide +kernel

private def box27660_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram3_left.bind (run row27660Orientation.signs 10 0x5021b071b1a5b5a2b2544251a175217554718741))).map Grid.toRows)
private def box27660_9_gram4_run0 : Option (Grid 12) := box27660_9_gram4_run0Rows.map Grid.ofRows
private theorem box27660_9_gram4_run0_eq : (box27660_9_gram3_left.bind (run row27660Orientation.signs 10 0x5021b071b1a5b5a2b2544251a175217554718741)) = box27660_9_gram4_run0 := by decide +kernel

private theorem box27660_9_gram4_run : box27660_9_gram3_left.bind (run row27660Orientation.signs 10 0x5021b071b1a5b5a2b2544251a175217554718741) = box27660_9_gram4_run0 :=
  box27660_9_gram4_run0_eq

private def box27660_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram4_run0 0 0 3 4 (168742723994950) false).map Grid.toRows)
private def box27660_9_gram4_left : Option (Grid 12) := box27660_9_gram4_leftRows.map Grid.ofRows
private theorem box27660_9_gram4_left_eq : splitChild? row27660Orientation.signs box27660_9_gram4_run0 0 0 3 4 (168742723994950) false = box27660_9_gram4_left := by decide +kernel

private def box27660_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram4_run0 0 0 3 4 (168742723994950) true).map Grid.toRows)
private def box27660_9_gram4_right : Option (Grid 12) := box27660_9_gram4_rightRows.map Grid.ofRows
private theorem box27660_9_gram4_right_eq : splitChild? row27660Orientation.signs box27660_9_gram4_run0 0 0 3 4 (168742723994950) true = box27660_9_gram4_right := by decide +kernel

private def box27660_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram4_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b0548043b072704140315430))).map Grid.toRows)
private def box27660_9_gram5_run0 : Option (Grid 12) := box27660_9_gram5_run0Rows.map Grid.ofRows
private theorem box27660_9_gram5_run0_eq : (box27660_9_gram4_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b0548043b072704140315430)) = box27660_9_gram5_run0 := by decide +kernel

private theorem box27660_9_gram5_run : box27660_9_gram4_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b0548043b072704140315430) = box27660_9_gram5_run0 :=
  box27660_9_gram5_run0_eq

def box27660_9_gram5 : Tree 12 := .close 9 0x80b780b4b084b0548043b072704140315430
private theorem box27660_9_gram5_checked : box27660_9_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram5_run (by decide +kernel)

private def box27660_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram4_right.bind (run row27660Orientation.signs 1 0x8493))).map Grid.toRows)
private def box27660_9_gram6_run0 : Option (Grid 12) := box27660_9_gram6_run0Rows.map Grid.ofRows
private theorem box27660_9_gram6_run0_eq : (box27660_9_gram4_right.bind (run row27660Orientation.signs 1 0x8493)) = box27660_9_gram6_run0 := by decide +kernel

private theorem box27660_9_gram6_run : box27660_9_gram4_right.bind (run row27660Orientation.signs 1 0x8493) = box27660_9_gram6_run0 :=
  box27660_9_gram6_run0_eq

private def box27660_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram6_run0 0 0 1 7 (-183027668390516) false).map Grid.toRows)
private def box27660_9_gram6_left : Option (Grid 12) := box27660_9_gram6_leftRows.map Grid.ofRows
private theorem box27660_9_gram6_left_eq : splitChild? row27660Orientation.signs box27660_9_gram6_run0 0 0 1 7 (-183027668390516) false = box27660_9_gram6_left := by decide +kernel

private def box27660_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram6_run0 0 0 1 7 (-183027668390516) true).map Grid.toRows)
private def box27660_9_gram6_right : Option (Grid 12) := box27660_9_gram6_rightRows.map Grid.ofRows
private theorem box27660_9_gram6_right_eq : splitChild? row27660Orientation.signs box27660_9_gram6_run0 0 0 1 7 (-183027668390516) true = box27660_9_gram6_right := by decide +kernel

private def box27660_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram6_left.bind (run row27660Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27660_9_gram7_run0 : Option (Grid 12) := box27660_9_gram7_run0Rows.map Grid.ofRows
private theorem box27660_9_gram7_run0_eq : (box27660_9_gram6_left.bind (run row27660Orientation.signs 1 0x7210)) = box27660_9_gram7_run0 := by decide +kernel

private theorem box27660_9_gram7_run : box27660_9_gram6_left.bind (run row27660Orientation.signs 1 0x7210) = box27660_9_gram7_run0 :=
  box27660_9_gram7_run0_eq

def box27660_9_gram7 : Tree 12 := .close 1 0x7210
private theorem box27660_9_gram7_checked : box27660_9_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram7_run (by decide +kernel)

private def box27660_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram6_right.bind (run row27660Orientation.signs 17 0x73b8b375b584b5425481b27185b7b175b542425142313210b2548793547187417341))).map Grid.toRows)
private def box27660_9_gram8_run0 : Option (Grid 12) := box27660_9_gram8_run0Rows.map Grid.ofRows
private theorem box27660_9_gram8_run0_eq : (box27660_9_gram6_right.bind (run row27660Orientation.signs 17 0x73b8b375b584b5425481b27185b7b175b542425142313210b2548793547187417341)) = box27660_9_gram8_run0 := by decide +kernel

private theorem box27660_9_gram8_run : box27660_9_gram6_right.bind (run row27660Orientation.signs 17 0x73b8b375b584b5425481b27185b7b175b542425142313210b2548793547187417341) = box27660_9_gram8_run0 :=
  box27660_9_gram8_run0_eq

def box27660_9_gram8 : Tree 12 := .close 17 0x73b8b375b584b5425481b27185b7b175b542425142313210b2548793547187417341
private theorem box27660_9_gram8_checked : box27660_9_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram8_run (by decide +kernel)

def box27660_9_gram6 : Tree 12 := .split 1 0x8493 1 7 (-183027668390516) box27660_9_gram7 box27660_9_gram8
private theorem box27660_9_gram6_checked : box27660_9_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram6_run box27660_9_gram6_left_eq box27660_9_gram6_right_eq box27660_9_gram7_checked box27660_9_gram8_checked

def box27660_9_gram4 : Tree 12 := .split 10 0x5021b071b1a5b5a2b2544251a175217554718741 3 4 (168742723994950) box27660_9_gram5 box27660_9_gram6
private theorem box27660_9_gram4_checked : box27660_9_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram4_run box27660_9_gram4_left_eq box27660_9_gram4_right_eq box27660_9_gram5_checked box27660_9_gram6_checked

private def box27660_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram3_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_9_gram9_run0 : Option (Grid 12) := box27660_9_gram9_run0Rows.map Grid.ofRows
private theorem box27660_9_gram9_run0_eq : (box27660_9_gram3_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_9_gram9_run0 := by decide +kernel

private theorem box27660_9_gram9_run : box27660_9_gram3_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_9_gram9_run0 :=
  box27660_9_gram9_run0_eq

private def box27660_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram9_run0 0 0 3 4 (168742723994950) false).map Grid.toRows)
private def box27660_9_gram9_left : Option (Grid 12) := box27660_9_gram9_leftRows.map Grid.ofRows
private theorem box27660_9_gram9_left_eq : splitChild? row27660Orientation.signs box27660_9_gram9_run0 0 0 3 4 (168742723994950) false = box27660_9_gram9_left := by decide +kernel

private def box27660_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram9_run0 0 0 3 4 (168742723994950) true).map Grid.toRows)
private def box27660_9_gram9_right : Option (Grid 12) := box27660_9_gram9_rightRows.map Grid.ofRows
private theorem box27660_9_gram9_right_eq : splitChild? row27660Orientation.signs box27660_9_gram9_run0 0 0 3 4 (168742723994950) true = box27660_9_gram9_right := by decide +kernel

private def box27660_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram9_left.bind (run row27660Orientation.signs 9 0x5021215081939140b0748493914380434031))).map Grid.toRows)
private def box27660_9_gram10_run0 : Option (Grid 12) := box27660_9_gram10_run0Rows.map Grid.ofRows
private theorem box27660_9_gram10_run0_eq : (box27660_9_gram9_left.bind (run row27660Orientation.signs 9 0x5021215081939140b0748493914380434031)) = box27660_9_gram10_run0 := by decide +kernel

private theorem box27660_9_gram10_run : box27660_9_gram9_left.bind (run row27660Orientation.signs 9 0x5021215081939140b0748493914380434031) = box27660_9_gram10_run0 :=
  box27660_9_gram10_run0_eq

private def box27660_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram10_run0 0 0 1 7 (-138420428953119) false).map Grid.toRows)
private def box27660_9_gram10_left : Option (Grid 12) := box27660_9_gram10_leftRows.map Grid.ofRows
private theorem box27660_9_gram10_left_eq : splitChild? row27660Orientation.signs box27660_9_gram10_run0 0 0 1 7 (-138420428953119) false = box27660_9_gram10_left := by decide +kernel

private def box27660_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram10_run0 0 0 1 7 (-138420428953119) true).map Grid.toRows)
private def box27660_9_gram10_right : Option (Grid 12) := box27660_9_gram10_rightRows.map Grid.ofRows
private theorem box27660_9_gram10_right_eq : splitChild? row27660Orientation.signs box27660_9_gram10_run0 0 0 1 7 (-138420428953119) true = box27660_9_gram10_right := by decide +kernel

private def box27660_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041))).map Grid.toRows)
private def box27660_9_gram11_run0 : Option (Grid 12) := box27660_9_gram11_run0Rows.map Grid.ofRows
private theorem box27660_9_gram11_run0_eq : (box27660_9_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041)) = box27660_9_gram11_run0 := by decide +kernel

private theorem box27660_9_gram11_run : box27660_9_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041) = box27660_9_gram11_run0 :=
  box27660_9_gram11_run0_eq

def box27660_9_gram11 : Tree 12 := .close 8 0x80b7b084b054b0735471874173417041
private theorem box27660_9_gram11_checked : box27660_9_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram11_run (by decide +kernel)

private def box27660_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram10_right.bind (run row27660Orientation.signs 15 0x54939583957373b885b7b35485415341b5409540b0735471874173417041))).map Grid.toRows)
private def box27660_9_gram12_run0 : Option (Grid 12) := box27660_9_gram12_run0Rows.map Grid.ofRows
private theorem box27660_9_gram12_run0_eq : (box27660_9_gram10_right.bind (run row27660Orientation.signs 15 0x54939583957373b885b7b35485415341b5409540b0735471874173417041)) = box27660_9_gram12_run0 := by decide +kernel

private theorem box27660_9_gram12_run : box27660_9_gram10_right.bind (run row27660Orientation.signs 15 0x54939583957373b885b7b35485415341b5409540b0735471874173417041) = box27660_9_gram12_run0 :=
  box27660_9_gram12_run0_eq

def box27660_9_gram12 : Tree 12 := .close 15 0x54939583957373b885b7b35485415341b5409540b0735471874173417041
private theorem box27660_9_gram12_checked : box27660_9_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram12_run (by decide +kernel)

def box27660_9_gram10 : Tree 12 := .split 9 0x5021215081939140b0748493914380434031 1 7 (-138420428953119) box27660_9_gram11 box27660_9_gram12
private theorem box27660_9_gram10_checked : box27660_9_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram10_run box27660_9_gram10_left_eq box27660_9_gram10_right_eq box27660_9_gram11_checked box27660_9_gram12_checked

private def box27660_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram9_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_9_gram13_run0 : Option (Grid 12) := box27660_9_gram13_run0Rows.map Grid.ofRows
private theorem box27660_9_gram13_run0_eq : (box27660_9_gram9_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_9_gram13_run0 := by decide +kernel

private theorem box27660_9_gram13_run : box27660_9_gram9_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_9_gram13_run0 :=
  box27660_9_gram13_run0_eq

private def box27660_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram13_run0 0 0 1 7 (-138420428953119) false).map Grid.toRows)
private def box27660_9_gram13_left : Option (Grid 12) := box27660_9_gram13_leftRows.map Grid.ofRows
private theorem box27660_9_gram13_left_eq : splitChild? row27660Orientation.signs box27660_9_gram13_run0 0 0 1 7 (-138420428953119) false = box27660_9_gram13_left := by decide +kernel

private def box27660_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram13_run0 0 0 1 7 (-138420428953119) true).map Grid.toRows)
private def box27660_9_gram13_right : Option (Grid 12) := box27660_9_gram13_rightRows.map Grid.ofRows
private theorem box27660_9_gram13_right_eq : splitChild? row27660Orientation.signs box27660_9_gram13_run0 0 0 1 7 (-138420428953119) true = box27660_9_gram13_right := by decide +kernel

private def box27660_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram13_left.bind (run row27660Orientation.signs 24 0xb398b983b398b983b398b983b39885b7b354b983b5a29540b354b2544251854153415021427521758793547187417341))).map Grid.toRows)
private def box27660_9_gram14_run0 : Option (Grid 12) := box27660_9_gram14_run0Rows.map Grid.ofRows
private theorem box27660_9_gram14_run0_eq : (box27660_9_gram13_left.bind (run row27660Orientation.signs 24 0xb398b983b398b983b398b983b39885b7b354b983b5a29540b354b2544251854153415021427521758793547187417341)) = box27660_9_gram14_run0 := by decide +kernel

private theorem box27660_9_gram14_run : box27660_9_gram13_left.bind (run row27660Orientation.signs 24 0xb398b983b398b983b398b983b39885b7b354b983b5a29540b354b2544251854153415021427521758793547187417341) = box27660_9_gram14_run0 :=
  box27660_9_gram14_run0_eq

private def box27660_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram14_run0 0 0 3 4 (188112483101395) false).map Grid.toRows)
private def box27660_9_gram14_left : Option (Grid 12) := box27660_9_gram14_leftRows.map Grid.ofRows
private theorem box27660_9_gram14_left_eq : splitChild? row27660Orientation.signs box27660_9_gram14_run0 0 0 3 4 (188112483101395) false = box27660_9_gram14_left := by decide +kernel

private def box27660_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram14_run0 0 0 3 4 (188112483101395) true).map Grid.toRows)
private def box27660_9_gram14_right : Option (Grid 12) := box27660_9_gram14_rightRows.map Grid.ofRows
private theorem box27660_9_gram14_right_eq : splitChild? row27660Orientation.signs box27660_9_gram14_run0 0 0 3 4 (188112483101395) true = box27660_9_gram14_right := by decide +kernel

private def box27660_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram14_left.bind (run row27660Orientation.signs 14 0x80b4b084b0548054849354939583b073804373415341704150414031))).map Grid.toRows)
private def box27660_9_gram15_run0 : Option (Grid 12) := box27660_9_gram15_run0Rows.map Grid.ofRows
private theorem box27660_9_gram15_run0_eq : (box27660_9_gram14_left.bind (run row27660Orientation.signs 14 0x80b4b084b0548054849354939583b073804373415341704150414031)) = box27660_9_gram15_run0 := by decide +kernel

private theorem box27660_9_gram15_run : box27660_9_gram14_left.bind (run row27660Orientation.signs 14 0x80b4b084b0548054849354939583b073804373415341704150414031) = box27660_9_gram15_run0 :=
  box27660_9_gram15_run0_eq

def box27660_9_gram15 : Tree 12 := .close 14 0x80b4b084b0548054849354939583b073804373415341704150414031
private theorem box27660_9_gram15_checked : box27660_9_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram15_run (by decide +kernel)

private def box27660_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram14_right.bind (run row27660Orientation.signs 10 0x85b4b584b574548185b787938493819391437341))).map Grid.toRows)
private def box27660_9_gram16_run0 : Option (Grid 12) := box27660_9_gram16_run0Rows.map Grid.ofRows
private theorem box27660_9_gram16_run0_eq : (box27660_9_gram14_right.bind (run row27660Orientation.signs 10 0x85b4b584b574548185b787938493819391437341)) = box27660_9_gram16_run0 := by decide +kernel

private theorem box27660_9_gram16_run : box27660_9_gram14_right.bind (run row27660Orientation.signs 10 0x85b4b584b574548185b787938493819391437341) = box27660_9_gram16_run0 :=
  box27660_9_gram16_run0_eq

def box27660_9_gram16 : Tree 12 := .close 10 0x85b4b584b574548185b787938493819391437341
private theorem box27660_9_gram16_checked : box27660_9_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram16_run (by decide +kernel)

def box27660_9_gram14 : Tree 12 := .split 24 0xb398b983b398b983b398b983b39885b7b354b983b5a29540b354b2544251854153415021427521758793547187417341 3 4 (188112483101395) box27660_9_gram15 box27660_9_gram16
private theorem box27660_9_gram14_checked : box27660_9_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram14_run box27660_9_gram14_left_eq box27660_9_gram14_right_eq box27660_9_gram15_checked box27660_9_gram16_checked

private def box27660_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram13_right.bind (run row27660Orientation.signs 3 0x534154718741))).map Grid.toRows)
private def box27660_9_gram17_run0 : Option (Grid 12) := box27660_9_gram17_run0Rows.map Grid.ofRows
private theorem box27660_9_gram17_run0_eq : (box27660_9_gram13_right.bind (run row27660Orientation.signs 3 0x534154718741)) = box27660_9_gram17_run0 := by decide +kernel

private theorem box27660_9_gram17_run : box27660_9_gram13_right.bind (run row27660Orientation.signs 3 0x534154718741) = box27660_9_gram17_run0 :=
  box27660_9_gram17_run0_eq

private def box27660_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram17_run0 0 0 3 4 (188112483101395) false).map Grid.toRows)
private def box27660_9_gram17_left : Option (Grid 12) := box27660_9_gram17_leftRows.map Grid.ofRows
private theorem box27660_9_gram17_left_eq : splitChild? row27660Orientation.signs box27660_9_gram17_run0 0 0 3 4 (188112483101395) false = box27660_9_gram17_left := by decide +kernel

private def box27660_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram17_run0 0 0 3 4 (188112483101395) true).map Grid.toRows)
private def box27660_9_gram17_right : Option (Grid 12) := box27660_9_gram17_rightRows.map Grid.ofRows
private theorem box27660_9_gram17_right_eq : splitChild? row27660Orientation.signs box27660_9_gram17_run0 0 0 3 4 (188112483101395) true = box27660_9_gram17_right := by decide +kernel

private def box27660_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram17_left.bind (run row27660Orientation.signs 10 0x73b8b375874173b8b37584938193914373415341))).map Grid.toRows)
private def box27660_9_gram18_run0 : Option (Grid 12) := box27660_9_gram18_run0Rows.map Grid.ofRows
private theorem box27660_9_gram18_run0_eq : (box27660_9_gram17_left.bind (run row27660Orientation.signs 10 0x73b8b375874173b8b37584938193914373415341)) = box27660_9_gram18_run0 := by decide +kernel

private theorem box27660_9_gram18_run : box27660_9_gram17_left.bind (run row27660Orientation.signs 10 0x73b8b375874173b8b37584938193914373415341) = box27660_9_gram18_run0 :=
  box27660_9_gram18_run0_eq

def box27660_9_gram18 : Tree 12 := .close 10 0x73b8b375874173b8b37584938193914373415341
private theorem box27660_9_gram18_checked : box27660_9_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram18_run (by decide +kernel)

private def box27660_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram17_right.bind (run row27660Orientation.signs 14 0x859495838541954085b7908387418041819391848493914350414031))).map Grid.toRows)
private def box27660_9_gram19_run0 : Option (Grid 12) := box27660_9_gram19_run0Rows.map Grid.ofRows
private theorem box27660_9_gram19_run0_eq : (box27660_9_gram17_right.bind (run row27660Orientation.signs 14 0x859495838541954085b7908387418041819391848493914350414031)) = box27660_9_gram19_run0 := by decide +kernel

private theorem box27660_9_gram19_run : box27660_9_gram17_right.bind (run row27660Orientation.signs 14 0x859495838541954085b7908387418041819391848493914350414031) = box27660_9_gram19_run0 :=
  box27660_9_gram19_run0_eq

def box27660_9_gram19 : Tree 12 := .close 14 0x859495838541954085b7908387418041819391848493914350414031
private theorem box27660_9_gram19_checked : box27660_9_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram19_run (by decide +kernel)

def box27660_9_gram17 : Tree 12 := .split 3 0x534154718741 3 4 (188112483101395) box27660_9_gram18 box27660_9_gram19
private theorem box27660_9_gram17_checked : box27660_9_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram17_run box27660_9_gram17_left_eq box27660_9_gram17_right_eq box27660_9_gram18_checked box27660_9_gram19_checked

def box27660_9_gram13 : Tree 12 := .split 2 0x91848493 1 7 (-138420428953119) box27660_9_gram14 box27660_9_gram17
private theorem box27660_9_gram13_checked : box27660_9_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram13_run box27660_9_gram13_left_eq box27660_9_gram13_right_eq box27660_9_gram14_checked box27660_9_gram17_checked

def box27660_9_gram9 : Tree 12 := .split 2 0x95415471 3 4 (168742723994950) box27660_9_gram10 box27660_9_gram13
private theorem box27660_9_gram9_checked : box27660_9_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram9_run box27660_9_gram9_left_eq box27660_9_gram9_right_eq box27660_9_gram10_checked box27660_9_gram13_checked

def box27660_9_gram3 : Tree 12 := .split 0 0x0 1 7 (-161441033371360) box27660_9_gram4 box27660_9_gram9
private theorem box27660_9_gram3_checked : box27660_9_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram3_run box27660_9_gram3_left_eq box27660_9_gram3_right_eq box27660_9_gram4_checked box27660_9_gram9_checked

def box27660_9_gram1 : Tree 12 := .split 1 0x9174 3 4 (130003205782059) box27660_9_gram2 box27660_9_gram3
private theorem box27660_9_gram1_checked : box27660_9_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram1_run box27660_9_gram1_left_eq box27660_9_gram1_right_eq box27660_9_gram2_checked box27660_9_gram3_checked

private theorem box27660_9_gram20_run : box27660_9_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_9_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_9_gram0_right

private def box27660_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram0_right 0 0 3 4 (130003205782059) false).map Grid.toRows)
private def box27660_9_gram20_left : Option (Grid 12) := box27660_9_gram20_leftRows.map Grid.ofRows
private theorem box27660_9_gram20_left_eq : splitChild? row27660Orientation.signs box27660_9_gram0_right 0 0 3 4 (130003205782059) false = box27660_9_gram20_left := by decide +kernel

private def box27660_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram0_right 0 0 3 4 (130003205782059) true).map Grid.toRows)
private def box27660_9_gram20_right : Option (Grid 12) := box27660_9_gram20_rightRows.map Grid.ofRows
private theorem box27660_9_gram20_right_eq : splitChild? row27660Orientation.signs box27660_9_gram0_right 0 0 3 4 (130003205782059) true = box27660_9_gram20_right := by decide +kernel

private def box27660_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram20_left.bind (run row27660Orientation.signs 12 0xb17571b4b184b193b983b183b543b3848490408191438043))).map Grid.toRows)
private def box27660_9_gram21_run0 : Option (Grid 12) := box27660_9_gram21_run0Rows.map Grid.ofRows
private theorem box27660_9_gram21_run0_eq : (box27660_9_gram20_left.bind (run row27660Orientation.signs 12 0xb17571b4b184b193b983b183b543b3848490408191438043)) = box27660_9_gram21_run0 := by decide +kernel

private theorem box27660_9_gram21_run : box27660_9_gram20_left.bind (run row27660Orientation.signs 12 0xb17571b4b184b193b983b183b543b3848490408191438043) = box27660_9_gram21_run0 :=
  box27660_9_gram21_run0_eq

def box27660_9_gram21 : Tree 12 := .close 12 0xb17571b4b184b193b983b183b543b3848490408191438043
private theorem box27660_9_gram21_checked : box27660_9_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram21_run (by decide +kernel)

private theorem box27660_9_gram22_run : box27660_9_gram20_right.bind (run row27660Orientation.signs 0 0x0) = box27660_9_gram20_right :=
  run_from_zero row27660Orientation.signs 0 box27660_9_gram20_right

private def box27660_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram20_right 0 0 1 7 (-69358615698396) false).map Grid.toRows)
private def box27660_9_gram22_left : Option (Grid 12) := box27660_9_gram22_leftRows.map Grid.ofRows
private theorem box27660_9_gram22_left_eq : splitChild? row27660Orientation.signs box27660_9_gram20_right 0 0 1 7 (-69358615698396) false = box27660_9_gram22_left := by decide +kernel

private def box27660_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram20_right 0 0 1 7 (-69358615698396) true).map Grid.toRows)
private def box27660_9_gram22_right : Option (Grid 12) := box27660_9_gram22_rightRows.map Grid.ofRows
private theorem box27660_9_gram22_right_eq : splitChild? row27660Orientation.signs box27660_9_gram20_right 0 0 1 7 (-69358615698396) true = box27660_9_gram22_right := by decide +kernel

private theorem box27660_9_gram23_run : box27660_9_gram22_left.bind (run row27660Orientation.signs 0 0x0) = box27660_9_gram22_left :=
  run_from_zero row27660Orientation.signs 0 box27660_9_gram22_left

private def box27660_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram22_left 0 0 3 4 (168742723994950) false).map Grid.toRows)
private def box27660_9_gram23_left : Option (Grid 12) := box27660_9_gram23_leftRows.map Grid.ofRows
private theorem box27660_9_gram23_left_eq : splitChild? row27660Orientation.signs box27660_9_gram22_left 0 0 3 4 (168742723994950) false = box27660_9_gram23_left := by decide +kernel

private def box27660_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram22_left 0 0 3 4 (168742723994950) true).map Grid.toRows)
private def box27660_9_gram23_right : Option (Grid 12) := box27660_9_gram23_rightRows.map Grid.ofRows
private theorem box27660_9_gram23_right_eq : splitChild? row27660Orientation.signs box27660_9_gram22_left 0 0 3 4 (168742723994950) true = box27660_9_gram23_right := by decide +kernel

private def box27660_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram23_left.bind (run row27660Orientation.signs 5 0x81939140849391434031))).map Grid.toRows)
private def box27660_9_gram24_run0 : Option (Grid 12) := box27660_9_gram24_run0Rows.map Grid.ofRows
private theorem box27660_9_gram24_run0_eq : (box27660_9_gram23_left.bind (run row27660Orientation.signs 5 0x81939140849391434031)) = box27660_9_gram24_run0 := by decide +kernel

private theorem box27660_9_gram24_run : box27660_9_gram23_left.bind (run row27660Orientation.signs 5 0x81939140849391434031) = box27660_9_gram24_run0 :=
  box27660_9_gram24_run0_eq

private def box27660_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram24_run0 0 0 1 7 (-92379220116637) false).map Grid.toRows)
private def box27660_9_gram24_left : Option (Grid 12) := box27660_9_gram24_leftRows.map Grid.ofRows
private theorem box27660_9_gram24_left_eq : splitChild? row27660Orientation.signs box27660_9_gram24_run0 0 0 1 7 (-92379220116637) false = box27660_9_gram24_left := by decide +kernel

private def box27660_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram24_run0 0 0 1 7 (-92379220116637) true).map Grid.toRows)
private def box27660_9_gram24_right : Option (Grid 12) := box27660_9_gram24_rightRows.map Grid.ofRows
private theorem box27660_9_gram24_right_eq : splitChild? row27660Orientation.signs box27660_9_gram24_run0 0 0 1 7 (-92379220116637) true = box27660_9_gram24_right := by decide +kernel

private def box27660_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram24_left.bind (run row27660Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27660_9_gram25_run0 : Option (Grid 12) := box27660_9_gram25_run0Rows.map Grid.ofRows
private theorem box27660_9_gram25_run0_eq : (box27660_9_gram24_left.bind (run row27660Orientation.signs 1 0xb175)) = box27660_9_gram25_run0 := by decide +kernel

private theorem box27660_9_gram25_run : box27660_9_gram24_left.bind (run row27660Orientation.signs 1 0xb175) = box27660_9_gram25_run0 :=
  box27660_9_gram25_run0_eq

private def box27660_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram25_run0 0 0 3 4 (149372964888504) false).map Grid.toRows)
private def box27660_9_gram25_left : Option (Grid 12) := box27660_9_gram25_leftRows.map Grid.ofRows
private theorem box27660_9_gram25_left_eq : splitChild? row27660Orientation.signs box27660_9_gram25_run0 0 0 3 4 (149372964888504) false = box27660_9_gram25_left := by decide +kernel

private def box27660_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram25_run0 0 0 3 4 (149372964888504) true).map Grid.toRows)
private def box27660_9_gram25_right : Option (Grid 12) := box27660_9_gram25_rightRows.map Grid.ofRows
private theorem box27660_9_gram25_right_eq : splitChild? row27660Orientation.signs box27660_9_gram25_run0 0 0 3 4 (149372964888504) true = box27660_9_gram25_right := by decide +kernel

private def box27660_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram25_left.bind (run row27660Orientation.signs 14 0xb043b091b981b381b071b398b984b18484938193b073914373417041))).map Grid.toRows)
private def box27660_9_gram26_run0 : Option (Grid 12) := box27660_9_gram26_run0Rows.map Grid.ofRows
private theorem box27660_9_gram26_run0_eq : (box27660_9_gram25_left.bind (run row27660Orientation.signs 14 0xb043b091b981b381b071b398b984b18484938193b073914373417041)) = box27660_9_gram26_run0 := by decide +kernel

private theorem box27660_9_gram26_run : box27660_9_gram25_left.bind (run row27660Orientation.signs 14 0xb043b091b981b381b071b398b984b18484938193b073914373417041) = box27660_9_gram26_run0 :=
  box27660_9_gram26_run0_eq

def box27660_9_gram26 : Tree 12 := .close 14 0xb043b091b981b381b071b398b984b18484938193b073914373417041
private theorem box27660_9_gram26_checked : box27660_9_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram26_run (by decide +kernel)

private def box27660_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram25_right.bind (run row27660Orientation.signs 14 0x80b4b073b381b0718041b398b984b184849381939143734170414031))).map Grid.toRows)
private def box27660_9_gram27_run0 : Option (Grid 12) := box27660_9_gram27_run0Rows.map Grid.ofRows
private theorem box27660_9_gram27_run0_eq : (box27660_9_gram25_right.bind (run row27660Orientation.signs 14 0x80b4b073b381b0718041b398b984b184849381939143734170414031)) = box27660_9_gram27_run0 := by decide +kernel

private theorem box27660_9_gram27_run : box27660_9_gram25_right.bind (run row27660Orientation.signs 14 0x80b4b073b381b0718041b398b984b184849381939143734170414031) = box27660_9_gram27_run0 :=
  box27660_9_gram27_run0_eq

def box27660_9_gram27 : Tree 12 := .close 14 0x80b4b073b381b0718041b398b984b184849381939143734170414031
private theorem box27660_9_gram27_checked : box27660_9_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram27_run (by decide +kernel)

def box27660_9_gram25 : Tree 12 := .split 1 0xb175 3 4 (149372964888504) box27660_9_gram26 box27660_9_gram27
private theorem box27660_9_gram25_checked : box27660_9_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram25_run box27660_9_gram25_left_eq box27660_9_gram25_right_eq box27660_9_gram26_checked box27660_9_gram27_checked

private def box27660_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram24_right.bind (run row27660Orientation.signs 7 0xb193b183b398b983b381b184b174))).map Grid.toRows)
private def box27660_9_gram28_run0 : Option (Grid 12) := box27660_9_gram28_run0Rows.map Grid.ofRows
private theorem box27660_9_gram28_run0_eq : (box27660_9_gram24_right.bind (run row27660Orientation.signs 7 0xb193b183b398b983b381b184b174)) = box27660_9_gram28_run0 := by decide +kernel

private theorem box27660_9_gram28_run : box27660_9_gram24_right.bind (run row27660Orientation.signs 7 0xb193b183b398b983b381b184b174) = box27660_9_gram28_run0 :=
  box27660_9_gram28_run0_eq

def box27660_9_gram28 : Tree 12 := .close 7 0xb193b183b398b983b381b184b174
private theorem box27660_9_gram28_checked : box27660_9_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram28_run (by decide +kernel)

def box27660_9_gram24 : Tree 12 := .split 5 0x81939140849391434031 1 7 (-92379220116637) box27660_9_gram25 box27660_9_gram28
private theorem box27660_9_gram24_checked : box27660_9_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram24_run box27660_9_gram24_left_eq box27660_9_gram24_right_eq box27660_9_gram25_checked box27660_9_gram28_checked

private def box27660_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram23_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_9_gram29_run0 : Option (Grid 12) := box27660_9_gram29_run0Rows.map Grid.ofRows
private theorem box27660_9_gram29_run0_eq : (box27660_9_gram23_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_9_gram29_run0 := by decide +kernel

private theorem box27660_9_gram29_run : box27660_9_gram23_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_9_gram29_run0 :=
  box27660_9_gram29_run0_eq

private def box27660_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram29_run0 0 0 1 7 (-92379220116637) false).map Grid.toRows)
private def box27660_9_gram29_left : Option (Grid 12) := box27660_9_gram29_leftRows.map Grid.ofRows
private theorem box27660_9_gram29_left_eq : splitChild? row27660Orientation.signs box27660_9_gram29_run0 0 0 1 7 (-92379220116637) false = box27660_9_gram29_left := by decide +kernel

private def box27660_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram29_run0 0 0 1 7 (-92379220116637) true).map Grid.toRows)
private def box27660_9_gram29_right : Option (Grid 12) := box27660_9_gram29_rightRows.map Grid.ofRows
private theorem box27660_9_gram29_right_eq : splitChild? row27660Orientation.signs box27660_9_gram29_run0 0 0 1 7 (-92379220116637) true = box27660_9_gram29_right := by decide +kernel

private def box27660_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram29_left.bind (run row27660Orientation.signs 2 0xb1755471))).map Grid.toRows)
private def box27660_9_gram30_run0 : Option (Grid 12) := box27660_9_gram30_run0Rows.map Grid.ofRows
private theorem box27660_9_gram30_run0_eq : (box27660_9_gram29_left.bind (run row27660Orientation.signs 2 0xb1755471)) = box27660_9_gram30_run0 := by decide +kernel

private theorem box27660_9_gram30_run : box27660_9_gram29_left.bind (run row27660Orientation.signs 2 0xb1755471) = box27660_9_gram30_run0 :=
  box27660_9_gram30_run0_eq

private def box27660_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram30_run0 0 0 3 4 (188112483101395) false).map Grid.toRows)
private def box27660_9_gram30_left : Option (Grid 12) := box27660_9_gram30_leftRows.map Grid.ofRows
private theorem box27660_9_gram30_left_eq : splitChild? row27660Orientation.signs box27660_9_gram30_run0 0 0 3 4 (188112483101395) false = box27660_9_gram30_left := by decide +kernel

private def box27660_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram30_run0 0 0 3 4 (188112483101395) true).map Grid.toRows)
private def box27660_9_gram30_right : Option (Grid 12) := box27660_9_gram30_rightRows.map Grid.ofRows
private theorem box27660_9_gram30_right_eq : splitChild? row27660Orientation.signs box27660_9_gram30_run0 0 0 3 4 (188112483101395) true = box27660_9_gram30_right := by decide +kernel

private def box27660_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram30_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b07187418041b184819391408493914370414031))).map Grid.toRows)
private def box27660_9_gram31_run0 : Option (Grid 12) := box27660_9_gram31_run0Rows.map Grid.ofRows
private theorem box27660_9_gram31_run0_eq : (box27660_9_gram30_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b07187418041b184819391408493914370414031)) = box27660_9_gram31_run0 := by decide +kernel

private theorem box27660_9_gram31_run : box27660_9_gram30_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b07187418041b184819391408493914370414031) = box27660_9_gram31_run0 :=
  box27660_9_gram31_run0_eq

def box27660_9_gram31 : Tree 12 := .close 13 0x80b780b4b084b07187418041b184819391408493914370414031
private theorem box27660_9_gram31_checked : box27660_9_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram31_run (by decide +kernel)

private def box27660_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram30_right.bind (run row27660Orientation.signs 10 0x85b7b5a2b27187418541b1848193918484939143))).map Grid.toRows)
private def box27660_9_gram32_run0 : Option (Grid 12) := box27660_9_gram32_run0Rows.map Grid.ofRows
private theorem box27660_9_gram32_run0_eq : (box27660_9_gram30_right.bind (run row27660Orientation.signs 10 0x85b7b5a2b27187418541b1848193918484939143)) = box27660_9_gram32_run0 := by decide +kernel

private theorem box27660_9_gram32_run : box27660_9_gram30_right.bind (run row27660Orientation.signs 10 0x85b7b5a2b27187418541b1848193918484939143) = box27660_9_gram32_run0 :=
  box27660_9_gram32_run0_eq

def box27660_9_gram32 : Tree 12 := .close 10 0x85b7b5a2b27187418541b1848193918484939143
private theorem box27660_9_gram32_checked : box27660_9_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram32_run (by decide +kernel)

def box27660_9_gram30 : Tree 12 := .split 2 0xb1755471 3 4 (188112483101395) box27660_9_gram31 box27660_9_gram32
private theorem box27660_9_gram30_checked : box27660_9_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram30_run box27660_9_gram30_left_eq box27660_9_gram30_right_eq box27660_9_gram31_checked box27660_9_gram32_checked

private def box27660_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram29_right.bind (run row27660Orientation.signs 5 0x7031b174547187417341))).map Grid.toRows)
private def box27660_9_gram33_run0 : Option (Grid 12) := box27660_9_gram33_run0Rows.map Grid.ofRows
private theorem box27660_9_gram33_run0_eq : (box27660_9_gram29_right.bind (run row27660Orientation.signs 5 0x7031b174547187417341)) = box27660_9_gram33_run0 := by decide +kernel

private theorem box27660_9_gram33_run : box27660_9_gram29_right.bind (run row27660Orientation.signs 5 0x7031b174547187417341) = box27660_9_gram33_run0 :=
  box27660_9_gram33_run0_eq

private def box27660_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram33_run0 0 0 3 4 (188112483101395) false).map Grid.toRows)
private def box27660_9_gram33_left : Option (Grid 12) := box27660_9_gram33_leftRows.map Grid.ofRows
private theorem box27660_9_gram33_left_eq : splitChild? row27660Orientation.signs box27660_9_gram33_run0 0 0 3 4 (188112483101395) false = box27660_9_gram33_left := by decide +kernel

private def box27660_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram33_run0 0 0 3 4 (188112483101395) true).map Grid.toRows)
private def box27660_9_gram33_right : Option (Grid 12) := box27660_9_gram33_rightRows.map Grid.ofRows
private theorem box27660_9_gram33_right_eq : splitChild? row27660Orientation.signs box27660_9_gram33_run0 0 0 3 4 (188112483101395) true = box27660_9_gram33_right := by decide +kernel

private def box27660_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram33_left.bind (run row27660Orientation.signs 13 0x80b7b084874170b880b780b4b084b07484938043804170414031))).map Grid.toRows)
private def box27660_9_gram34_run0 : Option (Grid 12) := box27660_9_gram34_run0Rows.map Grid.ofRows
private theorem box27660_9_gram34_run0_eq : (box27660_9_gram33_left.bind (run row27660Orientation.signs 13 0x80b7b084874170b880b780b4b084b07484938043804170414031)) = box27660_9_gram34_run0 := by decide +kernel

private theorem box27660_9_gram34_run : box27660_9_gram33_left.bind (run row27660Orientation.signs 13 0x80b7b084874170b880b780b4b084b07484938043804170414031) = box27660_9_gram34_run0 :=
  box27660_9_gram34_run0_eq

def box27660_9_gram34 : Tree 12 := .close 13 0x80b7b084874170b880b780b4b084b07484938043804170414031
private theorem box27660_9_gram34_checked : box27660_9_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram34_run (by decide +kernel)

private def box27660_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram33_right.bind (run row27660Orientation.signs 28 0x21b882b7b2738741b231b1902130b398b084829381939253b091b98132509540b984b1849184b07484938193914353418041704150414031))).map Grid.toRows)
private def box27660_9_gram35_run0 : Option (Grid 12) := box27660_9_gram35_run0Rows.map Grid.ofRows
private theorem box27660_9_gram35_run0_eq : (box27660_9_gram33_right.bind (run row27660Orientation.signs 28 0x21b882b7b2738741b231b1902130b398b084829381939253b091b98132509540b984b1849184b07484938193914353418041704150414031)) = box27660_9_gram35_run0 := by decide +kernel

private theorem box27660_9_gram35_run : box27660_9_gram33_right.bind (run row27660Orientation.signs 28 0x21b882b7b2738741b231b1902130b398b084829381939253b091b98132509540b984b1849184b07484938193914353418041704150414031) = box27660_9_gram35_run0 :=
  box27660_9_gram35_run0_eq

def box27660_9_gram35 : Tree 12 := .close 28 0x21b882b7b2738741b231b1902130b398b084829381939253b091b98132509540b984b1849184b07484938193914353418041704150414031
private theorem box27660_9_gram35_checked : box27660_9_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram35_run (by decide +kernel)

def box27660_9_gram33 : Tree 12 := .split 5 0x7031b174547187417341 3 4 (188112483101395) box27660_9_gram34 box27660_9_gram35
private theorem box27660_9_gram33_checked : box27660_9_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram33_run box27660_9_gram33_left_eq box27660_9_gram33_right_eq box27660_9_gram34_checked box27660_9_gram35_checked

def box27660_9_gram29 : Tree 12 := .split 2 0x91848493 1 7 (-92379220116637) box27660_9_gram30 box27660_9_gram33
private theorem box27660_9_gram29_checked : box27660_9_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram29_run box27660_9_gram29_left_eq box27660_9_gram29_right_eq box27660_9_gram30_checked box27660_9_gram33_checked

def box27660_9_gram23 : Tree 12 := .split 0 0x0 3 4 (168742723994950) box27660_9_gram24 box27660_9_gram29
private theorem box27660_9_gram23_checked : box27660_9_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27660_9_gram23_run box27660_9_gram23_left_eq box27660_9_gram23_right_eq box27660_9_gram24_checked box27660_9_gram29_checked

private def box27660_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram22_right.bind (run row27660Orientation.signs 32 0xb398b1547154b983b5a2b3815471b27150717031b398b1547154b983b5a2b3815471b271b398b1547154b983b3815471b398b1547154b983b5a25471b271715454717154b38154717341b1849574b174715454717351))).map Grid.toRows)
private def box27660_9_gram36_run0 : Option (Grid 12) := box27660_9_gram36_run0Rows.map Grid.ofRows
private theorem box27660_9_gram36_run0_eq : (box27660_9_gram22_right.bind (run row27660Orientation.signs 32 0xb398b1547154b983b5a2b3815471b27150717031b398b1547154b983b5a2b3815471b271b398b1547154b983b3815471b398b1547154b983b5a25471b271715454717154b38154717341b1849574b174715454717351)) = box27660_9_gram36_run0 := by decide +kernel

private def box27660_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram36_run0.bind (run row27660Orientation.signs 11 0xb398b1547154b983b5a2b3815471b27150717031b398))).map Grid.toRows)
private def box27660_9_gram36_run32 : Option (Grid 12) := box27660_9_gram36_run32Rows.map Grid.ofRows
private theorem box27660_9_gram36_run32_eq : (box27660_9_gram36_run0.bind (run row27660Orientation.signs 11 0xb398b1547154b983b5a2b3815471b27150717031b398)) = box27660_9_gram36_run32 := by decide +kernel

private theorem box27660_9_gram36_run : box27660_9_gram22_right.bind (run row27660Orientation.signs 43 0xb398b1547154b983b5a2b3815471b27150717031b398b1547154b983b5a2b3815471b271b398b1547154b983b3815471b398b1547154b983b5a25471b271715454717154b38154717341b1849574b174715454717351) = box27660_9_gram36_run32 :=
  run_from_eq row27660Orientation.signs 32 11 0xb398b1547154b983b5a2b3815471b27150717031b398b1547154b983b5a2b3815471b271b398b1547154b983b3815471b398b1547154b983b5a25471b271715454717154b38154717341b1849574b174715454717351 box27660_9_gram36_run0_eq (box27660_9_gram36_run32_eq)

private def box27660_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram36_run32 0 0 3 4 (168742723994950) false).map Grid.toRows)
private def box27660_9_gram36_left : Option (Grid 12) := box27660_9_gram36_leftRows.map Grid.ofRows
private theorem box27660_9_gram36_left_eq : splitChild? row27660Orientation.signs box27660_9_gram36_run32 0 0 3 4 (168742723994950) false = box27660_9_gram36_left := by decide +kernel

private def box27660_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_9_gram36_run32 0 0 3 4 (168742723994950) true).map Grid.toRows)
private def box27660_9_gram36_right : Option (Grid 12) := box27660_9_gram36_rightRows.map Grid.ofRows
private theorem box27660_9_gram36_right_eq : splitChild? row27660Orientation.signs box27660_9_gram36_run32 0 0 3 4 (168742723994950) true = box27660_9_gram36_right := by decide +kernel

private def box27660_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram36_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848493b0738043b0718741734170414031))).map Grid.toRows)
private def box27660_9_gram37_run0 : Option (Grid 12) := box27660_9_gram37_run0Rows.map Grid.ofRows
private theorem box27660_9_gram37_run0_eq : (box27660_9_gram36_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848493b0738043b0718741734170414031)) = box27660_9_gram37_run0 := by decide +kernel

private theorem box27660_9_gram37_run : box27660_9_gram36_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848493b0738043b0718741734170414031) = box27660_9_gram37_run0 :=
  box27660_9_gram37_run0_eq

def box27660_9_gram37 : Tree 12 := .close 11 0x80b780b4b0848493b0738043b0718741734170414031
private theorem box27660_9_gram37_checked : box27660_9_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27660_9_gram37_run (by decide +kernel)

private def box27660_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram36_right.bind (run row27660Orientation.signs 32 0x735173b8539885b7b3757154b5938593b983b571547187419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540))).map Grid.toRows)
private def box27660_9_gram38_run0 : Option (Grid 12) := box27660_9_gram38_run0Rows.map Grid.ofRows
private theorem box27660_9_gram38_run0_eq : (box27660_9_gram36_right.bind (run row27660Orientation.signs 32 0x735173b8539885b7b3757154b5938593b983b571547187419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540)) = box27660_9_gram38_run0 := by decide +kernel

private def box27660_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_9_gram38_run0.bind (run row27660Orientation.signs 4 0x735173b8539885b7))).map Grid.toRows)
private def box27660_9_gram38_run32 : Option (Grid 12) := box27660_9_gram38_run32Rows.map Grid.ofRows
private theorem box27660_9_gram38_run32_eq : (box27660_9_gram38_run0.bind (run row27660Orientation.signs 4 0x735173b8539885b7)) = box27660_9_gram38_run32 := by decide +kernel

private theorem box27660_9_gram38_run : box27660_9_gram36_right.bind (run row27660Orientation.signs 36 0x735173b8539885b7b3757154b5938593b983b571547187419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540) = box27660_9_gram38_run32 :=
  run_from_eq row27660Orientation.signs 32 4 0x735173b8539885b7b3757154b5938593b983b571547187419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540 box27660_9_gram38_run0_eq (box27660_9_gram38_run32_eq)

def box27660_9_gram38 : Tree 12 := .close 36 0x735173b8539885b7b3757154b5938593b983b571547187419540b130b398b375b184b084715484938093b9839053b5a2b381b5715471b271b0717341534180417041504140319540
private theorem box27660_9_gram38_checked : box27660_9_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27660_9_gram38_run (by decide +kernel)

def box27660_9_gram36 : Tree 12 := .split 43 0xb398b1547154b983b5a2b3815471b27150717031b398b1547154b983b5a2b3815471b271b398b1547154b983b3815471b398b1547154b983b5a25471b271715454717154b38154717341b1849574b174715454717351 3 4 (168742723994950) box27660_9_gram37 box27660_9_gram38
private theorem box27660_9_gram36_checked : box27660_9_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram36_run box27660_9_gram36_left_eq box27660_9_gram36_right_eq box27660_9_gram37_checked box27660_9_gram38_checked

def box27660_9_gram22 : Tree 12 := .split 0 0x0 1 7 (-69358615698396) box27660_9_gram23 box27660_9_gram36
private theorem box27660_9_gram22_checked : box27660_9_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram22_run box27660_9_gram22_left_eq box27660_9_gram22_right_eq box27660_9_gram23_checked box27660_9_gram36_checked

def box27660_9_gram20 : Tree 12 := .split 0 0x0 3 4 (130003205782059) box27660_9_gram21 box27660_9_gram22
private theorem box27660_9_gram20_checked : box27660_9_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_9_gram20_run box27660_9_gram20_left_eq box27660_9_gram20_right_eq box27660_9_gram21_checked box27660_9_gram22_checked

def box27660_9_gram0 : Tree 12 := .split 6 0x5021b398b5a2a15243818531 1 7 (-115399824534878) box27660_9_gram1 box27660_9_gram20
private theorem box27660_9_gram0_checked : box27660_9_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_9_start = true :=
  Tree.checkToFrom_split_eq box27660_9_gram0_run box27660_9_gram0_left_eq box27660_9_gram0_right_eq box27660_9_gram1_checked box27660_9_gram20_checked

def box27660_9 : CoherenceTree 12 := .box box27660_9_gram0

theorem box27660_9_checked : box27660_9.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27660_9_gram0)
    box27660_9_start_eq box27660_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
