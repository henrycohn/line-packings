module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27660_10_start : Option (Grid 12) := box27660_10_startRows.map Grid.ofRows
private theorem box27660_10_start_eq : (some (angleStart row27660Pattern row27660Cuts (207482242207841, 207851678114774))) = box27660_10_start := by decide +kernel

private def box27660_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_start.bind (run row27660Orientation.signs 6 0xb398b5a2a152438185315021))).map Grid.toRows)
private def box27660_10_gram0_run0 : Option (Grid 12) := box27660_10_gram0_run0Rows.map Grid.ofRows
private theorem box27660_10_gram0_run0_eq : (box27660_10_start.bind (run row27660Orientation.signs 6 0xb398b5a2a152438185315021)) = box27660_10_gram0_run0 := by decide +kernel

private theorem box27660_10_gram0_run : box27660_10_start.bind (run row27660Orientation.signs 6 0xb398b5a2a152438185315021) = box27660_10_gram0_run0 :=
  box27660_10_gram0_run0_eq

private def box27660_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram0_run0 0 0 1 7 (-116128698489512) false).map Grid.toRows)
private def box27660_10_gram0_left : Option (Grid 12) := box27660_10_gram0_leftRows.map Grid.ofRows
private theorem box27660_10_gram0_left_eq : splitChild? row27660Orientation.signs box27660_10_gram0_run0 0 0 1 7 (-116128698489512) false = box27660_10_gram0_left := by decide +kernel

private def box27660_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram0_run0 0 0 1 7 (-116128698489512) true).map Grid.toRows)
private def box27660_10_gram0_right : Option (Grid 12) := box27660_10_gram0_rightRows.map Grid.ofRows
private theorem box27660_10_gram0_right_eq : splitChild? row27660Orientation.signs box27660_10_gram0_run0 0 0 1 7 (-116128698489512) true = box27660_10_gram0_right := by decide +kernel

private def box27660_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_10_gram1_run0 : Option (Grid 12) := box27660_10_gram1_run0Rows.map Grid.ofRows
private theorem box27660_10_gram1_run0_eq : (box27660_10_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_10_gram1_run0 := by decide +kernel

private theorem box27660_10_gram1_run : box27660_10_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_10_gram1_run0 :=
  box27660_10_gram1_run0_eq

private def box27660_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram1_run0 0 0 3 4 (130641247215582) false).map Grid.toRows)
private def box27660_10_gram1_left : Option (Grid 12) := box27660_10_gram1_leftRows.map Grid.ofRows
private theorem box27660_10_gram1_left_eq : splitChild? row27660Orientation.signs box27660_10_gram1_run0 0 0 3 4 (130641247215582) false = box27660_10_gram1_left := by decide +kernel

private def box27660_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram1_run0 0 0 3 4 (130641247215582) true).map Grid.toRows)
private def box27660_10_gram1_right : Option (Grid 12) := box27660_10_gram1_rightRows.map Grid.ofRows
private theorem box27660_10_gram1_right_eq : splitChild? row27660Orientation.signs box27660_10_gram1_run0 0 0 3 4 (130641247215582) true = box27660_10_gram1_right := by decide +kernel

private def box27660_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram1_left.bind (run row27660Orientation.signs 29 0xb120b175b084b083b253b5433210b384849021808230321082b74081874184902180215082b77194804343814081874184908290819391438043))).map Grid.toRows)
private def box27660_10_gram2_run0 : Option (Grid 12) := box27660_10_gram2_run0Rows.map Grid.ofRows
private theorem box27660_10_gram2_run0_eq : (box27660_10_gram1_left.bind (run row27660Orientation.signs 29 0xb120b175b084b083b253b5433210b384849021808230321082b74081874184902180215082b77194804343814081874184908290819391438043)) = box27660_10_gram2_run0 := by decide +kernel

private theorem box27660_10_gram2_run : box27660_10_gram1_left.bind (run row27660Orientation.signs 29 0xb120b175b084b083b253b5433210b384849021808230321082b74081874184902180215082b77194804343814081874184908290819391438043) = box27660_10_gram2_run0 :=
  box27660_10_gram2_run0_eq

def box27660_10_gram2 : Tree 12 := .close 29 0xb120b175b084b083b253b5433210b384849021808230321082b74081874184902180215082b77194804343814081874184908290819391438043
private theorem box27660_10_gram2_checked : box27660_10_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram2_run (by decide +kernel)

private theorem box27660_10_gram3_run : box27660_10_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_10_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_10_gram1_right

private def box27660_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram1_right 0 0 1 7 (-161990188302143) false).map Grid.toRows)
private def box27660_10_gram3_left : Option (Grid 12) := box27660_10_gram3_leftRows.map Grid.ofRows
private theorem box27660_10_gram3_left_eq : splitChild? row27660Orientation.signs box27660_10_gram1_right 0 0 1 7 (-161990188302143) false = box27660_10_gram3_left := by decide +kernel

private def box27660_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram1_right 0 0 1 7 (-161990188302143) true).map Grid.toRows)
private def box27660_10_gram3_right : Option (Grid 12) := box27660_10_gram3_rightRows.map Grid.ofRows
private theorem box27660_10_gram3_right_eq : splitChild? row27660Orientation.signs box27660_10_gram1_right 0 0 1 7 (-161990188302143) true = box27660_10_gram3_right := by decide +kernel

private def box27660_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram3_left.bind (run row27660Orientation.signs 7 0xb0715021b1a5a175217454718741))).map Grid.toRows)
private def box27660_10_gram4_run0 : Option (Grid 12) := box27660_10_gram4_run0Rows.map Grid.ofRows
private theorem box27660_10_gram4_run0_eq : (box27660_10_gram3_left.bind (run row27660Orientation.signs 7 0xb0715021b1a5a175217454718741)) = box27660_10_gram4_run0 := by decide +kernel

private theorem box27660_10_gram4_run : box27660_10_gram3_left.bind (run row27660Orientation.signs 7 0xb0715021b1a5a175217454718741) = box27660_10_gram4_run0 :=
  box27660_10_gram4_run0_eq

private def box27660_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram4_run0 0 0 3 4 (169246462665178) false).map Grid.toRows)
private def box27660_10_gram4_left : Option (Grid 12) := box27660_10_gram4_leftRows.map Grid.ofRows
private theorem box27660_10_gram4_left_eq : splitChild? row27660Orientation.signs box27660_10_gram4_run0 0 0 3 4 (169246462665178) false = box27660_10_gram4_left := by decide +kernel

private def box27660_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram4_run0 0 0 3 4 (169246462665178) true).map Grid.toRows)
private def box27660_10_gram4_right : Option (Grid 12) := box27660_10_gram4_rightRows.map Grid.ofRows
private theorem box27660_10_gram4_right_eq : splitChild? row27660Orientation.signs box27660_10_gram4_run0 0 0 3 4 (169246462665178) true = box27660_10_gram4_right := by decide +kernel

private def box27660_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram4_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b05484938043b072704140315430))).map Grid.toRows)
private def box27660_10_gram5_run0 : Option (Grid 12) := box27660_10_gram5_run0Rows.map Grid.ofRows
private theorem box27660_10_gram5_run0_eq : (box27660_10_gram4_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b05484938043b072704140315430)) = box27660_10_gram5_run0 := by decide +kernel

private theorem box27660_10_gram5_run : box27660_10_gram4_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b05484938043b072704140315430) = box27660_10_gram5_run0 :=
  box27660_10_gram5_run0_eq

def box27660_10_gram5 : Tree 12 := .close 10 0x80b780b4b084b05484938043b072704140315430
private theorem box27660_10_gram5_checked : box27660_10_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram5_run (by decide +kernel)

private def box27660_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram4_right.bind (run row27660Orientation.signs 7 0x4251429797408493914370414031))).map Grid.toRows)
private def box27660_10_gram6_run0 : Option (Grid 12) := box27660_10_gram6_run0Rows.map Grid.ofRows
private theorem box27660_10_gram6_run0_eq : (box27660_10_gram4_right.bind (run row27660Orientation.signs 7 0x4251429797408493914370414031)) = box27660_10_gram6_run0 := by decide +kernel

private theorem box27660_10_gram6_run : box27660_10_gram4_right.bind (run row27660Orientation.signs 7 0x4251429797408493914370414031) = box27660_10_gram6_run0 :=
  box27660_10_gram6_run0_eq

private def box27660_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram6_run0 0 0 1 7 (-182683622691505) false).map Grid.toRows)
private def box27660_10_gram6_left : Option (Grid 12) := box27660_10_gram6_leftRows.map Grid.ofRows
private theorem box27660_10_gram6_left_eq : splitChild? row27660Orientation.signs box27660_10_gram6_run0 0 0 1 7 (-182683622691505) false = box27660_10_gram6_left := by decide +kernel

private def box27660_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram6_run0 0 0 1 7 (-182683622691505) true).map Grid.toRows)
private def box27660_10_gram6_right : Option (Grid 12) := box27660_10_gram6_rightRows.map Grid.ofRows
private theorem box27660_10_gram6_right_eq : splitChild? row27660Orientation.signs box27660_10_gram6_run0 0 0 1 7 (-182683622691505) true = box27660_10_gram6_right := by decide +kernel

private def box27660_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram6_left.bind (run row27660Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27660_10_gram7_run0 : Option (Grid 12) := box27660_10_gram7_run0Rows.map Grid.ofRows
private theorem box27660_10_gram7_run0_eq : (box27660_10_gram6_left.bind (run row27660Orientation.signs 1 0x7210)) = box27660_10_gram7_run0 := by decide +kernel

private theorem box27660_10_gram7_run : box27660_10_gram6_left.bind (run row27660Orientation.signs 1 0x7210) = box27660_10_gram7_run0 :=
  box27660_10_gram7_run0_eq

def box27660_10_gram7 : Tree 12 := .close 1 0x7210
private theorem box27660_10_gram7_checked : box27660_10_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram7_run (by decide +kernel)

private def box27660_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram6_right.bind (run row27660Orientation.signs 27 0x2185817585b4b584879382535481327173b885b782b72197b375b5424251854153414231974032102197b25487939073547187417341))).map Grid.toRows)
private def box27660_10_gram8_run0 : Option (Grid 12) := box27660_10_gram8_run0Rows.map Grid.ofRows
private theorem box27660_10_gram8_run0_eq : (box27660_10_gram6_right.bind (run row27660Orientation.signs 27 0x2185817585b4b584879382535481327173b885b782b72197b375b5424251854153414231974032102197b25487939073547187417341)) = box27660_10_gram8_run0 := by decide +kernel

private theorem box27660_10_gram8_run : box27660_10_gram6_right.bind (run row27660Orientation.signs 27 0x2185817585b4b584879382535481327173b885b782b72197b375b5424251854153414231974032102197b25487939073547187417341) = box27660_10_gram8_run0 :=
  box27660_10_gram8_run0_eq

def box27660_10_gram8 : Tree 12 := .close 27 0x2185817585b4b584879382535481327173b885b782b72197b375b5424251854153414231974032102197b25487939073547187417341
private theorem box27660_10_gram8_checked : box27660_10_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram8_run (by decide +kernel)

def box27660_10_gram6 : Tree 12 := .split 7 0x4251429797408493914370414031 1 7 (-182683622691505) box27660_10_gram7 box27660_10_gram8
private theorem box27660_10_gram6_checked : box27660_10_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram6_run box27660_10_gram6_left_eq box27660_10_gram6_right_eq box27660_10_gram7_checked box27660_10_gram8_checked

def box27660_10_gram4 : Tree 12 := .split 7 0xb0715021b1a5a175217454718741 3 4 (169246462665178) box27660_10_gram5 box27660_10_gram6
private theorem box27660_10_gram4_checked : box27660_10_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram4_run box27660_10_gram4_left_eq box27660_10_gram4_right_eq box27660_10_gram5_checked box27660_10_gram6_checked

private def box27660_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram3_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_10_gram9_run0 : Option (Grid 12) := box27660_10_gram9_run0Rows.map Grid.ofRows
private theorem box27660_10_gram9_run0_eq : (box27660_10_gram3_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_10_gram9_run0 := by decide +kernel

private theorem box27660_10_gram9_run : box27660_10_gram3_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_10_gram9_run0 :=
  box27660_10_gram9_run0_eq

private def box27660_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram9_run0 0 0 3 4 (169246462665178) false).map Grid.toRows)
private def box27660_10_gram9_left : Option (Grid 12) := box27660_10_gram9_leftRows.map Grid.ofRows
private theorem box27660_10_gram9_left_eq : splitChild? row27660Orientation.signs box27660_10_gram9_run0 0 0 3 4 (169246462665178) false = box27660_10_gram9_left := by decide +kernel

private def box27660_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram9_run0 0 0 3 4 (169246462665178) true).map Grid.toRows)
private def box27660_10_gram9_right : Option (Grid 12) := box27660_10_gram9_rightRows.map Grid.ofRows
private theorem box27660_10_gram9_right_eq : splitChild? row27660Orientation.signs box27660_10_gram9_run0 0 0 3 4 (169246462665178) true = box27660_10_gram9_right := by decide +kernel

private def box27660_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram9_left.bind (run row27660Orientation.signs 6 0x2150b0748493804353414031))).map Grid.toRows)
private def box27660_10_gram10_run0 : Option (Grid 12) := box27660_10_gram10_run0Rows.map Grid.ofRows
private theorem box27660_10_gram10_run0_eq : (box27660_10_gram9_left.bind (run row27660Orientation.signs 6 0x2150b0748493804353414031)) = box27660_10_gram10_run0 := by decide +kernel

private theorem box27660_10_gram10_run : box27660_10_gram9_left.bind (run row27660Orientation.signs 6 0x2150b0748493804353414031) = box27660_10_gram10_run0 :=
  box27660_10_gram10_run0_eq

private def box27660_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram10_run0 0 0 1 7 (-139059443395828) false).map Grid.toRows)
private def box27660_10_gram10_left : Option (Grid 12) := box27660_10_gram10_leftRows.map Grid.ofRows
private theorem box27660_10_gram10_left_eq : splitChild? row27660Orientation.signs box27660_10_gram10_run0 0 0 1 7 (-139059443395828) false = box27660_10_gram10_left := by decide +kernel

private def box27660_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram10_run0 0 0 1 7 (-139059443395828) true).map Grid.toRows)
private def box27660_10_gram10_right : Option (Grid 12) := box27660_10_gram10_rightRows.map Grid.ofRows
private theorem box27660_10_gram10_right_eq : splitChild? row27660Orientation.signs box27660_10_gram10_run0 0 0 1 7 (-139059443395828) true = box27660_10_gram10_right := by decide +kernel

private def box27660_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041))).map Grid.toRows)
private def box27660_10_gram11_run0 : Option (Grid 12) := box27660_10_gram11_run0Rows.map Grid.ofRows
private theorem box27660_10_gram11_run0_eq : (box27660_10_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041)) = box27660_10_gram11_run0 := by decide +kernel

private theorem box27660_10_gram11_run : box27660_10_gram10_left.bind (run row27660Orientation.signs 8 0x80b7b084b054b0735471874173417041) = box27660_10_gram11_run0 :=
  box27660_10_gram11_run0_eq

def box27660_10_gram11 : Tree 12 := .close 8 0x80b7b084b054b0735471874173417041
private theorem box27660_10_gram11_checked : box27660_10_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram11_run (by decide +kernel)

private def box27660_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram10_right.bind (run row27660Orientation.signs 18 0xb573b543b398b983b940b398b354b054b983b073b07153415021b175b354547173417041))).map Grid.toRows)
private def box27660_10_gram12_run0 : Option (Grid 12) := box27660_10_gram12_run0Rows.map Grid.ofRows
private theorem box27660_10_gram12_run0_eq : (box27660_10_gram10_right.bind (run row27660Orientation.signs 18 0xb573b543b398b983b940b398b354b054b983b073b07153415021b175b354547173417041)) = box27660_10_gram12_run0 := by decide +kernel

private theorem box27660_10_gram12_run : box27660_10_gram10_right.bind (run row27660Orientation.signs 18 0xb573b543b398b983b940b398b354b054b983b073b07153415021b175b354547173417041) = box27660_10_gram12_run0 :=
  box27660_10_gram12_run0_eq

def box27660_10_gram12 : Tree 12 := .close 18 0xb573b543b398b983b940b398b354b054b983b073b07153415021b175b354547173417041
private theorem box27660_10_gram12_checked : box27660_10_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram12_run (by decide +kernel)

def box27660_10_gram10 : Tree 12 := .split 6 0x2150b0748493804353414031 1 7 (-139059443395828) box27660_10_gram11 box27660_10_gram12
private theorem box27660_10_gram10_checked : box27660_10_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram10_run box27660_10_gram10_left_eq box27660_10_gram10_right_eq box27660_10_gram11_checked box27660_10_gram12_checked

private def box27660_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram9_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_10_gram13_run0 : Option (Grid 12) := box27660_10_gram13_run0Rows.map Grid.ofRows
private theorem box27660_10_gram13_run0_eq : (box27660_10_gram9_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_10_gram13_run0 := by decide +kernel

private theorem box27660_10_gram13_run : box27660_10_gram9_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_10_gram13_run0 :=
  box27660_10_gram13_run0_eq

private def box27660_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram13_run0 0 0 1 7 (-139059443395828) false).map Grid.toRows)
private def box27660_10_gram13_left : Option (Grid 12) := box27660_10_gram13_leftRows.map Grid.ofRows
private theorem box27660_10_gram13_left_eq : splitChild? row27660Orientation.signs box27660_10_gram13_run0 0 0 1 7 (-139059443395828) false = box27660_10_gram13_left := by decide +kernel

private def box27660_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram13_run0 0 0 1 7 (-139059443395828) true).map Grid.toRows)
private def box27660_10_gram13_right : Option (Grid 12) := box27660_10_gram13_rightRows.map Grid.ofRows
private theorem box27660_10_gram13_right_eq : splitChild? row27660Orientation.signs box27660_10_gram13_run0 0 0 1 7 (-139059443395828) true = box27660_10_gram13_right := by decide +kernel

private def box27660_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram13_left.bind (run row27660Orientation.signs 15 0x85b7b175b5a29540b2544251854150415021427521748793547187417341))).map Grid.toRows)
private def box27660_10_gram14_run0 : Option (Grid 12) := box27660_10_gram14_run0Rows.map Grid.ofRows
private theorem box27660_10_gram14_run0_eq : (box27660_10_gram13_left.bind (run row27660Orientation.signs 15 0x85b7b175b5a29540b2544251854150415021427521748793547187417341)) = box27660_10_gram14_run0 := by decide +kernel

private theorem box27660_10_gram14_run : box27660_10_gram13_left.bind (run row27660Orientation.signs 15 0x85b7b175b5a29540b2544251854150415021427521748793547187417341) = box27660_10_gram14_run0 :=
  box27660_10_gram14_run0_eq

private def box27660_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram14_run0 0 0 3 4 (188549070389976) false).map Grid.toRows)
private def box27660_10_gram14_left : Option (Grid 12) := box27660_10_gram14_leftRows.map Grid.ofRows
private theorem box27660_10_gram14_left_eq : splitChild? row27660Orientation.signs box27660_10_gram14_run0 0 0 3 4 (188549070389976) false = box27660_10_gram14_left := by decide +kernel

private def box27660_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram14_run0 0 0 3 4 (188549070389976) true).map Grid.toRows)
private def box27660_10_gram14_right : Option (Grid 12) := box27660_10_gram14_rightRows.map Grid.ofRows
private theorem box27660_10_gram14_right_eq : splitChild? row27660Orientation.signs box27660_10_gram14_run0 0 0 3 4 (188549070389976) true = box27660_10_gram14_right := by decide +kernel

private def box27660_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram14_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341))).map Grid.toRows)
private def box27660_10_gram15_run0 : Option (Grid 12) := box27660_10_gram15_run0Rows.map Grid.ofRows
private theorem box27660_10_gram15_run0_eq : (box27660_10_gram14_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341)) = box27660_10_gram15_run0 := by decide +kernel

private theorem box27660_10_gram15_run : box27660_10_gram14_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341) = box27660_10_gram15_run0 :=
  box27660_10_gram15_run0_eq

def box27660_10_gram15 : Tree 12 := .close 7 0x85b7879585939583957373415341
private theorem box27660_10_gram15_checked : box27660_10_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram15_run (by decide +kernel)

private def box27660_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram14_right.bind (run row27660Orientation.signs 15 0x51b4b584b18481548193b5425481845185b7918487938493819391437341))).map Grid.toRows)
private def box27660_10_gram16_run0 : Option (Grid 12) := box27660_10_gram16_run0Rows.map Grid.ofRows
private theorem box27660_10_gram16_run0_eq : (box27660_10_gram14_right.bind (run row27660Orientation.signs 15 0x51b4b584b18481548193b5425481845185b7918487938493819391437341)) = box27660_10_gram16_run0 := by decide +kernel

private theorem box27660_10_gram16_run : box27660_10_gram14_right.bind (run row27660Orientation.signs 15 0x51b4b584b18481548193b5425481845185b7918487938493819391437341) = box27660_10_gram16_run0 :=
  box27660_10_gram16_run0_eq

def box27660_10_gram16 : Tree 12 := .close 15 0x51b4b584b18481548193b5425481845185b7918487938493819391437341
private theorem box27660_10_gram16_checked : box27660_10_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram16_run (by decide +kernel)

def box27660_10_gram14 : Tree 12 := .split 15 0x85b7b175b5a29540b2544251854150415021427521748793547187417341 3 4 (188549070389976) box27660_10_gram15 box27660_10_gram16
private theorem box27660_10_gram14_checked : box27660_10_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram14_run box27660_10_gram14_left_eq box27660_10_gram14_right_eq box27660_10_gram15_checked box27660_10_gram16_checked

private def box27660_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram13_right.bind (run row27660Orientation.signs 3 0x534154718741))).map Grid.toRows)
private def box27660_10_gram17_run0 : Option (Grid 12) := box27660_10_gram17_run0Rows.map Grid.ofRows
private theorem box27660_10_gram17_run0_eq : (box27660_10_gram13_right.bind (run row27660Orientation.signs 3 0x534154718741)) = box27660_10_gram17_run0 := by decide +kernel

private theorem box27660_10_gram17_run : box27660_10_gram13_right.bind (run row27660Orientation.signs 3 0x534154718741) = box27660_10_gram17_run0 :=
  box27660_10_gram17_run0_eq

private def box27660_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram17_run0 0 0 3 4 (188549070389976) false).map Grid.toRows)
private def box27660_10_gram17_left : Option (Grid 12) := box27660_10_gram17_leftRows.map Grid.ofRows
private theorem box27660_10_gram17_left_eq : splitChild? row27660Orientation.signs box27660_10_gram17_run0 0 0 3 4 (188549070389976) false = box27660_10_gram17_left := by decide +kernel

private def box27660_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram17_run0 0 0 3 4 (188549070389976) true).map Grid.toRows)
private def box27660_10_gram17_right : Option (Grid 12) := box27660_10_gram17_rightRows.map Grid.ofRows
private theorem box27660_10_gram17_right_eq : splitChild? row27660Orientation.signs box27660_10_gram17_run0 0 0 3 4 (188549070389976) true = box27660_10_gram17_right := by decide +kernel

private def box27660_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram17_left.bind (run row27660Orientation.signs 8 0x73b8b375874173b8b375849373415341))).map Grid.toRows)
private def box27660_10_gram18_run0 : Option (Grid 12) := box27660_10_gram18_run0Rows.map Grid.ofRows
private theorem box27660_10_gram18_run0_eq : (box27660_10_gram17_left.bind (run row27660Orientation.signs 8 0x73b8b375874173b8b375849373415341)) = box27660_10_gram18_run0 := by decide +kernel

private theorem box27660_10_gram18_run : box27660_10_gram17_left.bind (run row27660Orientation.signs 8 0x73b8b375874173b8b375849373415341) = box27660_10_gram18_run0 :=
  box27660_10_gram18_run0_eq

def box27660_10_gram18 : Tree 12 := .close 8 0x73b8b375874173b8b375849373415341
private theorem box27660_10_gram18_checked : box27660_10_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram18_run (by decide +kernel)

private def box27660_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram17_right.bind (run row27660Orientation.signs 14 0x85949583954085b79083874185418041819391848493914350414031))).map Grid.toRows)
private def box27660_10_gram19_run0 : Option (Grid 12) := box27660_10_gram19_run0Rows.map Grid.ofRows
private theorem box27660_10_gram19_run0_eq : (box27660_10_gram17_right.bind (run row27660Orientation.signs 14 0x85949583954085b79083874185418041819391848493914350414031)) = box27660_10_gram19_run0 := by decide +kernel

private theorem box27660_10_gram19_run : box27660_10_gram17_right.bind (run row27660Orientation.signs 14 0x85949583954085b79083874185418041819391848493914350414031) = box27660_10_gram19_run0 :=
  box27660_10_gram19_run0_eq

def box27660_10_gram19 : Tree 12 := .close 14 0x85949583954085b79083874185418041819391848493914350414031
private theorem box27660_10_gram19_checked : box27660_10_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram19_run (by decide +kernel)

def box27660_10_gram17 : Tree 12 := .split 3 0x534154718741 3 4 (188549070389976) box27660_10_gram18 box27660_10_gram19
private theorem box27660_10_gram17_checked : box27660_10_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram17_run box27660_10_gram17_left_eq box27660_10_gram17_right_eq box27660_10_gram18_checked box27660_10_gram19_checked

def box27660_10_gram13 : Tree 12 := .split 2 0x91848493 1 7 (-139059443395828) box27660_10_gram14 box27660_10_gram17
private theorem box27660_10_gram13_checked : box27660_10_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram13_run box27660_10_gram13_left_eq box27660_10_gram13_right_eq box27660_10_gram14_checked box27660_10_gram17_checked

def box27660_10_gram9 : Tree 12 := .split 2 0x95415471 3 4 (169246462665178) box27660_10_gram10 box27660_10_gram13
private theorem box27660_10_gram9_checked : box27660_10_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram9_run box27660_10_gram9_left_eq box27660_10_gram9_right_eq box27660_10_gram10_checked box27660_10_gram13_checked

def box27660_10_gram3 : Tree 12 := .split 0 0x0 1 7 (-161990188302143) box27660_10_gram4 box27660_10_gram9
private theorem box27660_10_gram3_checked : box27660_10_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram3_run box27660_10_gram3_left_eq box27660_10_gram3_right_eq box27660_10_gram4_checked box27660_10_gram9_checked

def box27660_10_gram1 : Tree 12 := .split 1 0x9174 3 4 (130641247215582) box27660_10_gram2 box27660_10_gram3
private theorem box27660_10_gram1_checked : box27660_10_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram1_run box27660_10_gram1_left_eq box27660_10_gram1_right_eq box27660_10_gram2_checked box27660_10_gram3_checked

private theorem box27660_10_gram20_run : box27660_10_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_10_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_10_gram0_right

private def box27660_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram0_right 0 0 3 4 (130641247215582) false).map Grid.toRows)
private def box27660_10_gram20_left : Option (Grid 12) := box27660_10_gram20_leftRows.map Grid.ofRows
private theorem box27660_10_gram20_left_eq : splitChild? row27660Orientation.signs box27660_10_gram0_right 0 0 3 4 (130641247215582) false = box27660_10_gram20_left := by decide +kernel

private def box27660_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram0_right 0 0 3 4 (130641247215582) true).map Grid.toRows)
private def box27660_10_gram20_right : Option (Grid 12) := box27660_10_gram20_rightRows.map Grid.ofRows
private theorem box27660_10_gram20_right_eq : splitChild? row27660Orientation.signs box27660_10_gram0_right 0 0 3 4 (130641247215582) true = box27660_10_gram20_right := by decide +kernel

private def box27660_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram20_left.bind (run row27660Orientation.signs 13 0x8490408184904081849040818490408132102150b08380435043))).map Grid.toRows)
private def box27660_10_gram21_run0 : Option (Grid 12) := box27660_10_gram21_run0Rows.map Grid.ofRows
private theorem box27660_10_gram21_run0_eq : (box27660_10_gram20_left.bind (run row27660Orientation.signs 13 0x8490408184904081849040818490408132102150b08380435043)) = box27660_10_gram21_run0 := by decide +kernel

private theorem box27660_10_gram21_run : box27660_10_gram20_left.bind (run row27660Orientation.signs 13 0x8490408184904081849040818490408132102150b08380435043) = box27660_10_gram21_run0 :=
  box27660_10_gram21_run0_eq

private def box27660_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram21_run0 0 0 1 7 (-70267208676881) false).map Grid.toRows)
private def box27660_10_gram21_left : Option (Grid 12) := box27660_10_gram21_leftRows.map Grid.ofRows
private theorem box27660_10_gram21_left_eq : splitChild? row27660Orientation.signs box27660_10_gram21_run0 0 0 1 7 (-70267208676881) false = box27660_10_gram21_left := by decide +kernel

private def box27660_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram21_run0 0 0 1 7 (-70267208676881) true).map Grid.toRows)
private def box27660_10_gram21_right : Option (Grid 12) := box27660_10_gram21_rightRows.map Grid.ofRows
private theorem box27660_10_gram21_right_eq : splitChild? row27660Orientation.signs box27660_10_gram21_run0 0 0 1 7 (-70267208676881) true = box27660_10_gram21_right := by decide +kernel

private def box27660_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram21_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_10_gram22_run0 : Option (Grid 12) := box27660_10_gram22_run0Rows.map Grid.ofRows
private theorem box27660_10_gram22_run0_eq : (box27660_10_gram21_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_10_gram22_run0 := by decide +kernel

private theorem box27660_10_gram22_run : box27660_10_gram21_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_10_gram22_run0 :=
  box27660_10_gram22_run0_eq

private def box27660_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram22_run0 0 0 3 4 (92036031765986) false).map Grid.toRows)
private def box27660_10_gram22_left : Option (Grid 12) := box27660_10_gram22_leftRows.map Grid.ofRows
private theorem box27660_10_gram22_left_eq : splitChild? row27660Orientation.signs box27660_10_gram22_run0 0 0 3 4 (92036031765986) false = box27660_10_gram22_left := by decide +kernel

private def box27660_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram22_run0 0 0 3 4 (92036031765986) true).map Grid.toRows)
private def box27660_10_gram22_right : Option (Grid 12) := box27660_10_gram22_rightRows.map Grid.ofRows
private theorem box27660_10_gram22_right_eq : splitChild? row27660Orientation.signs box27660_10_gram22_run0 0 0 3 4 (92036031765986) true = box27660_10_gram22_right := by decide +kernel

private def box27660_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram22_left.bind (run row27660Orientation.signs 19 0xb043b0724381b23121808250b3408230b130b175b384b0748193b083b5439143804350438541))).map Grid.toRows)
private def box27660_10_gram23_run0 : Option (Grid 12) := box27660_10_gram23_run0Rows.map Grid.ofRows
private theorem box27660_10_gram23_run0_eq : (box27660_10_gram22_left.bind (run row27660Orientation.signs 19 0xb043b0724381b23121808250b3408230b130b175b384b0748193b083b5439143804350438541)) = box27660_10_gram23_run0 := by decide +kernel

private theorem box27660_10_gram23_run : box27660_10_gram22_left.bind (run row27660Orientation.signs 19 0xb043b0724381b23121808250b3408230b130b175b384b0748193b083b5439143804350438541) = box27660_10_gram23_run0 :=
  box27660_10_gram23_run0_eq

def box27660_10_gram23 : Tree 12 := .close 19 0xb043b0724381b23121808250b3408230b130b175b384b0748193b083b5439143804350438541
private theorem box27660_10_gram23_checked : box27660_10_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram23_run (by decide +kernel)

private def box27660_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram22_right.bind (run row27660Orientation.signs 8 0x52b3b273b25373b4b384849373415341))).map Grid.toRows)
private def box27660_10_gram24_run0 : Option (Grid 12) := box27660_10_gram24_run0Rows.map Grid.ofRows
private theorem box27660_10_gram24_run0_eq : (box27660_10_gram22_right.bind (run row27660Orientation.signs 8 0x52b3b273b25373b4b384849373415341)) = box27660_10_gram24_run0 := by decide +kernel

private theorem box27660_10_gram24_run : box27660_10_gram22_right.bind (run row27660Orientation.signs 8 0x52b3b273b25373b4b384849373415341) = box27660_10_gram24_run0 :=
  box27660_10_gram24_run0_eq

def box27660_10_gram24 : Tree 12 := .close 8 0x52b3b273b25373b4b384849373415341
private theorem box27660_10_gram24_checked : box27660_10_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram24_run (by decide +kernel)

def box27660_10_gram22 : Tree 12 := .split 1 0x5471 3 4 (92036031765986) box27660_10_gram23 box27660_10_gram24
private theorem box27660_10_gram22_checked : box27660_10_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram22_run box27660_10_gram22_left_eq box27660_10_gram22_right_eq box27660_10_gram23_checked box27660_10_gram24_checked

private def box27660_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram21_right.bind (run row27660Orientation.signs 26 0x40b3b483b073b0434081734173b043b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471))).map Grid.toRows)
private def box27660_10_gram25_run0 : Option (Grid 12) := box27660_10_gram25_run0Rows.map Grid.ofRows
private theorem box27660_10_gram25_run0_eq : (box27660_10_gram21_right.bind (run row27660Orientation.signs 26 0x40b3b483b073b0434081734173b043b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471)) = box27660_10_gram25_run0 := by decide +kernel

private theorem box27660_10_gram25_run : box27660_10_gram21_right.bind (run row27660Orientation.signs 26 0x40b3b483b073b0434081734173b043b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471) = box27660_10_gram25_run0 :=
  box27660_10_gram25_run0_eq

def box27660_10_gram25 : Tree 12 := .close 26 0x40b3b483b073b0434081734173b043b08490b38070b8b39880b7b08471547054b983b38170815471b0718741b184b17471545471
private theorem box27660_10_gram25_checked : box27660_10_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram25_run (by decide +kernel)

def box27660_10_gram21 : Tree 12 := .split 13 0x8490408184904081849040818490408132102150b08380435043 1 7 (-70267208676881) box27660_10_gram22 box27660_10_gram25
private theorem box27660_10_gram21_checked : box27660_10_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram21_run box27660_10_gram21_left_eq box27660_10_gram21_right_eq box27660_10_gram22_checked box27660_10_gram25_checked

private theorem box27660_10_gram26_run : box27660_10_gram20_right.bind (run row27660Orientation.signs 0 0x0) = box27660_10_gram20_right :=
  run_from_zero row27660Orientation.signs 0 box27660_10_gram20_right

private def box27660_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram20_right 0 0 1 7 (-70267208676881) false).map Grid.toRows)
private def box27660_10_gram26_left : Option (Grid 12) := box27660_10_gram26_leftRows.map Grid.ofRows
private theorem box27660_10_gram26_left_eq : splitChild? row27660Orientation.signs box27660_10_gram20_right 0 0 1 7 (-70267208676881) false = box27660_10_gram26_left := by decide +kernel

private def box27660_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram20_right 0 0 1 7 (-70267208676881) true).map Grid.toRows)
private def box27660_10_gram26_right : Option (Grid 12) := box27660_10_gram26_rightRows.map Grid.ofRows
private theorem box27660_10_gram26_right_eq : splitChild? row27660Orientation.signs box27660_10_gram20_right 0 0 1 7 (-70267208676881) true = box27660_10_gram26_right := by decide +kernel

private theorem box27660_10_gram27_run : box27660_10_gram26_left.bind (run row27660Orientation.signs 0 0x0) = box27660_10_gram26_left :=
  run_from_zero row27660Orientation.signs 0 box27660_10_gram26_left

private def box27660_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram26_left 0 0 3 4 (169246462665178) false).map Grid.toRows)
private def box27660_10_gram27_left : Option (Grid 12) := box27660_10_gram27_leftRows.map Grid.ofRows
private theorem box27660_10_gram27_left_eq : splitChild? row27660Orientation.signs box27660_10_gram26_left 0 0 3 4 (169246462665178) false = box27660_10_gram27_left := by decide +kernel

private def box27660_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram26_left 0 0 3 4 (169246462665178) true).map Grid.toRows)
private def box27660_10_gram27_right : Option (Grid 12) := box27660_10_gram27_rightRows.map Grid.ofRows
private theorem box27660_10_gram27_right_eq : splitChild? row27660Orientation.signs box27660_10_gram26_left 0 0 3 4 (169246462665178) true = box27660_10_gram27_right := by decide +kernel

private def box27660_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram27_left.bind (run row27660Orientation.signs 5 0x81939140849391434031))).map Grid.toRows)
private def box27660_10_gram28_run0 : Option (Grid 12) := box27660_10_gram28_run0Rows.map Grid.ofRows
private theorem box27660_10_gram28_run0_eq : (box27660_10_gram27_left.bind (run row27660Orientation.signs 5 0x81939140849391434031)) = box27660_10_gram28_run0 := by decide +kernel

private theorem box27660_10_gram28_run : box27660_10_gram27_left.bind (run row27660Orientation.signs 5 0x81939140849391434031) = box27660_10_gram28_run0 :=
  box27660_10_gram28_run0_eq

private def box27660_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram28_run0 0 0 1 7 (-93197953583197) false).map Grid.toRows)
private def box27660_10_gram28_left : Option (Grid 12) := box27660_10_gram28_leftRows.map Grid.ofRows
private theorem box27660_10_gram28_left_eq : splitChild? row27660Orientation.signs box27660_10_gram28_run0 0 0 1 7 (-93197953583197) false = box27660_10_gram28_left := by decide +kernel

private def box27660_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram28_run0 0 0 1 7 (-93197953583197) true).map Grid.toRows)
private def box27660_10_gram28_right : Option (Grid 12) := box27660_10_gram28_rightRows.map Grid.ofRows
private theorem box27660_10_gram28_right_eq : splitChild? row27660Orientation.signs box27660_10_gram28_run0 0 0 1 7 (-93197953583197) true = box27660_10_gram28_right := by decide +kernel

private def box27660_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram28_left.bind (run row27660Orientation.signs 4 0x85b7b17554718741))).map Grid.toRows)
private def box27660_10_gram29_run0 : Option (Grid 12) := box27660_10_gram29_run0Rows.map Grid.ofRows
private theorem box27660_10_gram29_run0_eq : (box27660_10_gram28_left.bind (run row27660Orientation.signs 4 0x85b7b17554718741)) = box27660_10_gram29_run0 := by decide +kernel

private theorem box27660_10_gram29_run : box27660_10_gram28_left.bind (run row27660Orientation.signs 4 0x85b7b17554718741) = box27660_10_gram29_run0 :=
  box27660_10_gram29_run0_eq

private def box27660_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram29_run0 0 0 3 4 (149943854940380) false).map Grid.toRows)
private def box27660_10_gram29_left : Option (Grid 12) := box27660_10_gram29_leftRows.map Grid.ofRows
private theorem box27660_10_gram29_left_eq : splitChild? row27660Orientation.signs box27660_10_gram29_run0 0 0 3 4 (149943854940380) false = box27660_10_gram29_left := by decide +kernel

private def box27660_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram29_run0 0 0 3 4 (149943854940380) true).map Grid.toRows)
private def box27660_10_gram29_right : Option (Grid 12) := box27660_10_gram29_rightRows.map Grid.ofRows
private theorem box27660_10_gram29_right_eq : splitChild? row27660Orientation.signs box27660_10_gram29_run0 0 0 3 4 (149943854940380) true = box27660_10_gram29_right := by decide +kernel

private def box27660_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram29_left.bind (run row27660Orientation.signs 15 0xb043b091b981b381b071b398b984b18484938193b0739143734170414031))).map Grid.toRows)
private def box27660_10_gram30_run0 : Option (Grid 12) := box27660_10_gram30_run0Rows.map Grid.ofRows
private theorem box27660_10_gram30_run0_eq : (box27660_10_gram29_left.bind (run row27660Orientation.signs 15 0xb043b091b981b381b071b398b984b18484938193b0739143734170414031)) = box27660_10_gram30_run0 := by decide +kernel

private theorem box27660_10_gram30_run : box27660_10_gram29_left.bind (run row27660Orientation.signs 15 0xb043b091b981b381b071b398b984b18484938193b0739143734170414031) = box27660_10_gram30_run0 :=
  box27660_10_gram30_run0_eq

def box27660_10_gram30 : Tree 12 := .close 15 0xb043b091b981b381b071b398b984b18484938193b0739143734170414031
private theorem box27660_10_gram30_checked : box27660_10_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram30_run (by decide +kernel)

private def box27660_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram29_right.bind (run row27660Orientation.signs 12 0xb38787a5b384a7b1b38187418541b1848493819391437341))).map Grid.toRows)
private def box27660_10_gram31_run0 : Option (Grid 12) := box27660_10_gram31_run0Rows.map Grid.ofRows
private theorem box27660_10_gram31_run0_eq : (box27660_10_gram29_right.bind (run row27660Orientation.signs 12 0xb38787a5b384a7b1b38187418541b1848493819391437341)) = box27660_10_gram31_run0 := by decide +kernel

private theorem box27660_10_gram31_run : box27660_10_gram29_right.bind (run row27660Orientation.signs 12 0xb38787a5b384a7b1b38187418541b1848493819391437341) = box27660_10_gram31_run0 :=
  box27660_10_gram31_run0_eq

def box27660_10_gram31 : Tree 12 := .close 12 0xb38787a5b384a7b1b38187418541b1848493819391437341
private theorem box27660_10_gram31_checked : box27660_10_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram31_run (by decide +kernel)

def box27660_10_gram29 : Tree 12 := .split 4 0x85b7b17554718741 3 4 (149943854940380) box27660_10_gram30 box27660_10_gram31
private theorem box27660_10_gram29_checked : box27660_10_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram29_run box27660_10_gram29_left_eq box27660_10_gram29_right_eq box27660_10_gram30_checked box27660_10_gram31_checked

private def box27660_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram28_right.bind (run row27660Orientation.signs 9 0x81b4b193b983b183b398b983b381b184b174))).map Grid.toRows)
private def box27660_10_gram32_run0 : Option (Grid 12) := box27660_10_gram32_run0Rows.map Grid.ofRows
private theorem box27660_10_gram32_run0_eq : (box27660_10_gram28_right.bind (run row27660Orientation.signs 9 0x81b4b193b983b183b398b983b381b184b174)) = box27660_10_gram32_run0 := by decide +kernel

private theorem box27660_10_gram32_run : box27660_10_gram28_right.bind (run row27660Orientation.signs 9 0x81b4b193b983b183b398b983b381b184b174) = box27660_10_gram32_run0 :=
  box27660_10_gram32_run0_eq

def box27660_10_gram32 : Tree 12 := .close 9 0x81b4b193b983b183b398b983b381b184b174
private theorem box27660_10_gram32_checked : box27660_10_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram32_run (by decide +kernel)

def box27660_10_gram28 : Tree 12 := .split 5 0x81939140849391434031 1 7 (-93197953583197) box27660_10_gram29 box27660_10_gram32
private theorem box27660_10_gram28_checked : box27660_10_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram28_run box27660_10_gram28_left_eq box27660_10_gram28_right_eq box27660_10_gram29_checked box27660_10_gram32_checked

private def box27660_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram27_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_10_gram33_run0 : Option (Grid 12) := box27660_10_gram33_run0Rows.map Grid.ofRows
private theorem box27660_10_gram33_run0_eq : (box27660_10_gram27_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_10_gram33_run0 := by decide +kernel

private theorem box27660_10_gram33_run : box27660_10_gram27_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_10_gram33_run0 :=
  box27660_10_gram33_run0_eq

private def box27660_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram33_run0 0 0 1 7 (-93197953583197) false).map Grid.toRows)
private def box27660_10_gram33_left : Option (Grid 12) := box27660_10_gram33_leftRows.map Grid.ofRows
private theorem box27660_10_gram33_left_eq : splitChild? row27660Orientation.signs box27660_10_gram33_run0 0 0 1 7 (-93197953583197) false = box27660_10_gram33_left := by decide +kernel

private def box27660_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram33_run0 0 0 1 7 (-93197953583197) true).map Grid.toRows)
private def box27660_10_gram33_right : Option (Grid 12) := box27660_10_gram33_rightRows.map Grid.ofRows
private theorem box27660_10_gram33_right_eq : splitChild? row27660Orientation.signs box27660_10_gram33_run0 0 0 1 7 (-93197953583197) true = box27660_10_gram33_right := by decide +kernel

private def box27660_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram33_left.bind (run row27660Orientation.signs 2 0xb1755471))).map Grid.toRows)
private def box27660_10_gram34_run0 : Option (Grid 12) := box27660_10_gram34_run0Rows.map Grid.ofRows
private theorem box27660_10_gram34_run0_eq : (box27660_10_gram33_left.bind (run row27660Orientation.signs 2 0xb1755471)) = box27660_10_gram34_run0 := by decide +kernel

private theorem box27660_10_gram34_run : box27660_10_gram33_left.bind (run row27660Orientation.signs 2 0xb1755471) = box27660_10_gram34_run0 :=
  box27660_10_gram34_run0_eq

private def box27660_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram34_run0 0 0 3 4 (188549070389976) false).map Grid.toRows)
private def box27660_10_gram34_left : Option (Grid 12) := box27660_10_gram34_leftRows.map Grid.ofRows
private theorem box27660_10_gram34_left_eq : splitChild? row27660Orientation.signs box27660_10_gram34_run0 0 0 3 4 (188549070389976) false = box27660_10_gram34_left := by decide +kernel

private def box27660_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram34_run0 0 0 3 4 (188549070389976) true).map Grid.toRows)
private def box27660_10_gram34_right : Option (Grid 12) := box27660_10_gram34_rightRows.map Grid.ofRows
private theorem box27660_10_gram34_right_eq : splitChild? row27660Orientation.signs box27660_10_gram34_run0 0 0 3 4 (188549070389976) true = box27660_10_gram34_right := by decide +kernel

private def box27660_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram34_left.bind (run row27660Orientation.signs 18 0x80b787a580b4b084a7b1b0718541804185b7b18481938741914084938193914370414031))).map Grid.toRows)
private def box27660_10_gram35_run0 : Option (Grid 12) := box27660_10_gram35_run0Rows.map Grid.ofRows
private theorem box27660_10_gram35_run0_eq : (box27660_10_gram34_left.bind (run row27660Orientation.signs 18 0x80b787a580b4b084a7b1b0718541804185b7b18481938741914084938193914370414031)) = box27660_10_gram35_run0 := by decide +kernel

private theorem box27660_10_gram35_run : box27660_10_gram34_left.bind (run row27660Orientation.signs 18 0x80b787a580b4b084a7b1b0718541804185b7b18481938741914084938193914370414031) = box27660_10_gram35_run0 :=
  box27660_10_gram35_run0_eq

def box27660_10_gram35 : Tree 12 := .close 18 0x80b787a580b4b084a7b1b0718541804185b7b18481938741914084938193914370414031
private theorem box27660_10_gram35_checked : box27660_10_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram35_run (by decide +kernel)

private def box27660_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram34_right.bind (run row27660Orientation.signs 10 0x85b7b5a2b27187418541b1848193918484939143))).map Grid.toRows)
private def box27660_10_gram36_run0 : Option (Grid 12) := box27660_10_gram36_run0Rows.map Grid.ofRows
private theorem box27660_10_gram36_run0_eq : (box27660_10_gram34_right.bind (run row27660Orientation.signs 10 0x85b7b5a2b27187418541b1848193918484939143)) = box27660_10_gram36_run0 := by decide +kernel

private theorem box27660_10_gram36_run : box27660_10_gram34_right.bind (run row27660Orientation.signs 10 0x85b7b5a2b27187418541b1848193918484939143) = box27660_10_gram36_run0 :=
  box27660_10_gram36_run0_eq

def box27660_10_gram36 : Tree 12 := .close 10 0x85b7b5a2b27187418541b1848193918484939143
private theorem box27660_10_gram36_checked : box27660_10_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram36_run (by decide +kernel)

def box27660_10_gram34 : Tree 12 := .split 2 0xb1755471 3 4 (188549070389976) box27660_10_gram35 box27660_10_gram36
private theorem box27660_10_gram34_checked : box27660_10_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram34_run box27660_10_gram34_left_eq box27660_10_gram34_right_eq box27660_10_gram35_checked box27660_10_gram36_checked

private def box27660_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram33_right.bind (run row27660Orientation.signs 4 0x7031b17454717341))).map Grid.toRows)
private def box27660_10_gram37_run0 : Option (Grid 12) := box27660_10_gram37_run0Rows.map Grid.ofRows
private theorem box27660_10_gram37_run0_eq : (box27660_10_gram33_right.bind (run row27660Orientation.signs 4 0x7031b17454717341)) = box27660_10_gram37_run0 := by decide +kernel

private theorem box27660_10_gram37_run : box27660_10_gram33_right.bind (run row27660Orientation.signs 4 0x7031b17454717341) = box27660_10_gram37_run0 :=
  box27660_10_gram37_run0_eq

private def box27660_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram37_run0 0 0 3 4 (188549070389976) false).map Grid.toRows)
private def box27660_10_gram37_left : Option (Grid 12) := box27660_10_gram37_leftRows.map Grid.ofRows
private theorem box27660_10_gram37_left_eq : splitChild? row27660Orientation.signs box27660_10_gram37_run0 0 0 3 4 (188549070389976) false = box27660_10_gram37_left := by decide +kernel

private def box27660_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram37_run0 0 0 3 4 (188549070389976) true).map Grid.toRows)
private def box27660_10_gram37_right : Option (Grid 12) := box27660_10_gram37_rightRows.map Grid.ofRows
private theorem box27660_10_gram37_right_eq : splitChild? row27660Orientation.signs box27660_10_gram37_run0 0 0 3 4 (188549070389976) true = box27660_10_gram37_right := by decide +kernel

private def box27660_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram37_left.bind (run row27660Orientation.signs 13 0x721070b880b780b4b08480438741b07484938193914370414031))).map Grid.toRows)
private def box27660_10_gram38_run0 : Option (Grid 12) := box27660_10_gram38_run0Rows.map Grid.ofRows
private theorem box27660_10_gram38_run0_eq : (box27660_10_gram37_left.bind (run row27660Orientation.signs 13 0x721070b880b780b4b08480438741b07484938193914370414031)) = box27660_10_gram38_run0 := by decide +kernel

private theorem box27660_10_gram38_run : box27660_10_gram37_left.bind (run row27660Orientation.signs 13 0x721070b880b780b4b08480438741b07484938193914370414031) = box27660_10_gram38_run0 :=
  box27660_10_gram38_run0_eq

def box27660_10_gram38 : Tree 12 := .close 13 0x721070b880b780b4b08480438741b07484938193914370414031
private theorem box27660_10_gram38_checked : box27660_10_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram38_run (by decide +kernel)

private def box27660_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram37_right.bind (run row27660Orientation.signs 32 0x521021b882b78293b193b2739253b981b3818741b231b1902130b398b084819390538043b091b98132509540b984b1849184b07484938193914353418041704150414031))).map Grid.toRows)
private def box27660_10_gram39_run0 : Option (Grid 12) := box27660_10_gram39_run0Rows.map Grid.ofRows
private theorem box27660_10_gram39_run0_eq : (box27660_10_gram37_right.bind (run row27660Orientation.signs 32 0x521021b882b78293b193b2739253b981b3818741b231b1902130b398b084819390538043b091b98132509540b984b1849184b07484938193914353418041704150414031)) = box27660_10_gram39_run0 := by decide +kernel

private def box27660_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram39_run0.bind (run row27660Orientation.signs 2 0x521021b8))).map Grid.toRows)
private def box27660_10_gram39_run32 : Option (Grid 12) := box27660_10_gram39_run32Rows.map Grid.ofRows
private theorem box27660_10_gram39_run32_eq : (box27660_10_gram39_run0.bind (run row27660Orientation.signs 2 0x521021b8)) = box27660_10_gram39_run32 := by decide +kernel

private theorem box27660_10_gram39_run : box27660_10_gram37_right.bind (run row27660Orientation.signs 34 0x521021b882b78293b193b2739253b981b3818741b231b1902130b398b084819390538043b091b98132509540b984b1849184b07484938193914353418041704150414031) = box27660_10_gram39_run32 :=
  run_from_eq row27660Orientation.signs 32 2 0x521021b882b78293b193b2739253b981b3818741b231b1902130b398b084819390538043b091b98132509540b984b1849184b07484938193914353418041704150414031 box27660_10_gram39_run0_eq (box27660_10_gram39_run32_eq)

def box27660_10_gram39 : Tree 12 := .close 34 0x521021b882b78293b193b2739253b981b3818741b231b1902130b398b084819390538043b091b98132509540b984b1849184b07484938193914353418041704150414031
private theorem box27660_10_gram39_checked : box27660_10_gram39.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram39_run (by decide +kernel)

def box27660_10_gram37 : Tree 12 := .split 4 0x7031b17454717341 3 4 (188549070389976) box27660_10_gram38 box27660_10_gram39
private theorem box27660_10_gram37_checked : box27660_10_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram37_run box27660_10_gram37_left_eq box27660_10_gram37_right_eq box27660_10_gram38_checked box27660_10_gram39_checked

def box27660_10_gram33 : Tree 12 := .split 2 0x91848493 1 7 (-93197953583197) box27660_10_gram34 box27660_10_gram37
private theorem box27660_10_gram33_checked : box27660_10_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram33_run box27660_10_gram33_left_eq box27660_10_gram33_right_eq box27660_10_gram34_checked box27660_10_gram37_checked

def box27660_10_gram27 : Tree 12 := .split 0 0x0 3 4 (169246462665178) box27660_10_gram28 box27660_10_gram33
private theorem box27660_10_gram27_checked : box27660_10_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27660_10_gram27_run box27660_10_gram27_left_eq box27660_10_gram27_right_eq box27660_10_gram28_checked box27660_10_gram33_checked

private def box27660_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram26_right.bind (run row27660Orientation.signs 18 0x547150717031b154715454717341715454717154b5a25471b271b184b174715454717351))).map Grid.toRows)
private def box27660_10_gram40_run0 : Option (Grid 12) := box27660_10_gram40_run0Rows.map Grid.ofRows
private theorem box27660_10_gram40_run0_eq : (box27660_10_gram26_right.bind (run row27660Orientation.signs 18 0x547150717031b154715454717341715454717154b5a25471b271b184b174715454717351)) = box27660_10_gram40_run0 := by decide +kernel

private theorem box27660_10_gram40_run : box27660_10_gram26_right.bind (run row27660Orientation.signs 18 0x547150717031b154715454717341715454717154b5a25471b271b184b174715454717351) = box27660_10_gram40_run0 :=
  box27660_10_gram40_run0_eq

private def box27660_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram40_run0 0 0 3 4 (169246462665178) false).map Grid.toRows)
private def box27660_10_gram40_left : Option (Grid 12) := box27660_10_gram40_leftRows.map Grid.ofRows
private theorem box27660_10_gram40_left_eq : splitChild? row27660Orientation.signs box27660_10_gram40_run0 0 0 3 4 (169246462665178) false = box27660_10_gram40_left := by decide +kernel

private def box27660_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_10_gram40_run0 0 0 3 4 (169246462665178) true).map Grid.toRows)
private def box27660_10_gram40_right : Option (Grid 12) := box27660_10_gram40_rightRows.map Grid.ofRows
private theorem box27660_10_gram40_right_eq : splitChild? row27660Orientation.signs box27660_10_gram40_run0 0 0 3 4 (169246462665178) true = box27660_10_gram40_right := by decide +kernel

private def box27660_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram40_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b073874173417154705484938043b07150414031))).map Grid.toRows)
private def box27660_10_gram41_run0 : Option (Grid 12) := box27660_10_gram41_run0Rows.map Grid.ofRows
private theorem box27660_10_gram41_run0_eq : (box27660_10_gram40_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b073874173417154705484938043b07150414031)) = box27660_10_gram41_run0 := by decide +kernel

private theorem box27660_10_gram41_run : box27660_10_gram40_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b073874173417154705484938043b07150414031) = box27660_10_gram41_run0 :=
  box27660_10_gram41_run0_eq

def box27660_10_gram41 : Tree 12 := .close 13 0x80b780b4b084b073874173417154705484938043b07150414031
private theorem box27660_10_gram41_checked : box27660_10_gram41.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27660_10_gram41_run (by decide +kernel)

private def box27660_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram40_right.bind (run row27660Orientation.signs 32 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471b27187418541734170313250b54095409140b13080b7b375b184b084715470548493809390539143b5a2b571b271b07187417341534180417041504140319540))).map Grid.toRows)
private def box27660_10_gram42_run0 : Option (Grid 12) := box27660_10_gram42_run0Rows.map Grid.ofRows
private theorem box27660_10_gram42_run0_eq : (box27660_10_gram40_right.bind (run row27660Orientation.signs 32 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471b27187418541734170313250b54095409140b13080b7b375b184b084715470548493809390539143b5a2b571b271b07187417341534180417041504140319540)) = box27660_10_gram42_run0 := by decide +kernel

private def box27660_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_10_gram42_run0.bind (run row27660Orientation.signs 32 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471))).map Grid.toRows)
private def box27660_10_gram42_run32 : Option (Grid 12) := box27660_10_gram42_run32Rows.map Grid.ofRows
private theorem box27660_10_gram42_run32_eq : (box27660_10_gram42_run0.bind (run row27660Orientation.signs 32 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471)) = box27660_10_gram42_run32 := by decide +kernel

private theorem box27660_10_gram42_run : box27660_10_gram40_right.bind (run row27660Orientation.signs 64 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471b27187418541734170313250b54095409140b13080b7b375b184b084715470548493809390539143b5a2b571b271b07187417341534180417041504140319540) = box27660_10_gram42_run32 :=
  run_from_eq row27660Orientation.signs 32 32 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471b27187418541734170313250b54095409140b13080b7b375b184b084715470548493809390539143b5a2b571b271b07187417341534180417041504140319540 box27660_10_gram42_run0_eq (box27660_10_gram42_run32_eq)

def box27660_10_gram42 : Tree 12 := .close 64 0xb173b37273b1b281b371b27182503250b1308130213073b8b39885b782b780b78295b37580b4b184b084715481938093b98352732173925391539053b5715471b27187418541734170313250b54095409140b13080b7b375b184b084715470548493809390539143b5a2b571b271b07187417341534180417041504140319540
private theorem box27660_10_gram42_checked : box27660_10_gram42.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27660_10_gram42_run (by decide +kernel)

def box27660_10_gram40 : Tree 12 := .split 18 0x547150717031b154715454717341715454717154b5a25471b271b184b174715454717351 3 4 (169246462665178) box27660_10_gram41 box27660_10_gram42
private theorem box27660_10_gram40_checked : box27660_10_gram40.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram40_run box27660_10_gram40_left_eq box27660_10_gram40_right_eq box27660_10_gram41_checked box27660_10_gram42_checked

def box27660_10_gram26 : Tree 12 := .split 0 0x0 1 7 (-70267208676881) box27660_10_gram27 box27660_10_gram40
private theorem box27660_10_gram26_checked : box27660_10_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram26_run box27660_10_gram26_left_eq box27660_10_gram26_right_eq box27660_10_gram27_checked box27660_10_gram40_checked

def box27660_10_gram20 : Tree 12 := .split 0 0x0 3 4 (130641247215582) box27660_10_gram21 box27660_10_gram26
private theorem box27660_10_gram20_checked : box27660_10_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_10_gram20_run box27660_10_gram20_left_eq box27660_10_gram20_right_eq box27660_10_gram21_checked box27660_10_gram26_checked

def box27660_10_gram0 : Tree 12 := .split 6 0xb398b5a2a152438185315021 1 7 (-116128698489512) box27660_10_gram1 box27660_10_gram20
private theorem box27660_10_gram0_checked : box27660_10_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_10_start = true :=
  Tree.checkToFrom_split_eq box27660_10_gram0_run box27660_10_gram0_left_eq box27660_10_gram0_right_eq box27660_10_gram1_checked box27660_10_gram20_checked

def box27660_10 : CoherenceTree 12 := .box box27660_10_gram0

theorem box27660_10_checked : box27660_10.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27660_10_gram0)
    box27660_10_start_eq box27660_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
