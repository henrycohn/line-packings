module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12906_12_start : Option (Grid 12) := box12906_12_startRows.map Grid.ofRows
private theorem box12906_12_start_eq : (some (angleStart row12906Pattern row12906Cuts (208221114021707, 208590549928640))) = box12906_12_start := by decide +kernel

private def box12906_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_start.bind (run row12906Orientation.signs 15 0x42a992a6a29665922130321092a6a29640312130321061a4a56492642130))).map Grid.toRows)
private def box12906_12_gram0_run0 : Option (Grid 12) := box12906_12_gram0_run0Rows.map Grid.ofRows
private theorem box12906_12_gram0_run0_eq : (box12906_12_start.bind (run row12906Orientation.signs 15 0x42a992a6a29665922130321092a6a29640312130321061a4a56492642130)) = box12906_12_gram0_run0 := by decide +kernel

private theorem box12906_12_gram0_run : box12906_12_start.bind (run row12906Orientation.signs 15 0x42a992a6a29665922130321092a6a29640312130321061a4a56492642130) = box12906_12_gram0_run0 :=
  box12906_12_gram0_run0_eq

private def box12906_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram0_run0 0 0 0 6 (117589355706549) false).map Grid.toRows)
private def box12906_12_gram0_left : Option (Grid 12) := box12906_12_gram0_leftRows.map Grid.ofRows
private theorem box12906_12_gram0_left_eq : splitChild? row12906Orientation.signs box12906_12_gram0_run0 0 0 0 6 (117589355706549) false = box12906_12_gram0_left := by decide +kernel

private def box12906_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram0_run0 0 0 0 6 (117589355706549) true).map Grid.toRows)
private def box12906_12_gram0_right : Option (Grid 12) := box12906_12_gram0_rightRows.map Grid.ofRows
private theorem box12906_12_gram0_right_eq : splitChild? row12906Orientation.signs box12906_12_gram0_run0 0 0 0 6 (117589355706549) true = box12906_12_gram0_right := by decide +kernel

private def box12906_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram0_left.bind (run row12906Orientation.signs 2 0x63806120))).map Grid.toRows)
private def box12906_12_gram1_run0 : Option (Grid 12) := box12906_12_gram1_run0Rows.map Grid.ofRows
private theorem box12906_12_gram1_run0_eq : (box12906_12_gram0_left.bind (run row12906Orientation.signs 2 0x63806120)) = box12906_12_gram1_run0 := by decide +kernel

private theorem box12906_12_gram1_run : box12906_12_gram0_left.bind (run row12906Orientation.signs 2 0x63806120) = box12906_12_gram1_run0 :=
  box12906_12_gram1_run0_eq

private def box12906_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram1_run0 0 0 0 4 (100648130048530) false).map Grid.toRows)
private def box12906_12_gram1_left : Option (Grid 12) := box12906_12_gram1_leftRows.map Grid.ofRows
private theorem box12906_12_gram1_left_eq : splitChild? row12906Orientation.signs box12906_12_gram1_run0 0 0 0 4 (100648130048530) false = box12906_12_gram1_left := by decide +kernel

private def box12906_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram1_run0 0 0 0 4 (100648130048530) true).map Grid.toRows)
private def box12906_12_gram1_right : Option (Grid 12) := box12906_12_gram1_rightRows.map Grid.ofRows
private theorem box12906_12_gram1_right_eq : splitChild? row12906Orientation.signs box12906_12_gram1_run0 0 0 0 4 (100648130048530) true = box12906_12_gram1_right := by decide +kernel

private def box12906_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram1_left.bind (run row12906Orientation.signs 32 0x84966384608480644061864061304320631084966084806440618640613063106084406186406130631084966384608486408496608486408496864084a6864084a6864084a6864084a6864084a6864084a68640))).map Grid.toRows)
private def box12906_12_gram2_run0 : Option (Grid 12) := box12906_12_gram2_run0Rows.map Grid.ofRows
private theorem box12906_12_gram2_run0_eq : (box12906_12_gram1_left.bind (run row12906Orientation.signs 32 0x84966384608480644061864061304320631084966084806440618640613063106084406186406130631084966384608486408496608486408496864084a6864084a6864084a6864084a6864084a6864084a68640)) = box12906_12_gram2_run0 := by decide +kernel

private def box12906_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram2_run0.bind (run row12906Orientation.signs 10 0x8496638460848064406186406130432063108496))).map Grid.toRows)
private def box12906_12_gram2_run32 : Option (Grid 12) := box12906_12_gram2_run32Rows.map Grid.ofRows
private theorem box12906_12_gram2_run32_eq : (box12906_12_gram2_run0.bind (run row12906Orientation.signs 10 0x8496638460848064406186406130432063108496)) = box12906_12_gram2_run32 := by decide +kernel

private theorem box12906_12_gram2_run : box12906_12_gram1_left.bind (run row12906Orientation.signs 42 0x84966384608480644061864061304320631084966084806440618640613063106084406186406130631084966384608486408496608486408496864084a6864084a6864084a6864084a6864084a6864084a68640) = box12906_12_gram2_run32 :=
  run_from_eq row12906Orientation.signs 32 10 0x84966384608480644061864061304320631084966084806440618640613063106084406186406130631084966384608486408496608486408496864084a6864084a6864084a6864084a6864084a6864084a68640 box12906_12_gram2_run0_eq (box12906_12_gram2_run32_eq)

private def box12906_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram2_run32 0 0 0 4 (57167535857972) false).map Grid.toRows)
private def box12906_12_gram2_left : Option (Grid 12) := box12906_12_gram2_leftRows.map Grid.ofRows
private theorem box12906_12_gram2_left_eq : splitChild? row12906Orientation.signs box12906_12_gram2_run32 0 0 0 4 (57167535857972) false = box12906_12_gram2_left := by decide +kernel

private def box12906_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram2_run32 0 0 0 4 (57167535857972) true).map Grid.toRows)
private def box12906_12_gram2_right : Option (Grid 12) := box12906_12_gram2_rightRows.map Grid.ofRows
private theorem box12906_12_gram2_right_eq : splitChild? row12906Orientation.signs box12906_12_gram2_run32 0 0 0 4 (57167535857972) true = box12906_12_gram2_right := by decide +kernel

private def box12906_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram2_left.bind (run row12906Orientation.signs 3 0x846084304320))).map Grid.toRows)
private def box12906_12_gram3_run0 : Option (Grid 12) := box12906_12_gram3_run0Rows.map Grid.ofRows
private theorem box12906_12_gram3_run0_eq : (box12906_12_gram2_left.bind (run row12906Orientation.signs 3 0x846084304320)) = box12906_12_gram3_run0 := by decide +kernel

private theorem box12906_12_gram3_run : box12906_12_gram2_left.bind (run row12906Orientation.signs 3 0x846084304320) = box12906_12_gram3_run0 :=
  box12906_12_gram3_run0_eq

def box12906_12_gram3 : Tree 12 := .close 3 0x846084304320
private theorem box12906_12_gram3_checked : box12906_12_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram3_run (by decide +kernel)

private def box12906_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram2_right.bind (run row12906Orientation.signs 9 0x408343614061604163406140843061304310))).map Grid.toRows)
private def box12906_12_gram4_run0 : Option (Grid 12) := box12906_12_gram4_run0Rows.map Grid.ofRows
private theorem box12906_12_gram4_run0_eq : (box12906_12_gram2_right.bind (run row12906Orientation.signs 9 0x408343614061604163406140843061304310)) = box12906_12_gram4_run0 := by decide +kernel

private theorem box12906_12_gram4_run : box12906_12_gram2_right.bind (run row12906Orientation.signs 9 0x408343614061604163406140843061304310) = box12906_12_gram4_run0 :=
  box12906_12_gram4_run0_eq

def box12906_12_gram4 : Tree 12 := .close 9 0x408343614061604163406140843061304310
private theorem box12906_12_gram4_checked : box12906_12_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box12906_12_gram4_run (by decide +kernel)

def box12906_12_gram2 : Tree 12 := .split 42 0x84966384608480644061864061304320631084966084806440618640613063106084406186406130631084966384608486408496608486408496864084a6864084a6864084a6864084a6864084a6864084a68640 0 4 (57167535857972) box12906_12_gram3 box12906_12_gram4
private theorem box12906_12_gram2_checked : box12906_12_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12906_12_gram2_run box12906_12_gram2_left_eq box12906_12_gram2_right_eq box12906_12_gram3_checked box12906_12_gram4_checked

private def box12906_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram1_right.bind (run row12906Orientation.signs 7 0x6431634061404310604140314310))).map Grid.toRows)
private def box12906_12_gram5_run0 : Option (Grid 12) := box12906_12_gram5_run0Rows.map Grid.ofRows
private theorem box12906_12_gram5_run0_eq : (box12906_12_gram1_right.bind (run row12906Orientation.signs 7 0x6431634061404310604140314310)) = box12906_12_gram5_run0 := by decide +kernel

private theorem box12906_12_gram5_run : box12906_12_gram1_right.bind (run row12906Orientation.signs 7 0x6431634061404310604140314310) = box12906_12_gram5_run0 :=
  box12906_12_gram5_run0_eq

def box12906_12_gram5 : Tree 12 := .close 7 0x6431634061404310604140314310
private theorem box12906_12_gram5_checked : box12906_12_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_12_gram5_run (by decide +kernel)

def box12906_12_gram1 : Tree 12 := .split 2 0x63806120 0 4 (100648130048530) box12906_12_gram2 box12906_12_gram5
private theorem box12906_12_gram1_checked : box12906_12_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_12_gram1_run box12906_12_gram1_left_eq box12906_12_gram1_right_eq box12906_12_gram2_checked box12906_12_gram5_checked

private def box12906_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_12_gram6_run0 : Option (Grid 12) := box12906_12_gram6_run0Rows.map Grid.ofRows
private theorem box12906_12_gram6_run0_eq : (box12906_12_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_12_gram6_run0 := by decide +kernel

private theorem box12906_12_gram6_run : box12906_12_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_12_gram6_run0 :=
  box12906_12_gram6_run0_eq

private def box12906_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram6_run0 0 0 0 4 (100648130048530) false).map Grid.toRows)
private def box12906_12_gram6_left : Option (Grid 12) := box12906_12_gram6_leftRows.map Grid.ofRows
private theorem box12906_12_gram6_left_eq : splitChild? row12906Orientation.signs box12906_12_gram6_run0 0 0 0 4 (100648130048530) false = box12906_12_gram6_left := by decide +kernel

private def box12906_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram6_run0 0 0 0 4 (100648130048530) true).map Grid.toRows)
private def box12906_12_gram6_right : Option (Grid 12) := box12906_12_gram6_rightRows.map Grid.ofRows
private theorem box12906_12_gram6_right_eq : splitChild? row12906Orientation.signs box12906_12_gram6_run0 0 0 0 4 (100648130048530) true = box12906_12_gram6_right := by decide +kernel

private theorem box12906_12_gram7_run : box12906_12_gram6_left.bind (run row12906Orientation.signs 0 0x0) = box12906_12_gram6_left :=
  run_from_zero row12906Orientation.signs 0 box12906_12_gram6_left

private def box12906_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram6_left 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box12906_12_gram7_left : Option (Grid 12) := box12906_12_gram7_leftRows.map Grid.ofRows
private theorem box12906_12_gram7_left_eq : splitChild? row12906Orientation.signs box12906_12_gram6_left 0 0 0 6 (163089952817594) false = box12906_12_gram7_left := by decide +kernel

private def box12906_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram6_left 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box12906_12_gram7_right : Option (Grid 12) := box12906_12_gram7_rightRows.map Grid.ofRows
private theorem box12906_12_gram7_right_eq : splitChild? row12906Orientation.signs box12906_12_gram6_left 0 0 0 6 (163089952817594) true = box12906_12_gram7_right := by decide +kernel

private def box12906_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram7_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_12_gram8_run0 : Option (Grid 12) := box12906_12_gram8_run0Rows.map Grid.ofRows
private theorem box12906_12_gram8_run0_eq : (box12906_12_gram7_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_12_gram8_run0 := by decide +kernel

private theorem box12906_12_gram8_run : box12906_12_gram7_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_12_gram8_run0 :=
  box12906_12_gram8_run0_eq

private def box12906_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram8_run0 0 0 0 4 (63618145766494) false).map Grid.toRows)
private def box12906_12_gram8_left : Option (Grid 12) := box12906_12_gram8_leftRows.map Grid.ofRows
private theorem box12906_12_gram8_left_eq : splitChild? row12906Orientation.signs box12906_12_gram8_run0 0 0 0 4 (63618145766494) false = box12906_12_gram8_left := by decide +kernel

private def box12906_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram8_run0 0 0 0 4 (63618145766494) true).map Grid.toRows)
private def box12906_12_gram8_right : Option (Grid 12) := box12906_12_gram8_rightRows.map Grid.ofRows
private theorem box12906_12_gram8_right_eq : splitChild? row12906Orientation.signs box12906_12_gram8_run0 0 0 0 4 (63618145766494) true = box12906_12_gram8_right := by decide +kernel

private def box12906_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram8_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_12_gram9_run0 : Option (Grid 12) := box12906_12_gram9_run0Rows.map Grid.ofRows
private theorem box12906_12_gram9_run0_eq : (box12906_12_gram8_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_12_gram9_run0 := by decide +kernel

private theorem box12906_12_gram9_run : box12906_12_gram8_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_12_gram9_run0 :=
  box12906_12_gram9_run0_eq

def box12906_12_gram9 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_12_gram9_checked : box12906_12_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram9_run (by decide +kernel)

private def box12906_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram8_right.bind (run row12906Orientation.signs 32 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a19491645164426371632163406360435142613276a143613261632121305320612042103210619491644263216332613240614021402130612032104263914332402140213093644263634032404310))).map Grid.toRows)
private def box12906_12_gram10_run0 : Option (Grid 12) := box12906_12_gram10_run0Rows.map Grid.ofRows
private theorem box12906_12_gram10_run0_eq : (box12906_12_gram8_right.bind (run row12906Orientation.signs 32 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a19491645164426371632163406360435142613276a143613261632121305320612042103210619491644263216332613240614021402130612032104263914332402140213093644263634032404310)) = box12906_12_gram10_run0 := by decide +kernel

private def box12906_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram10_run0.bind (run row12906Orientation.signs 25 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a1949164516442637163216340636043))).map Grid.toRows)
private def box12906_12_gram10_run32 : Option (Grid 12) := box12906_12_gram10_run32Rows.map Grid.ofRows
private theorem box12906_12_gram10_run32_eq : (box12906_12_gram10_run0.bind (run row12906Orientation.signs 25 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a1949164516442637163216340636043)) = box12906_12_gram10_run32 := by decide +kernel

private theorem box12906_12_gram10_run : box12906_12_gram8_right.bind (run row12906Orientation.signs 57 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a19491645164426371632163406360435142613276a143613261632121305320612042103210619491644263216332613240614021402130612032104263914332402140213093644263634032404310) = box12906_12_gram10_run32 :=
  run_from_eq row12906Orientation.signs 32 25 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a19491645164426371632163406360435142613276a143613261632121305320612042103210619491644263216332613240614021402130612032104263914332402140213093644263634032404310 box12906_12_gram10_run0_eq (box12906_12_gram10_run32_eq)

def box12906_12_gram10 : Tree 12 := .close 57 0x427575a4a564746372634263a543534276a1a3614361652163216340213061203210a19491645164426371632163406360435142613276a143613261632121305320612042103210619491644263216332613240614021402130612032104263914332402140213093644263634032404310
private theorem box12906_12_gram10_checked : box12906_12_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12906_12_gram10_run (by decide +kernel)

def box12906_12_gram8 : Tree 12 := .split 2 0x63808640 0 4 (63618145766494) box12906_12_gram9 box12906_12_gram10
private theorem box12906_12_gram8_checked : box12906_12_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box12906_12_gram8_run box12906_12_gram8_left_eq box12906_12_gram8_right_eq box12906_12_gram9_checked box12906_12_gram10_checked

private def box12906_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram7_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_12_gram11_run0 : Option (Grid 12) := box12906_12_gram11_run0Rows.map Grid.ofRows
private theorem box12906_12_gram11_run0_eq : (box12906_12_gram7_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_12_gram11_run0 := by decide +kernel

private theorem box12906_12_gram11_run : box12906_12_gram7_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_12_gram11_run0 :=
  box12906_12_gram11_run0_eq

private def box12906_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram11_run0 0 0 0 4 (63618145766494) false).map Grid.toRows)
private def box12906_12_gram11_left : Option (Grid 12) := box12906_12_gram11_leftRows.map Grid.ofRows
private theorem box12906_12_gram11_left_eq : splitChild? row12906Orientation.signs box12906_12_gram11_run0 0 0 0 4 (63618145766494) false = box12906_12_gram11_left := by decide +kernel

private def box12906_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram11_run0 0 0 0 4 (63618145766494) true).map Grid.toRows)
private def box12906_12_gram11_right : Option (Grid 12) := box12906_12_gram11_rightRows.map Grid.ofRows
private theorem box12906_12_gram11_right_eq : splitChild? row12906Orientation.signs box12906_12_gram11_run0 0 0 0 4 (63618145766494) true = box12906_12_gram11_right := by decide +kernel

private def box12906_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram11_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320))).map Grid.toRows)
private def box12906_12_gram12_run0 : Option (Grid 12) := box12906_12_gram12_run0Rows.map Grid.ofRows
private theorem box12906_12_gram12_run0_eq : (box12906_12_gram11_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320)) = box12906_12_gram12_run0 := by decide +kernel

private theorem box12906_12_gram12_run : box12906_12_gram11_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320) = box12906_12_gram12_run0 :=
  box12906_12_gram12_run0_eq

def box12906_12_gram12 : Tree 12 := .close 8 0x42104263634021303210639421404320
private theorem box12906_12_gram12_checked : box12906_12_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram12_run (by decide +kernel)

private def box12906_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram11_right.bind (run row12906Orientation.signs 5 0x63405320639432404310))).map Grid.toRows)
private def box12906_12_gram13_run0 : Option (Grid 12) := box12906_12_gram13_run0Rows.map Grid.ofRows
private theorem box12906_12_gram13_run0_eq : (box12906_12_gram11_right.bind (run row12906Orientation.signs 5 0x63405320639432404310)) = box12906_12_gram13_run0 := by decide +kernel

private theorem box12906_12_gram13_run : box12906_12_gram11_right.bind (run row12906Orientation.signs 5 0x63405320639432404310) = box12906_12_gram13_run0 :=
  box12906_12_gram13_run0_eq

private def box12906_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram13_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box12906_12_gram13_left : Option (Grid 12) := box12906_12_gram13_leftRows.map Grid.ofRows
private theorem box12906_12_gram13_left_eq : splitChild? row12906Orientation.signs box12906_12_gram13_run0 0 0 0 6 (185840251373117) false = box12906_12_gram13_left := by decide +kernel

private def box12906_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram13_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box12906_12_gram13_right : Option (Grid 12) := box12906_12_gram13_rightRows.map Grid.ofRows
private theorem box12906_12_gram13_right_eq : splitChild? row12906Orientation.signs box12906_12_gram13_run0 0 0 0 6 (185840251373117) true = box12906_12_gram13_right := by decide +kernel

private def box12906_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram13_left.bind (run row12906Orientation.signs 32 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a1214021304320321042637163613276a1214021304320321042636132214021304320321042632140213043203210426332402140213090a6a0644263a06263406130))).map Grid.toRows)
private def box12906_12_gram14_run0 : Option (Grid 12) := box12906_12_gram14_run0Rows.map Grid.ofRows
private theorem box12906_12_gram14_run0_eq : (box12906_12_gram13_left.bind (run row12906Orientation.signs 32 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a1214021304320321042637163613276a1214021304320321042636132214021304320321042632140213043203210426332402140213090a6a0644263a06263406130)) = box12906_12_gram14_run0 := by decide +kernel

private def box12906_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram14_run0.bind (run row12906Orientation.signs 32 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a12140))).map Grid.toRows)
private def box12906_12_gram14_run32 : Option (Grid 12) := box12906_12_gram14_run32Rows.map Grid.ofRows
private theorem box12906_12_gram14_run32_eq : (box12906_12_gram14_run0.bind (run row12906Orientation.signs 32 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a12140)) = box12906_12_gram14_run32 := by decide +kernel

private def box12906_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram14_run32.bind (run row12906Orientation.signs 14 0x53b7a36475902140213043203210b3a8a36442635042703221407230))).map Grid.toRows)
private def box12906_12_gram14_run64 : Option (Grid 12) := box12906_12_gram14_run64Rows.map Grid.ofRows
private theorem box12906_12_gram14_run64_eq : (box12906_12_gram14_run32.bind (run row12906Orientation.signs 14 0x53b7a36475902140213043203210b3a8a36442635042703221407230)) = box12906_12_gram14_run64 := by decide +kernel

private theorem box12906_12_gram14_run : box12906_12_gram13_left.bind (run row12906Orientation.signs 78 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a1214021304320321042637163613276a1214021304320321042636132214021304320321042632140213043203210426332402140213090a6a0644263a06263406130) = box12906_12_gram14_run64 :=
  run_from_eq row12906Orientation.signs 32 46 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a1214021304320321042637163613276a1214021304320321042636132214021304320321042632140213043203210426332402140213090a6a0644263a06263406130 box12906_12_gram14_run0_eq (run_from_eq row12906Orientation.signs 32 14 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a12140 box12906_12_gram14_run32_eq (box12906_12_gram14_run64_eq))

private def box12906_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram14_run64 0 0 0 4 (82269466926046) false).map Grid.toRows)
private def box12906_12_gram14_left : Option (Grid 12) := box12906_12_gram14_leftRows.map Grid.ofRows
private theorem box12906_12_gram14_left_eq : splitChild? row12906Orientation.signs box12906_12_gram14_run64 0 0 0 4 (82269466926046) false = box12906_12_gram14_left := by decide +kernel

private def box12906_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram14_run64 0 0 0 4 (82269466926046) true).map Grid.toRows)
private def box12906_12_gram14_right : Option (Grid 12) := box12906_12_gram14_rightRows.map Grid.ofRows
private theorem box12906_12_gram14_right_eq : splitChild? row12906Orientation.signs box12906_12_gram14_run64 0 0 0 4 (82269466926046) true = box12906_12_gram14_right := by decide +kernel

private def box12906_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram14_left.bind (run row12906Orientation.signs 3 0x403143203210))).map Grid.toRows)
private def box12906_12_gram15_run0 : Option (Grid 12) := box12906_12_gram15_run0Rows.map Grid.ofRows
private theorem box12906_12_gram15_run0_eq : (box12906_12_gram14_left.bind (run row12906Orientation.signs 3 0x403143203210)) = box12906_12_gram15_run0 := by decide +kernel

private theorem box12906_12_gram15_run : box12906_12_gram14_left.bind (run row12906Orientation.signs 3 0x403143203210) = box12906_12_gram15_run0 :=
  box12906_12_gram15_run0_eq

def box12906_12_gram15 : Tree 12 := .close 3 0x403143203210
private theorem box12906_12_gram15_checked : box12906_12_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram15_run (by decide +kernel)

private def box12906_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram14_right.bind (run row12906Orientation.signs 31 0x53b8b39885b7b38787b5b97595a485a475a4a56453647463653276a187908490321053a7a564a364936490647163a5436532634053403240214043104210))).map Grid.toRows)
private def box12906_12_gram16_run0 : Option (Grid 12) := box12906_12_gram16_run0Rows.map Grid.ofRows
private theorem box12906_12_gram16_run0_eq : (box12906_12_gram14_right.bind (run row12906Orientation.signs 31 0x53b8b39885b7b38787b5b97595a485a475a4a56453647463653276a187908490321053a7a564a364936490647163a5436532634053403240214043104210)) = box12906_12_gram16_run0 := by decide +kernel

private theorem box12906_12_gram16_run : box12906_12_gram14_right.bind (run row12906Orientation.signs 31 0x53b8b39885b7b38787b5b97595a485a475a4a56453647463653276a187908490321053a7a564a364936490647163a5436532634053403240214043104210) = box12906_12_gram16_run0 :=
  box12906_12_gram16_run0_eq

def box12906_12_gram16 : Tree 12 := .close 31 0x53b8b39885b7b38787b5b97595a485a475a4a56453647463653276a187908490321053a7a564a364936490647163a5436532634053403240214043104210
private theorem box12906_12_gram16_checked : box12906_12_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12906_12_gram16_run (by decide +kernel)

def box12906_12_gram14 : Tree 12 := .split 78 0x53b7a36475902140213043203210b3a8a364426350427032214072302130432042103210709572634263504276a17590214021304320421032109064426371636132703276a121402130432032107263426371635042613276a1214021304320321042637163613276a1214021304320321042636132214021304320321042632140213043203210426332402140213090a6a0644263a06263406130 0 4 (82269466926046) box12906_12_gram15 box12906_12_gram16
private theorem box12906_12_gram14_checked : box12906_12_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12906_12_gram14_run box12906_12_gram14_left_eq box12906_12_gram14_right_eq box12906_12_gram15_checked box12906_12_gram16_checked

private def box12906_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram13_right.bind (run row12906Orientation.signs 14 0x6592213092a6a2633240421021303240421021303240a36442636320))).map Grid.toRows)
private def box12906_12_gram17_run0 : Option (Grid 12) := box12906_12_gram17_run0Rows.map Grid.ofRows
private theorem box12906_12_gram17_run0_eq : (box12906_12_gram13_right.bind (run row12906Orientation.signs 14 0x6592213092a6a2633240421021303240421021303240a36442636320)) = box12906_12_gram17_run0 := by decide +kernel

private theorem box12906_12_gram17_run : box12906_12_gram13_right.bind (run row12906Orientation.signs 14 0x6592213092a6a2633240421021303240421021303240a36442636320) = box12906_12_gram17_run0 :=
  box12906_12_gram17_run0_eq

private def box12906_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram17_run0 0 0 0 4 (82133137907512) false).map Grid.toRows)
private def box12906_12_gram17_left : Option (Grid 12) := box12906_12_gram17_leftRows.map Grid.ofRows
private theorem box12906_12_gram17_left_eq : splitChild? row12906Orientation.signs box12906_12_gram17_run0 0 0 0 4 (82133137907512) false = box12906_12_gram17_left := by decide +kernel

private def box12906_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram17_run0 0 0 0 4 (82133137907512) true).map Grid.toRows)
private def box12906_12_gram17_right : Option (Grid 12) := box12906_12_gram17_rightRows.map Grid.ofRows
private theorem box12906_12_gram17_right_eq : splitChild? row12906Orientation.signs box12906_12_gram17_run0 0 0 0 4 (82133137907512) true = box12906_12_gram17_right := by decide +kernel

private def box12906_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram17_left.bind (run row12906Orientation.signs 31 0x32a7729595a475a4a564a364a264926472547463a2634263a5435342653276a16340534032404320a3645364426361326032634032406140214043104210))).map Grid.toRows)
private def box12906_12_gram18_run0 : Option (Grid 12) := box12906_12_gram18_run0Rows.map Grid.ofRows
private theorem box12906_12_gram18_run0_eq : (box12906_12_gram17_left.bind (run row12906Orientation.signs 31 0x32a7729595a475a4a564a364a264926472547463a2634263a5435342653276a16340534032404320a3645364426361326032634032406140214043104210)) = box12906_12_gram18_run0 := by decide +kernel

private theorem box12906_12_gram18_run : box12906_12_gram17_left.bind (run row12906Orientation.signs 31 0x32a7729595a475a4a564a364a264926472547463a2634263a5435342653276a16340534032404320a3645364426361326032634032406140214043104210) = box12906_12_gram18_run0 :=
  box12906_12_gram18_run0_eq

def box12906_12_gram18 : Tree 12 := .close 31 0x32a7729595a475a4a564a364a264926472547463a2634263a5435342653276a16340534032404320a3645364426361326032634032406140214043104210
private theorem box12906_12_gram18_checked : box12906_12_gram18.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram18_run (by decide +kernel)

private def box12906_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram17_right.bind (run row12906Orientation.signs 32 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a543759053405062653253a7a543759053405062653232402130421053a7a5437590534032402130421070a3506232402130a394a3649364a064906442639043a0626340324043104210))).map Grid.toRows)
private def box12906_12_gram19_run0 : Option (Grid 12) := box12906_12_gram19_run0Rows.map Grid.ofRows
private theorem box12906_12_gram19_run0_eq : (box12906_12_gram17_right.bind (run row12906Orientation.signs 32 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a543759053405062653253a7a543759053405062653232402130421053a7a5437590534032402130421070a3506232402130a394a3649364a064906442639043a0626340324043104210)) = box12906_12_gram19_run0 := by decide +kernel

private def box12906_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram19_run0.bind (run row12906Orientation.signs 21 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a5437590534050626532))).map Grid.toRows)
private def box12906_12_gram19_run32 : Option (Grid 12) := box12906_12_gram19_run32Rows.map Grid.ofRows
private theorem box12906_12_gram19_run32_eq : (box12906_12_gram19_run0.bind (run row12906Orientation.signs 21 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a5437590534050626532)) = box12906_12_gram19_run32 := by decide +kernel

private theorem box12906_12_gram19_run : box12906_12_gram17_right.bind (run row12906Orientation.signs 53 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a543759053405062653253a7a543759053405062653232402130421053a7a5437590534032402130421070a3506232402130a394a3649364a064906442639043a0626340324043104210) = box12906_12_gram19_run32 :=
  run_from_eq row12906Orientation.signs 32 21 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a543759053405062653253a7a543759053405062653232402130421053a7a5437590534032402130421070a3506232402130a394a3649364a064906442639043a0626340324043104210 box12906_12_gram19_run0_eq (box12906_12_gram19_run32_eq)

private def box12906_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram19_run32 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box12906_12_gram19_left : Option (Grid 12) := box12906_12_gram19_leftRows.map Grid.ofRows
private theorem box12906_12_gram19_left_eq : splitChild? row12906Orientation.signs box12906_12_gram19_run32 0 0 0 6 (197215400650878) false = box12906_12_gram19_left := by decide +kernel

private def box12906_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram19_run32 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box12906_12_gram19_right : Option (Grid 12) := box12906_12_gram19_rightRows.map Grid.ofRows
private theorem box12906_12_gram19_right_eq : splitChild? row12906Orientation.signs box12906_12_gram19_run32 0 0 0 6 (197215400650878) true = box12906_12_gram19_right := by decide +kernel

private def box12906_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram19_left.bind (run row12906Orientation.signs 16 0x2064425353a775a4a564a3647463a543653276a1634053403240614061304210))).map Grid.toRows)
private def box12906_12_gram20_run0 : Option (Grid 12) := box12906_12_gram20_run0Rows.map Grid.ofRows
private theorem box12906_12_gram20_run0_eq : (box12906_12_gram19_left.bind (run row12906Orientation.signs 16 0x2064425353a775a4a564a3647463a543653276a1634053403240614061304210)) = box12906_12_gram20_run0 := by decide +kernel

private theorem box12906_12_gram20_run : box12906_12_gram19_left.bind (run row12906Orientation.signs 16 0x2064425353a775a4a564a3647463a543653276a1634053403240614061304210) = box12906_12_gram20_run0 :=
  box12906_12_gram20_run0_eq

def box12906_12_gram20 : Tree 12 := .close 16 0x2064425353a775a4a564a3647463a543653276a1634053403240614061304210
private theorem box12906_12_gram20_checked : box12906_12_gram20.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram20_run (by decide +kernel)

private def box12906_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram19_right.bind (run row12906Orientation.signs 13 0x2064425353a775a4a5647463653276a15397a364936461306320))).map Grid.toRows)
private def box12906_12_gram21_run0 : Option (Grid 12) := box12906_12_gram21_run0Rows.map Grid.ofRows
private theorem box12906_12_gram21_run0_eq : (box12906_12_gram19_right.bind (run row12906Orientation.signs 13 0x2064425353a775a4a5647463653276a15397a364936461306320)) = box12906_12_gram21_run0 := by decide +kernel

private theorem box12906_12_gram21_run : box12906_12_gram19_right.bind (run row12906Orientation.signs 13 0x2064425353a775a4a5647463653276a15397a364936461306320) = box12906_12_gram21_run0 :=
  box12906_12_gram21_run0_eq

def box12906_12_gram21 : Tree 12 := .close 13 0x2064425353a775a4a5647463653276a15397a364936461306320
private theorem box12906_12_gram21_checked : box12906_12_gram21.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12906_12_gram21_run (by decide +kernel)

def box12906_12_gram19 : Tree 12 := .split 53 0x53a7a543506265327590534032402130421053a7956450626532759053a79564a543759053405062653253a7a543759053405062653232402130421053a7a5437590534032402130421070a3506232402130a394a3649364a064906442639043a0626340324043104210 0 6 (197215400650878) box12906_12_gram20 box12906_12_gram21
private theorem box12906_12_gram19_checked : box12906_12_gram19.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box12906_12_gram19_run box12906_12_gram19_left_eq box12906_12_gram19_right_eq box12906_12_gram20_checked box12906_12_gram21_checked

def box12906_12_gram17 : Tree 12 := .split 14 0x6592213092a6a2633240421021303240421021303240a36442636320 0 4 (82133137907512) box12906_12_gram18 box12906_12_gram19
private theorem box12906_12_gram17_checked : box12906_12_gram17.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12906_12_gram17_run box12906_12_gram17_left_eq box12906_12_gram17_right_eq box12906_12_gram18_checked box12906_12_gram19_checked

def box12906_12_gram13 : Tree 12 := .split 5 0x63405320639432404310 0 6 (185840251373117) box12906_12_gram14 box12906_12_gram17
private theorem box12906_12_gram13_checked : box12906_12_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box12906_12_gram13_run box12906_12_gram13_left_eq box12906_12_gram13_right_eq box12906_12_gram14_checked box12906_12_gram17_checked

def box12906_12_gram11 : Tree 12 := .split 2 0x50626320 0 4 (63618145766494) box12906_12_gram12 box12906_12_gram13
private theorem box12906_12_gram11_checked : box12906_12_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12906_12_gram11_run box12906_12_gram11_left_eq box12906_12_gram11_right_eq box12906_12_gram12_checked box12906_12_gram13_checked

def box12906_12_gram7 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box12906_12_gram8 box12906_12_gram11
private theorem box12906_12_gram7_checked : box12906_12_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box12906_12_gram7_run box12906_12_gram7_left_eq box12906_12_gram7_right_eq box12906_12_gram8_checked box12906_12_gram11_checked

private def box12906_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram6_right.bind (run row12906Orientation.signs 32 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130431042106394516442636143904140319340634032402130431042106194a0644263914390414031634032402130431063949143934140313240431040314310))).map Grid.toRows)
private def box12906_12_gram22_run0 : Option (Grid 12) := box12906_12_gram22_run0Rows.map Grid.ofRows
private theorem box12906_12_gram22_run0_eq : (box12906_12_gram6_right.bind (run row12906Orientation.signs 32 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130431042106394516442636143904140319340634032402130431042106194a0644263914390414031634032402130431063949143934140313240431040314310)) = box12906_12_gram22_run0 := by decide +kernel

private def box12906_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram22_run0.bind (run row12906Orientation.signs 32 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130))).map Grid.toRows)
private def box12906_12_gram22_run32 : Option (Grid 12) := box12906_12_gram22_run32Rows.map Grid.ofRows
private theorem box12906_12_gram22_run32_eq : (box12906_12_gram22_run0.bind (run row12906Orientation.signs 32 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130)) = box12906_12_gram22_run32 := by decide +kernel

private def box12906_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram22_run32.bind (run row12906Orientation.signs 12 0x53a7a3944263a54350424031759093406340534032404210))).map Grid.toRows)
private def box12906_12_gram22_run64 : Option (Grid 12) := box12906_12_gram22_run64Rows.map Grid.ofRows
private theorem box12906_12_gram22_run64_eq : (box12906_12_gram22_run32.bind (run row12906Orientation.signs 12 0x53a7a3944263a54350424031759093406340534032404210)) = box12906_12_gram22_run64 := by decide +kernel

private theorem box12906_12_gram22_run : box12906_12_gram6_right.bind (run row12906Orientation.signs 76 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130431042106394516442636143904140319340634032402130431042106194a0644263914390414031634032402130431063949143934140313240431040314310) = box12906_12_gram22_run64 :=
  run_from_eq row12906Orientation.signs 32 44 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130431042106394516442636143904140319340634032402130431042106194a0644263914390414031634032402130431063949143934140313240431040314310 box12906_12_gram22_run0_eq (run_from_eq row12906Orientation.signs 32 12 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130 box12906_12_gram22_run32_eq (box12906_12_gram22_run64_eq))

private def box12906_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram22_run64 0 0 0 6 (171320616417848) false).map Grid.toRows)
private def box12906_12_gram22_left : Option (Grid 12) := box12906_12_gram22_leftRows.map Grid.ofRows
private theorem box12906_12_gram22_left_eq : splitChild? row12906Orientation.signs box12906_12_gram22_run64 0 0 0 6 (171320616417848) false = box12906_12_gram22_left := by decide +kernel

private def box12906_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_12_gram22_run64 0 0 0 6 (171320616417848) true).map Grid.toRows)
private def box12906_12_gram22_right : Option (Grid 12) := box12906_12_gram22_rightRows.map Grid.ofRows
private theorem box12906_12_gram22_right_eq : splitChild? row12906Orientation.signs box12906_12_gram22_run64 0 0 0 6 (171320616417848) true = box12906_12_gram22_right := by decide +kernel

private def box12906_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram22_left.bind (run row12906Orientation.signs 16 0x5432324053a775a4a56474634263a54376a16521634053406140514021402130))).map Grid.toRows)
private def box12906_12_gram23_run0 : Option (Grid 12) := box12906_12_gram23_run0Rows.map Grid.ofRows
private theorem box12906_12_gram23_run0_eq : (box12906_12_gram22_left.bind (run row12906Orientation.signs 16 0x5432324053a775a4a56474634263a54376a16521634053406140514021402130)) = box12906_12_gram23_run0 := by decide +kernel

private theorem box12906_12_gram23_run : box12906_12_gram22_left.bind (run row12906Orientation.signs 16 0x5432324053a775a4a56474634263a54376a16521634053406140514021402130) = box12906_12_gram23_run0 :=
  box12906_12_gram23_run0_eq

def box12906_12_gram23 : Tree 12 := .close 16 0x5432324053a775a4a56474634263a54376a16521634053406140514021402130
private theorem box12906_12_gram23_checked : box12906_12_gram23.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box12906_12_gram23_run (by decide +kernel)

private def box12906_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_12_gram22_right.bind (run row12906Orientation.signs 18 0x2064425353a775a4a5647463653276a153a7a394a5649364a54365327590534061406320))).map Grid.toRows)
private def box12906_12_gram24_run0 : Option (Grid 12) := box12906_12_gram24_run0Rows.map Grid.ofRows
private theorem box12906_12_gram24_run0_eq : (box12906_12_gram22_right.bind (run row12906Orientation.signs 18 0x2064425353a775a4a5647463653276a153a7a394a5649364a54365327590534061406320)) = box12906_12_gram24_run0 := by decide +kernel

private theorem box12906_12_gram24_run : box12906_12_gram22_right.bind (run row12906Orientation.signs 18 0x2064425353a775a4a5647463653276a153a7a394a5649364a54365327590534061406320) = box12906_12_gram24_run0 :=
  box12906_12_gram24_run0_eq

def box12906_12_gram24 : Tree 12 := .close 18 0x2064425353a775a4a5647463653276a153a7a394a5649364a54365327590534061406320
private theorem box12906_12_gram24_checked : box12906_12_gram24.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box12906_12_gram24_run (by decide +kernel)

def box12906_12_gram22 : Tree 12 := .split 76 0x53a7a3944263a5435042403175909340634053403240421070a3426350422130532043104210a3946394a0946094936490644263904140319340634032402130431042106394426390435062904140319340634032402130431042106394516442636143904140319340634032402130431042106194a0644263914390414031634032402130431063949143934140313240431040314310 0 6 (171320616417848) box12906_12_gram23 box12906_12_gram24
private theorem box12906_12_gram22_checked : box12906_12_gram22.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12906_12_gram22_run box12906_12_gram22_left_eq box12906_12_gram22_right_eq box12906_12_gram23_checked box12906_12_gram24_checked

def box12906_12_gram6 : Tree 12 := .split 1 0x6320 0 4 (100648130048530) box12906_12_gram7 box12906_12_gram22
private theorem box12906_12_gram6_checked : box12906_12_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_12_gram6_run box12906_12_gram6_left_eq box12906_12_gram6_right_eq box12906_12_gram7_checked box12906_12_gram22_checked

def box12906_12_gram0 : Tree 12 := .split 15 0x42a992a6a29665922130321092a6a29640312130321061a4a56492642130 0 6 (117589355706549) box12906_12_gram1 box12906_12_gram6
private theorem box12906_12_gram0_checked : box12906_12_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_12_start = true :=
  Tree.checkToFrom_split_eq box12906_12_gram0_run box12906_12_gram0_left_eq box12906_12_gram0_right_eq box12906_12_gram1_checked box12906_12_gram6_checked

def box12906_12 : CoherenceTree 12 := .box box12906_12_gram0

theorem box12906_12_checked : box12906_12.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12906_12_gram0)
    box12906_12_start_eq box12906_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
