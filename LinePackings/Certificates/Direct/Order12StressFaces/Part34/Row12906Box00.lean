module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12906_0_start : Option (Grid 12) := box12906_0_startRows.map Grid.ofRows
private theorem box12906_0_start_eq : (some (angleStart row12906Pattern row12906Cuts (203787883138514, 204157319045446))) = box12906_0_start := by decide +kernel

private def box12906_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_start.bind (run row12906Orientation.signs 8 0x213032102130321021303210213061a4))).map Grid.toRows)
private def box12906_0_gram0_run0 : Option (Grid 12) := box12906_0_gram0_run0Rows.map Grid.ofRows
private theorem box12906_0_gram0_run0_eq : (box12906_0_start.bind (run row12906Orientation.signs 8 0x213032102130321021303210213061a4)) = box12906_0_gram0_run0 := by decide +kernel

private theorem box12906_0_gram0_run : box12906_0_start.bind (run row12906Orientation.signs 8 0x213032102130321021303210213061a4) = box12906_0_gram0_run0 :=
  box12906_0_gram0_run0_eq

private def box12906_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram0_run0 0 0 0 6 (108883598559678) false).map Grid.toRows)
private def box12906_0_gram0_left : Option (Grid 12) := box12906_0_gram0_leftRows.map Grid.ofRows
private theorem box12906_0_gram0_left_eq : splitChild? row12906Orientation.signs box12906_0_gram0_run0 0 0 0 6 (108883598559678) false = box12906_0_gram0_left := by decide +kernel

private def box12906_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram0_run0 0 0 0 6 (108883598559678) true).map Grid.toRows)
private def box12906_0_gram0_right : Option (Grid 12) := box12906_0_gram0_rightRows.map Grid.ofRows
private theorem box12906_0_gram0_right_eq : splitChild? row12906Orientation.signs box12906_0_gram0_run0 0 0 0 6 (108883598559678) true = box12906_0_gram0_right := by decide +kernel

private def box12906_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram0_left.bind (run row12906Orientation.signs 10 0x86a4869484608640406140314371746176a16120))).map Grid.toRows)
private def box12906_0_gram1_run0 : Option (Grid 12) := box12906_0_gram1_run0Rows.map Grid.ofRows
private theorem box12906_0_gram1_run0_eq : (box12906_0_gram0_left.bind (run row12906Orientation.signs 10 0x86a4869484608640406140314371746176a16120)) = box12906_0_gram1_run0 := by decide +kernel

private theorem box12906_0_gram1_run : box12906_0_gram0_left.bind (run row12906Orientation.signs 10 0x86a4869484608640406140314371746176a16120) = box12906_0_gram1_run0 :=
  box12906_0_gram1_run0_eq

def box12906_0_gram1 : Tree 12 := .close 10 0x86a4869484608640406140314371746176a16120
private theorem box12906_0_gram1_checked : box12906_0_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box12906_0_gram1_run (by decide +kernel)

private def box12906_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_0_gram2_run0 : Option (Grid 12) := box12906_0_gram2_run0Rows.map Grid.ofRows
private theorem box12906_0_gram2_run0_eq : (box12906_0_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_0_gram2_run0 := by decide +kernel

private theorem box12906_0_gram2_run : box12906_0_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_0_gram2_run0 :=
  box12906_0_gram2_run0_eq

private def box12906_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram2_run0 0 0 0 4 (92857791537020) false).map Grid.toRows)
private def box12906_0_gram2_left : Option (Grid 12) := box12906_0_gram2_leftRows.map Grid.ofRows
private theorem box12906_0_gram2_left_eq : splitChild? row12906Orientation.signs box12906_0_gram2_run0 0 0 0 4 (92857791537020) false = box12906_0_gram2_left := by decide +kernel

private def box12906_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram2_run0 0 0 0 4 (92857791537020) true).map Grid.toRows)
private def box12906_0_gram2_right : Option (Grid 12) := box12906_0_gram2_rightRows.map Grid.ofRows
private theorem box12906_0_gram2_right_eq : splitChild? row12906Orientation.signs box12906_0_gram2_run0 0 0 0 4 (92857791537020) true = box12906_0_gram2_right := by decide +kernel

private theorem box12906_0_gram3_run : box12906_0_gram2_left.bind (run row12906Orientation.signs 0 0x0) = box12906_0_gram2_left :=
  run_from_zero row12906Orientation.signs 0 box12906_0_gram2_left

private def box12906_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram2_left 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box12906_0_gram3_left : Option (Grid 12) := box12906_0_gram3_leftRows.map Grid.ofRows
private theorem box12906_0_gram3_left_eq : splitChild? row12906Orientation.signs box12906_0_gram2_left 0 0 0 6 (156520458802562) false = box12906_0_gram3_left := by decide +kernel

private def box12906_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram2_left 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box12906_0_gram3_right : Option (Grid 12) := box12906_0_gram3_rightRows.map Grid.ofRows
private theorem box12906_0_gram3_right_eq : splitChild? row12906Orientation.signs box12906_0_gram2_left 0 0 0 6 (156520458802562) true = box12906_0_gram3_right := by decide +kernel

private def box12906_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram3_left.bind (run row12906Orientation.signs 16 0x4210213032606340638086408496864084a6864084a68640432084a642608640))).map Grid.toRows)
private def box12906_0_gram4_run0 : Option (Grid 12) := box12906_0_gram4_run0Rows.map Grid.ofRows
private theorem box12906_0_gram4_run0_eq : (box12906_0_gram3_left.bind (run row12906Orientation.signs 16 0x4210213032606340638086408496864084a6864084a68640432084a642608640)) = box12906_0_gram4_run0 := by decide +kernel

private theorem box12906_0_gram4_run : box12906_0_gram3_left.bind (run row12906Orientation.signs 16 0x4210213032606340638086408496864084a6864084a68640432084a642608640) = box12906_0_gram4_run0 :=
  box12906_0_gram4_run0_eq

private def box12906_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram4_run0 0 0 0 4 (53233834805465) false).map Grid.toRows)
private def box12906_0_gram4_left : Option (Grid 12) := box12906_0_gram4_leftRows.map Grid.ofRows
private theorem box12906_0_gram4_left_eq : splitChild? row12906Orientation.signs box12906_0_gram4_run0 0 0 0 4 (53233834805465) false = box12906_0_gram4_left := by decide +kernel

private def box12906_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram4_run0 0 0 0 4 (53233834805465) true).map Grid.toRows)
private def box12906_0_gram4_right : Option (Grid 12) := box12906_0_gram4_rightRows.map Grid.ofRows
private theorem box12906_0_gram4_right_eq : splitChild? row12906Orientation.signs box12906_0_gram4_run0 0 0 0 4 (53233834805465) true = box12906_0_gram4_right := by decide +kernel

private def box12906_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram4_left.bind (run row12906Orientation.signs 6 0x604360326340324043204210))).map Grid.toRows)
private def box12906_0_gram5_run0 : Option (Grid 12) := box12906_0_gram5_run0Rows.map Grid.ofRows
private theorem box12906_0_gram5_run0_eq : (box12906_0_gram4_left.bind (run row12906Orientation.signs 6 0x604360326340324043204210)) = box12906_0_gram5_run0 := by decide +kernel

private theorem box12906_0_gram5_run : box12906_0_gram4_left.bind (run row12906Orientation.signs 6 0x604360326340324043204210) = box12906_0_gram5_run0 :=
  box12906_0_gram5_run0_eq

def box12906_0_gram5 : Tree 12 := .close 6 0x604360326340324043204210
private theorem box12906_0_gram5_checked : box12906_0_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box12906_0_gram5_run (by decide +kernel)

private def box12906_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram4_right.bind (run row12906Orientation.signs 14 0x42104263326140616041614021406130213042636032634032404310))).map Grid.toRows)
private def box12906_0_gram6_run0 : Option (Grid 12) := box12906_0_gram6_run0Rows.map Grid.ofRows
private theorem box12906_0_gram6_run0_eq : (box12906_0_gram4_right.bind (run row12906Orientation.signs 14 0x42104263326140616041614021406130213042636032634032404310)) = box12906_0_gram6_run0 := by decide +kernel

private theorem box12906_0_gram6_run : box12906_0_gram4_right.bind (run row12906Orientation.signs 14 0x42104263326140616041614021406130213042636032634032404310) = box12906_0_gram6_run0 :=
  box12906_0_gram6_run0_eq

def box12906_0_gram6 : Tree 12 := .close 14 0x42104263326140616041614021406130213042636032634032404310
private theorem box12906_0_gram6_checked : box12906_0_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_0_gram6_run (by decide +kernel)

def box12906_0_gram4 : Tree 12 := .split 16 0x4210213032606340638086408496864084a6864084a68640432084a642608640 0 4 (53233834805465) box12906_0_gram5 box12906_0_gram6
private theorem box12906_0_gram4_checked : box12906_0_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box12906_0_gram4_run box12906_0_gram4_left_eq box12906_0_gram4_right_eq box12906_0_gram5_checked box12906_0_gram6_checked

private def box12906_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram3_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_0_gram7_run0 : Option (Grid 12) := box12906_0_gram7_run0Rows.map Grid.ofRows
private theorem box12906_0_gram7_run0_eq : (box12906_0_gram3_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_0_gram7_run0 := by decide +kernel

private theorem box12906_0_gram7_run : box12906_0_gram3_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_0_gram7_run0 :=
  box12906_0_gram7_run0_eq

private def box12906_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram7_run0 0 0 0 4 (53233834805465) false).map Grid.toRows)
private def box12906_0_gram7_left : Option (Grid 12) := box12906_0_gram7_leftRows.map Grid.ofRows
private theorem box12906_0_gram7_left_eq : splitChild? row12906Orientation.signs box12906_0_gram7_run0 0 0 0 4 (53233834805465) false = box12906_0_gram7_left := by decide +kernel

private def box12906_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_0_gram7_run0 0 0 0 4 (53233834805465) true).map Grid.toRows)
private def box12906_0_gram7_right : Option (Grid 12) := box12906_0_gram7_rightRows.map Grid.ofRows
private theorem box12906_0_gram7_right_eq : splitChild? row12906Orientation.signs box12906_0_gram7_run0 0 0 0 4 (53233834805465) true = box12906_0_gram7_right := by decide +kernel

private def box12906_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram7_left.bind (run row12906Orientation.signs 10 0x4362326163402130432061203210426021404210))).map Grid.toRows)
private def box12906_0_gram8_run0 : Option (Grid 12) := box12906_0_gram8_run0Rows.map Grid.ofRows
private theorem box12906_0_gram8_run0_eq : (box12906_0_gram7_left.bind (run row12906Orientation.signs 10 0x4362326163402130432061203210426021404210)) = box12906_0_gram8_run0 := by decide +kernel

private theorem box12906_0_gram8_run : box12906_0_gram7_left.bind (run row12906Orientation.signs 10 0x4362326163402130432061203210426021404210) = box12906_0_gram8_run0 :=
  box12906_0_gram8_run0_eq

def box12906_0_gram8 : Tree 12 := .close 10 0x4362326163402130432061203210426021404210
private theorem box12906_0_gram8_checked : box12906_0_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12906_0_gram8_run (by decide +kernel)

private def box12906_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram7_right.bind (run row12906Orientation.signs 32 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210a1645164426351426132a261a241632121402130432061204210321072634263659276a121402130612032104263634032402140213063944260324043104210))).map Grid.toRows)
private def box12906_0_gram9_run0 : Option (Grid 12) := box12906_0_gram9_run0Rows.map Grid.ofRows
private theorem box12906_0_gram9_run0_eq : (box12906_0_gram7_right.bind (run row12906Orientation.signs 32 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210a1645164426351426132a261a241632121402130432061204210321072634263659276a121402130612032104263634032402140213063944260324043104210)) = box12906_0_gram9_run0 := by decide +kernel

private def box12906_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram9_run0.bind (run row12906Orientation.signs 18 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210))).map Grid.toRows)
private def box12906_0_gram9_run32 : Option (Grid 12) := box12906_0_gram9_run32Rows.map Grid.ofRows
private theorem box12906_0_gram9_run32_eq : (box12906_0_gram9_run0.bind (run row12906Orientation.signs 18 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210)) = box12906_0_gram9_run32 := by decide +kernel

private theorem box12906_0_gram9_run : box12906_0_gram7_right.bind (run row12906Orientation.signs 50 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210a1645164426351426132a261a241632121402130432061204210321072634263659276a121402130612032104263634032402140213063944260324043104210) = box12906_0_gram9_run32 :=
  run_from_eq row12906Orientation.signs 32 18 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210a1645164426351426132a261a241632121402130432061204210321072634263659276a121402130612032104263634032402140213063944260324043104210 box12906_0_gram9_run0_eq (box12906_0_gram9_run32_eq)

def box12906_0_gram9 : Tree 12 := .close 50 0x427575a4a56472547463426376a172a17561a261a5216521632121402130432042103210a1645164426351426132a261a241632121402130432061204210321072634263659276a121402130612032104263634032402140213063944260324043104210
private theorem box12906_0_gram9_checked : box12906_0_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12906_0_gram9_run (by decide +kernel)

def box12906_0_gram7 : Tree 12 := .split 1 0x6320 0 4 (53233834805465) box12906_0_gram8 box12906_0_gram9
private theorem box12906_0_gram7_checked : box12906_0_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12906_0_gram7_run box12906_0_gram7_left_eq box12906_0_gram7_right_eq box12906_0_gram8_checked box12906_0_gram9_checked

def box12906_0_gram3 : Tree 12 := .split 0 0x0 0 6 (156520458802562) box12906_0_gram4 box12906_0_gram7
private theorem box12906_0_gram3_checked : box12906_0_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12906_0_gram3_run box12906_0_gram3_left_eq box12906_0_gram3_right_eq box12906_0_gram4_checked box12906_0_gram7_checked

private def box12906_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_0_gram2_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_0_gram10_run0 : Option (Grid 12) := box12906_0_gram10_run0Rows.map Grid.ofRows
private theorem box12906_0_gram10_run0_eq : (box12906_0_gram2_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_0_gram10_run0 := by decide +kernel

private theorem box12906_0_gram10_run : box12906_0_gram2_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_0_gram10_run0 :=
  box12906_0_gram10_run0_eq

def box12906_0_gram10 : Tree 12 := .close 1 0x3041
private theorem box12906_0_gram10_checked : box12906_0_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12906_0_gram10_run (by decide +kernel)

def box12906_0_gram2 : Tree 12 := .split 1 0x6320 0 4 (92857791537020) box12906_0_gram3 box12906_0_gram10
private theorem box12906_0_gram2_checked : box12906_0_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_0_gram2_run box12906_0_gram2_left_eq box12906_0_gram2_right_eq box12906_0_gram3_checked box12906_0_gram10_checked

def box12906_0_gram0 : Tree 12 := .split 8 0x213032102130321021303210213061a4 0 6 (108883598559678) box12906_0_gram1 box12906_0_gram2
private theorem box12906_0_gram0_checked : box12906_0_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_0_start = true :=
  Tree.checkToFrom_split_eq box12906_0_gram0_run box12906_0_gram0_left_eq box12906_0_gram0_right_eq box12906_0_gram1_checked box12906_0_gram2_checked

def box12906_0 : CoherenceTree 12 := .box box12906_0_gram0

theorem box12906_0_checked : box12906_0.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12906_0_gram0)
    box12906_0_start_eq box12906_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
