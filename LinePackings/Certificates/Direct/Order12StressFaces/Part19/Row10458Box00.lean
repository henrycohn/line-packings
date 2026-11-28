module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box10458_0_start : Option (Grid 12) := box10458_0_startRows.map Grid.ofRows
private theorem box10458_0_start_eq : (some (angleStart row10458Pattern row10458Cuts (203787883138514, 204526754952379))) = box10458_0_start := by decide +kernel

private def box10458_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_start.bind (run row10458Orientation.signs 7 0x8296213086ba4297429692763270))).map Grid.toRows)
private def box10458_0_gram0_run0 : Option (Grid 12) := box10458_0_gram0_run0Rows.map Grid.ofRows
private theorem box10458_0_gram0_run0_eq : (box10458_0_start.bind (run row10458Orientation.signs 7 0x8296213086ba4297429692763270)) = box10458_0_gram0_run0 := by decide +kernel

private theorem box10458_0_gram0_run : box10458_0_start.bind (run row10458Orientation.signs 7 0x8296213086ba4297429692763270) = box10458_0_gram0_run0 :=
  box10458_0_gram0_run0_eq

private def box10458_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_0_gram0_run0 0 0 3 9 (-111028784400403) false).map Grid.toRows)
private def box10458_0_gram0_left : Option (Grid 12) := box10458_0_gram0_leftRows.map Grid.ofRows
private theorem box10458_0_gram0_left_eq : splitChild? row10458Orientation.signs box10458_0_gram0_run0 0 0 3 9 (-111028784400403) false = box10458_0_gram0_left := by decide +kernel

private def box10458_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_0_gram0_run0 0 0 3 9 (-111028784400403) true).map Grid.toRows)
private def box10458_0_gram0_right : Option (Grid 12) := box10458_0_gram0_rightRows.map Grid.ofRows
private theorem box10458_0_gram0_right_eq : splitChild? row10458Orientation.signs box10458_0_gram0_run0 0 0 3 9 (-111028784400403) true = box10458_0_gram0_right := by decide +kernel

private def box10458_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram0_left.bind (run row10458Orientation.signs 3 0x438040314391))).map Grid.toRows)
private def box10458_0_gram1_run0 : Option (Grid 12) := box10458_0_gram1_run0Rows.map Grid.ofRows
private theorem box10458_0_gram1_run0_eq : (box10458_0_gram0_left.bind (run row10458Orientation.signs 3 0x438040314391)) = box10458_0_gram1_run0 := by decide +kernel

private theorem box10458_0_gram1_run : box10458_0_gram0_left.bind (run row10458Orientation.signs 3 0x438040314391) = box10458_0_gram1_run0 :=
  box10458_0_gram1_run0_eq

private def box10458_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_0_gram1_run0 0 0 3 4 (88998715900980) false).map Grid.toRows)
private def box10458_0_gram1_left : Option (Grid 12) := box10458_0_gram1_leftRows.map Grid.ofRows
private theorem box10458_0_gram1_left_eq : splitChild? row10458Orientation.signs box10458_0_gram1_run0 0 0 3 4 (88998715900980) false = box10458_0_gram1_left := by decide +kernel

private def box10458_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_0_gram1_run0 0 0 3 4 (88998715900980) true).map Grid.toRows)
private def box10458_0_gram1_right : Option (Grid 12) := box10458_0_gram1_rightRows.map Grid.ofRows
private theorem box10458_0_gram1_right_eq : splitChild? row10458Orientation.signs box10458_0_gram1_run0 0 0 3 4 (88998715900980) true = box10458_0_gram1_right := by decide +kernel

private def box10458_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram1_left.bind (run row10458Orientation.signs 15 0x8320321021988296927682a4987381437692927142712170874070434031))).map Grid.toRows)
private def box10458_0_gram2_run0 : Option (Grid 12) := box10458_0_gram2_run0Rows.map Grid.ofRows
private theorem box10458_0_gram2_run0_eq : (box10458_0_gram1_left.bind (run row10458Orientation.signs 15 0x8320321021988296927682a4987381437692927142712170874070434031)) = box10458_0_gram2_run0 := by decide +kernel

private theorem box10458_0_gram2_run : box10458_0_gram1_left.bind (run row10458Orientation.signs 15 0x8320321021988296927682a4987381437692927142712170874070434031) = box10458_0_gram2_run0 :=
  box10458_0_gram2_run0_eq

def box10458_0_gram2 : Tree 12 := .close 15 0x8320321021988296927682a4987381437692927142712170874070434031
private theorem box10458_0_gram2_checked : box10458_0_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_0_gram2_run (by decide +kernel)

private def box10458_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram1_right.bind (run row10458Orientation.signs 17 0x31202198329792869374987382738743814387403240431070434031431042104031))).map Grid.toRows)
private def box10458_0_gram3_run0 : Option (Grid 12) := box10458_0_gram3_run0Rows.map Grid.ofRows
private theorem box10458_0_gram3_run0_eq : (box10458_0_gram1_right.bind (run row10458Orientation.signs 17 0x31202198329792869374987382738743814387403240431070434031431042104031)) = box10458_0_gram3_run0 := by decide +kernel

private theorem box10458_0_gram3_run : box10458_0_gram1_right.bind (run row10458Orientation.signs 17 0x31202198329792869374987382738743814387403240431070434031431042104031) = box10458_0_gram3_run0 :=
  box10458_0_gram3_run0_eq

def box10458_0_gram3 : Tree 12 := .close 17 0x31202198329792869374987382738743814387403240431070434031431042104031
private theorem box10458_0_gram3_checked : box10458_0_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box10458_0_gram3_run (by decide +kernel)

def box10458_0_gram1 : Tree 12 := .split 3 0x438040314391 3 4 (88998715900980) box10458_0_gram2 box10458_0_gram3
private theorem box10458_0_gram1_checked : box10458_0_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_0_gram1_run box10458_0_gram1_left_eq box10458_0_gram1_right_eq box10458_0_gram2_checked box10458_0_gram3_checked

private def box10458_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram0_right.bind (run row10458Orientation.signs 29 0x43104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_0_gram4_run0 : Option (Grid 12) := box10458_0_gram4_run0Rows.map Grid.ofRows
private theorem box10458_0_gram4_run0_eq : (box10458_0_gram0_right.bind (run row10458Orientation.signs 29 0x43104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10458_0_gram4_run0 := by decide +kernel

private theorem box10458_0_gram4_run : box10458_0_gram0_right.bind (run row10458Orientation.signs 29 0x43104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10458_0_gram4_run0 :=
  box10458_0_gram4_run0_eq

private def box10458_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_0_gram4_run0 0 0 3 4 (90210618489047) false).map Grid.toRows)
private def box10458_0_gram4_left : Option (Grid 12) := box10458_0_gram4_leftRows.map Grid.ofRows
private theorem box10458_0_gram4_left_eq : splitChild? row10458Orientation.signs box10458_0_gram4_run0 0 0 3 4 (90210618489047) false = box10458_0_gram4_left := by decide +kernel

private def box10458_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_0_gram4_run0 0 0 3 4 (90210618489047) true).map Grid.toRows)
private def box10458_0_gram4_right : Option (Grid 12) := box10458_0_gram4_rightRows.map Grid.ofRows
private theorem box10458_0_gram4_right_eq : splitChild? row10458Orientation.signs box10458_0_gram4_run0 0 0 3 4 (90210618489047) true = box10458_0_gram4_right := by decide +kernel

private def box10458_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram4_left.bind (run row10458Orientation.signs 14 0x8231827032408296429682a498749271427121708740814370434031))).map Grid.toRows)
private def box10458_0_gram5_run0 : Option (Grid 12) := box10458_0_gram5_run0Rows.map Grid.ofRows
private theorem box10458_0_gram5_run0_eq : (box10458_0_gram4_left.bind (run row10458Orientation.signs 14 0x8231827032408296429682a498749271427121708740814370434031)) = box10458_0_gram5_run0 := by decide +kernel

private theorem box10458_0_gram5_run : box10458_0_gram4_left.bind (run row10458Orientation.signs 14 0x8231827032408296429682a498749271427121708740814370434031) = box10458_0_gram5_run0 :=
  box10458_0_gram5_run0_eq

def box10458_0_gram5 : Tree 12 := .close 14 0x8231827032408296429682a498749271427121708740814370434031
private theorem box10458_0_gram5_checked : box10458_0_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_0_gram5_run (by decide +kernel)

private def box10458_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram4_right.bind (run row10458Orientation.signs 32 0x70969086907380437043769260926082906298427642927142808270427021706420431060a882964296928698747183827390738743814380437043a04292714031648042702170874032406420431070434271a04140314310421060a84031))).map Grid.toRows)
private def box10458_0_gram6_run0 : Option (Grid 12) := box10458_0_gram6_run0Rows.map Grid.ofRows
private theorem box10458_0_gram6_run0_eq : (box10458_0_gram4_right.bind (run row10458Orientation.signs 32 0x70969086907380437043769260926082906298427642927142808270427021706420431060a882964296928698747183827390738743814380437043a04292714031648042702170874032406420431070434271a04140314310421060a84031)) = box10458_0_gram6_run0 := by decide +kernel

private def box10458_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_0_gram6_run0.bind (run row10458Orientation.signs 16 0x7096908690738043704376926092608290629842764292714280827042702170))).map Grid.toRows)
private def box10458_0_gram6_run32 : Option (Grid 12) := box10458_0_gram6_run32Rows.map Grid.ofRows
private theorem box10458_0_gram6_run32_eq : (box10458_0_gram6_run0.bind (run row10458Orientation.signs 16 0x7096908690738043704376926092608290629842764292714280827042702170)) = box10458_0_gram6_run32 := by decide +kernel

private theorem box10458_0_gram6_run : box10458_0_gram4_right.bind (run row10458Orientation.signs 48 0x70969086907380437043769260926082906298427642927142808270427021706420431060a882964296928698747183827390738743814380437043a04292714031648042702170874032406420431070434271a04140314310421060a84031) = box10458_0_gram6_run32 :=
  run_from_eq row10458Orientation.signs 32 16 0x70969086907380437043769260926082906298427642927142808270427021706420431060a882964296928698747183827390738743814380437043a04292714031648042702170874032406420431070434271a04140314310421060a84031 box10458_0_gram6_run0_eq (box10458_0_gram6_run32_eq)

def box10458_0_gram6 : Tree 12 := .close 48 0x70969086907380437043769260926082906298427642927142808270427021706420431060a882964296928698747183827390738743814380437043a04292714031648042702170874032406420431070434271a04140314310421060a84031
private theorem box10458_0_gram6_checked : box10458_0_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_0_gram6_run (by decide +kernel)

def box10458_0_gram4 : Tree 12 := .split 29 0x43104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 3 4 (90210618489047) box10458_0_gram5 box10458_0_gram6
private theorem box10458_0_gram4_checked : box10458_0_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_0_gram4_run box10458_0_gram4_left_eq box10458_0_gram4_right_eq box10458_0_gram5_checked box10458_0_gram6_checked

def box10458_0_gram0 : Tree 12 := .split 7 0x8296213086ba4297429692763270 3 9 (-111028784400403) box10458_0_gram1 box10458_0_gram4
private theorem box10458_0_gram0_checked : box10458_0_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_0_start = true :=
  Tree.checkToFrom_split_eq box10458_0_gram0_run box10458_0_gram0_left_eq box10458_0_gram0_right_eq box10458_0_gram1_checked box10458_0_gram4_checked

def box10458_0 : CoherenceTree 12 := .box box10458_0_gram0

theorem box10458_0_checked : box10458_0.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box10458_0_gram0)
    box10458_0_start_eq box10458_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
