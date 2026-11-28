module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box5617_0_start : Option (Grid 12) := box5617_0_startRows.map Grid.ofRows
private theorem box5617_0_start_eq : (some (angleStart row5617Pattern row5617Cuts (203787883138514, 204526754952379))) = box5617_0_start := by decide +kernel

private def box5617_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_start.bind (run row5617Orientation.signs 8 0x32612130321032612130321093b7b387826332612130321032612130a1203210a0638743714360324371326121303210a073326121303210))).map Grid.toRows)
private def box5617_0_gram0_run0 : Option (Grid 12) := box5617_0_gram0_run0Rows.map Grid.ofRows
private theorem box5617_0_gram0_run0_eq : (box5617_0_start.bind (run row5617Orientation.signs 8 0x32612130321032612130321093b7b387826332612130321032612130a1203210a0638743714360324371326121303210a073326121303210)) = box5617_0_gram0_run0 := by decide +kernel

private def box5617_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram0_run0.bind (run row5617Orientation.signs 8 0x32612130321032612130321093b7b387826332612130321032612130a1203210a063874371436032))).map Grid.toRows)
private def box5617_0_gram0_run8 : Option (Grid 12) := box5617_0_gram0_run8Rows.map Grid.ofRows
private theorem box5617_0_gram0_run8_eq : (box5617_0_gram0_run0.bind (run row5617Orientation.signs 8 0x32612130321032612130321093b7b387826332612130321032612130a1203210a063874371436032)) = box5617_0_gram0_run8 := by decide +kernel

private def box5617_0_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram0_run8.bind (run row5617Orientation.signs 8 0x32612130321032612130321093b7b3878263326121303210))).map Grid.toRows)
private def box5617_0_gram0_run16 : Option (Grid 12) := box5617_0_gram0_run16Rows.map Grid.ofRows
private theorem box5617_0_gram0_run16_eq : (box5617_0_gram0_run8.bind (run row5617Orientation.signs 8 0x32612130321032612130321093b7b3878263326121303210)) = box5617_0_gram0_run16 := by decide +kernel

private def box5617_0_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram0_run16.bind (run row5617Orientation.signs 4 0x3261213032103261))).map Grid.toRows)
private def box5617_0_gram0_run24 : Option (Grid 12) := box5617_0_gram0_run24Rows.map Grid.ofRows
private theorem box5617_0_gram0_run24_eq : (box5617_0_gram0_run16.bind (run row5617Orientation.signs 4 0x3261213032103261)) = box5617_0_gram0_run24 := by decide +kernel

private theorem box5617_0_gram0_run : box5617_0_start.bind (run row5617Orientation.signs 28 0x32612130321032612130321093b7b387826332612130321032612130a1203210a0638743714360324371326121303210a073326121303210) = box5617_0_gram0_run24 :=
  run_from_eq row5617Orientation.signs 8 20 0x32612130321032612130321093b7b387826332612130321032612130a1203210a0638743714360324371326121303210a073326121303210 box5617_0_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 12 0x32612130321032612130321093b7b387826332612130321032612130a1203210a063874371436032 box5617_0_gram0_run8_eq (run_from_eq row5617Orientation.signs 8 4 0x32612130321032612130321093b7b3878263326121303210 box5617_0_gram0_run16_eq (box5617_0_gram0_run24_eq)))

private def box5617_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_0_gram0_run24 0 0 1 9 (109068316513144) false).map Grid.toRows)
private def box5617_0_gram0_left : Option (Grid 12) := box5617_0_gram0_leftRows.map Grid.ofRows
private theorem box5617_0_gram0_left_eq : splitChild? row5617Orientation.signs box5617_0_gram0_run24 0 0 1 9 (109068316513144) false = box5617_0_gram0_left := by decide +kernel

private def box5617_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_0_gram0_run24 0 0 1 9 (109068316513144) true).map Grid.toRows)
private def box5617_0_gram0_right : Option (Grid 12) := box5617_0_gram0_rightRows.map Grid.ofRows
private theorem box5617_0_gram0_right_eq : splitChild? row5617Orientation.signs box5617_0_gram0_run24 0 0 1 9 (109068316513144) true = box5617_0_gram0_right := by decide +kernel

private def box5617_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram0_left.bind (run row5617Orientation.signs 7 0x726376217263762172a9a2957263))).map Grid.toRows)
private def box5617_0_gram1_run0 : Option (Grid 12) := box5617_0_gram1_run0Rows.map Grid.ofRows
private theorem box5617_0_gram1_run0_eq : (box5617_0_gram0_left.bind (run row5617Orientation.signs 7 0x726376217263762172a9a2957263)) = box5617_0_gram1_run0 := by decide +kernel

private theorem box5617_0_gram1_run : box5617_0_gram0_left.bind (run row5617Orientation.signs 7 0x726376217263762172a9a2957263) = box5617_0_gram1_run0 :=
  box5617_0_gram1_run0_eq

private def box5617_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_0_gram1_run0 0 0 3 9 (-126179262598616) false).map Grid.toRows)
private def box5617_0_gram1_left : Option (Grid 12) := box5617_0_gram1_leftRows.map Grid.ofRows
private theorem box5617_0_gram1_left_eq : splitChild? row5617Orientation.signs box5617_0_gram1_run0 0 0 3 9 (-126179262598616) false = box5617_0_gram1_left := by decide +kernel

private def box5617_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_0_gram1_run0 0 0 3 9 (-126179262598616) true).map Grid.toRows)
private def box5617_0_gram1_right : Option (Grid 12) := box5617_0_gram1_rightRows.map Grid.ofRows
private theorem box5617_0_gram1_right_eq : splitChild? row5617Orientation.signs box5617_0_gram1_run0 0 0 3 9 (-126179262598616) true = box5617_0_gram1_right := by decide +kernel

private def box5617_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram1_left.bind (run row5617Orientation.signs 8 0x937272a9a295729395a295215120321051a9a26372635062a13260327621213032103297726371437621213043973297))).map Grid.toRows)
private def box5617_0_gram2_run0 : Option (Grid 12) := box5617_0_gram2_run0Rows.map Grid.ofRows
private theorem box5617_0_gram2_run0_eq : (box5617_0_gram1_left.bind (run row5617Orientation.signs 8 0x937272a9a295729395a295215120321051a9a26372635062a13260327621213032103297726371437621213043973297)) = box5617_0_gram2_run0 := by decide +kernel

private def box5617_0_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram2_run0.bind (run row5617Orientation.signs 8 0x937272a9a295729395a295215120321051a9a26372635062a132603276212130))).map Grid.toRows)
private def box5617_0_gram2_run8 : Option (Grid 12) := box5617_0_gram2_run8Rows.map Grid.ofRows
private theorem box5617_0_gram2_run8_eq : (box5617_0_gram2_run0.bind (run row5617Orientation.signs 8 0x937272a9a295729395a295215120321051a9a26372635062a132603276212130)) = box5617_0_gram2_run8 := by decide +kernel

private def box5617_0_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram2_run8.bind (run row5617Orientation.signs 8 0x937272a9a295729395a2952151203210))).map Grid.toRows)
private def box5617_0_gram2_run16 : Option (Grid 12) := box5617_0_gram2_run16Rows.map Grid.ofRows
private theorem box5617_0_gram2_run16_eq : (box5617_0_gram2_run8.bind (run row5617Orientation.signs 8 0x937272a9a295729395a2952151203210)) = box5617_0_gram2_run16 := by decide +kernel

private theorem box5617_0_gram2_run : box5617_0_gram1_left.bind (run row5617Orientation.signs 24 0x937272a9a295729395a295215120321051a9a26372635062a13260327621213032103297726371437621213043973297) = box5617_0_gram2_run16 :=
  run_from_eq row5617Orientation.signs 8 16 0x937272a9a295729395a295215120321051a9a26372635062a13260327621213032103297726371437621213043973297 box5617_0_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 8 0x937272a9a295729395a295215120321051a9a26372635062a132603276212130 box5617_0_gram2_run8_eq (box5617_0_gram2_run16_eq))

def box5617_0_gram2 : Tree 12 := .close 24 0x937272a9a295729395a295215120321051a9a26372635062a13260327621213032103297726371437621213043973297
private theorem box5617_0_gram2_checked : box5617_0_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box5617_0_gram2_run (by decide +kernel)

private def box5617_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293))).map Grid.toRows)
private def box5617_0_gram3_run0 : Option (Grid 12) := box5617_0_gram3_run0Rows.map Grid.ofRows
private theorem box5617_0_gram3_run0_eq : (box5617_0_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293)) = box5617_0_gram3_run0 := by decide +kernel

private theorem box5617_0_gram3_run : box5617_0_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293) = box5617_0_gram3_run0 :=
  box5617_0_gram3_run0_eq

def box5617_0_gram3 : Tree 12 := .close 4 0x32a9a2b5ba93b293
private theorem box5617_0_gram3_checked : box5617_0_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_0_gram3_run (by decide +kernel)

def box5617_0_gram1 : Tree 12 := .split 7 0x726376217263762172a9a2957263 3 9 (-126179262598616) box5617_0_gram2 box5617_0_gram3
private theorem box5617_0_gram1_checked : box5617_0_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_0_gram1_run box5617_0_gram1_left_eq box5617_0_gram1_right_eq box5617_0_gram2_checked box5617_0_gram3_checked

private def box5617_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram0_right.bind (run row5617Orientation.signs 8 0x832132102186819482939832932121303210))).map Grid.toRows)
private def box5617_0_gram4_run0 : Option (Grid 12) := box5617_0_gram4_run0Rows.map Grid.ofRows
private theorem box5617_0_gram4_run0_eq : (box5617_0_gram0_right.bind (run row5617Orientation.signs 8 0x832132102186819482939832932121303210)) = box5617_0_gram4_run0 := by decide +kernel

private def box5617_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_0_gram4_run0.bind (run row5617Orientation.signs 1 0x8321))).map Grid.toRows)
private def box5617_0_gram4_run8 : Option (Grid 12) := box5617_0_gram4_run8Rows.map Grid.ofRows
private theorem box5617_0_gram4_run8_eq : (box5617_0_gram4_run0.bind (run row5617Orientation.signs 1 0x8321)) = box5617_0_gram4_run8 := by decide +kernel

private theorem box5617_0_gram4_run : box5617_0_gram0_right.bind (run row5617Orientation.signs 9 0x832132102186819482939832932121303210) = box5617_0_gram4_run8 :=
  run_from_eq row5617Orientation.signs 8 1 0x832132102186819482939832932121303210 box5617_0_gram4_run0_eq (box5617_0_gram4_run8_eq)

def box5617_0_gram4 : Tree 12 := .close 9 0x832132102186819482939832932121303210
private theorem box5617_0_gram4_checked : box5617_0_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_0_gram4_run (by decide +kernel)

def box5617_0_gram0 : Tree 12 := .split 28 0x32612130321032612130321093b7b387826332612130321032612130a1203210a0638743714360324371326121303210a073326121303210 1 9 (109068316513144) box5617_0_gram1 box5617_0_gram4
private theorem box5617_0_gram0_checked : box5617_0_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_0_start = true :=
  Tree.checkToFrom_split_eq box5617_0_gram0_run box5617_0_gram0_left_eq box5617_0_gram0_right_eq box5617_0_gram1_checked box5617_0_gram4_checked

def box5617_0 : CoherenceTree 12 := .box box5617_0_gram0

theorem box5617_0_checked : box5617_0.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box5617_0_gram0)
    box5617_0_start_eq box5617_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
