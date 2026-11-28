module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box5617_2_start : Option (Grid 12) := box5617_2_startRows.map Grid.ofRows
private theorem box5617_2_start_eq : (some (angleStart row5617Pattern row5617Cuts (205265626766245, 205635062673177))) = box5617_2_start := by decide +kernel

private def box5617_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_start.bind (run row5617Orientation.signs 8 0x2130321032612130a120321093b7b387a06371436032326121303210a073326121303210))).map Grid.toRows)
private def box5617_2_gram0_run0 : Option (Grid 12) := box5617_2_gram0_run0Rows.map Grid.ofRows
private theorem box5617_2_gram0_run0_eq : (box5617_2_start.bind (run row5617Orientation.signs 8 0x2130321032612130a120321093b7b387a06371436032326121303210a073326121303210)) = box5617_2_gram0_run0 := by decide +kernel

private def box5617_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram0_run0.bind (run row5617Orientation.signs 8 0x2130321032612130a120321093b7b387a0637143))).map Grid.toRows)
private def box5617_2_gram0_run8 : Option (Grid 12) := box5617_2_gram0_run8Rows.map Grid.ofRows
private theorem box5617_2_gram0_run8_eq : (box5617_2_gram0_run0.bind (run row5617Orientation.signs 8 0x2130321032612130a120321093b7b387a0637143)) = box5617_2_gram0_run8 := by decide +kernel

private def box5617_2_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram0_run8.bind (run row5617Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box5617_2_gram0_run16 : Option (Grid 12) := box5617_2_gram0_run16Rows.map Grid.ofRows
private theorem box5617_2_gram0_run16_eq : (box5617_2_gram0_run8.bind (run row5617Orientation.signs 2 0x21303210)) = box5617_2_gram0_run16 := by decide +kernel

private theorem box5617_2_gram0_run : box5617_2_start.bind (run row5617Orientation.signs 18 0x2130321032612130a120321093b7b387a06371436032326121303210a073326121303210) = box5617_2_gram0_run16 :=
  run_from_eq row5617Orientation.signs 8 10 0x2130321032612130a120321093b7b387a06371436032326121303210a073326121303210 box5617_2_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 2 0x2130321032612130a120321093b7b387a0637143 box5617_2_gram0_run8_eq (box5617_2_gram0_run16_eq))

private def box5617_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_2_gram0_run16 0 0 1 9 (105646388960347) false).map Grid.toRows)
private def box5617_2_gram0_left : Option (Grid 12) := box5617_2_gram0_leftRows.map Grid.ofRows
private theorem box5617_2_gram0_left_eq : splitChild? row5617Orientation.signs box5617_2_gram0_run16 0 0 1 9 (105646388960347) false = box5617_2_gram0_left := by decide +kernel

private def box5617_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_2_gram0_run16 0 0 1 9 (105646388960347) true).map Grid.toRows)
private def box5617_2_gram0_right : Option (Grid 12) := box5617_2_gram0_rightRows.map Grid.ofRows
private theorem box5617_2_gram0_right_eq : splitChild? row5617Orientation.signs box5617_2_gram0_run16 0 0 1 9 (105646388960347) true = box5617_2_gram0_right := by decide +kernel

private def box5617_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram0_left.bind (run row5617Orientation.signs 8 0x7263762121303210a295726332617621213095a7726332617621321075b972a9a2957263))).map Grid.toRows)
private def box5617_2_gram1_run0 : Option (Grid 12) := box5617_2_gram1_run0Rows.map Grid.ofRows
private theorem box5617_2_gram1_run0_eq : (box5617_2_gram0_left.bind (run row5617Orientation.signs 8 0x7263762121303210a295726332617621213095a7726332617621321075b972a9a2957263)) = box5617_2_gram1_run0 := by decide +kernel

private def box5617_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram1_run0.bind (run row5617Orientation.signs 8 0x7263762121303210a295726332617621213095a7))).map Grid.toRows)
private def box5617_2_gram1_run8 : Option (Grid 12) := box5617_2_gram1_run8Rows.map Grid.ofRows
private theorem box5617_2_gram1_run8_eq : (box5617_2_gram1_run0.bind (run row5617Orientation.signs 8 0x7263762121303210a295726332617621213095a7)) = box5617_2_gram1_run8 := by decide +kernel

private def box5617_2_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram1_run8.bind (run row5617Orientation.signs 2 0x72637621))).map Grid.toRows)
private def box5617_2_gram1_run16 : Option (Grid 12) := box5617_2_gram1_run16Rows.map Grid.ofRows
private theorem box5617_2_gram1_run16_eq : (box5617_2_gram1_run8.bind (run row5617Orientation.signs 2 0x72637621)) = box5617_2_gram1_run16 := by decide +kernel

private theorem box5617_2_gram1_run : box5617_2_gram0_left.bind (run row5617Orientation.signs 18 0x7263762121303210a295726332617621213095a7726332617621321075b972a9a2957263) = box5617_2_gram1_run16 :=
  run_from_eq row5617Orientation.signs 8 10 0x7263762121303210a295726332617621213095a7726332617621321075b972a9a2957263 box5617_2_gram1_run0_eq (run_from_eq row5617Orientation.signs 8 2 0x7263762121303210a295726332617621213095a7 box5617_2_gram1_run8_eq (box5617_2_gram1_run16_eq))

private def box5617_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_2_gram1_run16 0 0 3 9 (-131097299092982) false).map Grid.toRows)
private def box5617_2_gram1_left : Option (Grid 12) := box5617_2_gram1_leftRows.map Grid.ofRows
private theorem box5617_2_gram1_left_eq : splitChild? row5617Orientation.signs box5617_2_gram1_run16 0 0 3 9 (-131097299092982) false = box5617_2_gram1_left := by decide +kernel

private def box5617_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_2_gram1_run16 0 0 3 9 (-131097299092982) true).map Grid.toRows)
private def box5617_2_gram1_right : Option (Grid 12) := box5617_2_gram1_rightRows.map Grid.ofRows
private theorem box5617_2_gram1_right_eq : splitChild? row5617Orientation.signs box5617_2_gram1_run16 0 0 3 9 (-131097299092982) true = box5617_2_gram1_right := by decide +kernel

private def box5617_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram1_left.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263a163a063603276212130a39732977693))).map Grid.toRows)
private def box5617_2_gram2_run0 : Option (Grid 12) := box5617_2_gram2_run0Rows.map Grid.ofRows
private theorem box5617_2_gram2_run0_eq : (box5617_2_gram1_left.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263a163a063603276212130a39732977693)) = box5617_2_gram2_run0 := by decide +kernel

private def box5617_2_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram2_run0.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263))).map Grid.toRows)
private def box5617_2_gram2_run8 : Option (Grid 12) := box5617_2_gram2_run8Rows.map Grid.ofRows
private theorem box5617_2_gram2_run8_eq : (box5617_2_gram2_run0.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263)) = box5617_2_gram2_run8 := by decide +kernel

private def box5617_2_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram2_run8.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a263))).map Grid.toRows)
private def box5617_2_gram2_run16 : Option (Grid 12) := box5617_2_gram2_run16Rows.map Grid.ofRows
private theorem box5617_2_gram2_run16_eq : (box5617_2_gram2_run8.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a263)) = box5617_2_gram2_run16 := by decide +kernel

private def box5617_2_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram2_run16.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a132))).map Grid.toRows)
private def box5617_2_gram2_run24 : Option (Grid 12) := box5617_2_gram2_run24Rows.map Grid.ofRows
private theorem box5617_2_gram2_run24_eq : (box5617_2_gram2_run16.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a132)) = box5617_2_gram2_run24 := by decide +kernel

private def box5617_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram2_run24.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120))).map Grid.toRows)
private def box5617_2_gram2_run32 : Option (Grid 12) := box5617_2_gram2_run32Rows.map Grid.ofRows
private theorem box5617_2_gram2_run32_eq : (box5617_2_gram2_run24.bind (run row5617Orientation.signs 8 0x90a59063a092506260329521652150215120)) = box5617_2_gram2_run32 := by decide +kernel

private def box5617_2_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram2_run32.bind (run row5617Orientation.signs 1 0x90a5))).map Grid.toRows)
private def box5617_2_gram2_run40 : Option (Grid 12) := box5617_2_gram2_run40Rows.map Grid.ofRows
private theorem box5617_2_gram2_run40_eq : (box5617_2_gram2_run32.bind (run row5617Orientation.signs 1 0x90a5)) = box5617_2_gram2_run40 := by decide +kernel

private theorem box5617_2_gram2_run : box5617_2_gram1_left.bind (run row5617Orientation.signs 41 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263a163a063603276212130a39732977693) = box5617_2_gram2_run40 :=
  run_from_eq row5617Orientation.signs 8 33 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263a163a063603276212130a39732977693 box5617_2_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 25 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263 box5617_2_gram2_run8_eq (run_from_eq row5617Orientation.signs 8 17 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a263 box5617_2_gram2_run16_eq (run_from_eq row5617Orientation.signs 8 9 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a132 box5617_2_gram2_run24_eq (run_from_eq row5617Orientation.signs 8 1 0x90a59063a092506260329521652150215120 box5617_2_gram2_run32_eq (box5617_2_gram2_run40_eq)))))

def box5617_2_gram2 : Tree 12 := .close 41 0x90a59063a092506260329521652150215120321051a9a09790a5a295906395a2a13291326032952121305120321051a9a2635062a1326032213032103297a2637263a163a063603276212130a39732977693
private theorem box5617_2_gram2_checked : box5617_2_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box5617_2_gram2_run (by decide +kernel)

private def box5617_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293))).map Grid.toRows)
private def box5617_2_gram3_run0 : Option (Grid 12) := box5617_2_gram3_run0Rows.map Grid.ofRows
private theorem box5617_2_gram3_run0_eq : (box5617_2_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293)) = box5617_2_gram3_run0 := by decide +kernel

private theorem box5617_2_gram3_run : box5617_2_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293) = box5617_2_gram3_run0 :=
  box5617_2_gram3_run0_eq

def box5617_2_gram3 : Tree 12 := .close 4 0x32a9a2b5ba93b293
private theorem box5617_2_gram3_checked : box5617_2_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_2_gram3_run (by decide +kernel)

def box5617_2_gram1 : Tree 12 := .split 18 0x7263762121303210a295726332617621213095a7726332617621321075b972a9a2957263 3 9 (-131097299092982) box5617_2_gram2 box5617_2_gram3
private theorem box5617_2_gram1_checked : box5617_2_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_2_gram1_run box5617_2_gram1_left_eq box5617_2_gram1_right_eq box5617_2_gram2_checked box5617_2_gram3_checked

private def box5617_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_2_gram0_right.bind (run row5617Orientation.signs 8 0x21868194829391629832326193213210))).map Grid.toRows)
private def box5617_2_gram4_run0 : Option (Grid 12) := box5617_2_gram4_run0Rows.map Grid.ofRows
private theorem box5617_2_gram4_run0_eq : (box5617_2_gram0_right.bind (run row5617Orientation.signs 8 0x21868194829391629832326193213210)) = box5617_2_gram4_run0 := by decide +kernel

private theorem box5617_2_gram4_run : box5617_2_gram0_right.bind (run row5617Orientation.signs 8 0x21868194829391629832326193213210) = box5617_2_gram4_run0 :=
  box5617_2_gram4_run0_eq

def box5617_2_gram4 : Tree 12 := .close 8 0x21868194829391629832326193213210
private theorem box5617_2_gram4_checked : box5617_2_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_2_gram4_run (by decide +kernel)

def box5617_2_gram0 : Tree 12 := .split 18 0x2130321032612130a120321093b7b387a06371436032326121303210a073326121303210 1 9 (105646388960347) box5617_2_gram1 box5617_2_gram4
private theorem box5617_2_gram0_checked : box5617_2_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_2_start = true :=
  Tree.checkToFrom_split_eq box5617_2_gram0_run box5617_2_gram0_left_eq box5617_2_gram0_right_eq box5617_2_gram1_checked box5617_2_gram4_checked

def box5617_2 : CoherenceTree 12 := .box box5617_2_gram0

theorem box5617_2_checked : box5617_2.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5617_2_gram0)
    box5617_2_start_eq box5617_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
