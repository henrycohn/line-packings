module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10732_9_start : Option (Grid 12) := box10732_9_startRows.map Grid.ofRows
private theorem box10732_9_start_eq : (some (angleStart row10732Pattern row10732Cuts (207112806300908, 207482242207841))) = box10732_9_start := by decide +kernel

private def box10732_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_start.bind (run row10732Orientation.signs 12 0x4398938421303210439893844398a986b1944391a0412130))).map Grid.toRows)
private def box10732_9_gram0_run0 : Option (Grid 12) := box10732_9_gram0_run0Rows.map Grid.ofRows
private theorem box10732_9_gram0_run0_eq : (box10732_9_start.bind (run row10732Orientation.signs 12 0x4398938421303210439893844398a986b1944391a0412130)) = box10732_9_gram0_run0 := by decide +kernel

private theorem box10732_9_gram0_run : box10732_9_start.bind (run row10732Orientation.signs 12 0x4398938421303210439893844398a986b1944391a0412130) = box10732_9_gram0_run0 :=
  box10732_9_gram0_run0_eq

private def box10732_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram0_run0 0 0 5 10 (103472737856033) false).map Grid.toRows)
private def box10732_9_gram0_left : Option (Grid 12) := box10732_9_gram0_leftRows.map Grid.ofRows
private theorem box10732_9_gram0_left_eq : splitChild? row10732Orientation.signs box10732_9_gram0_run0 0 0 5 10 (103472737856033) false = box10732_9_gram0_left := by decide +kernel

private def box10732_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram0_run0 0 0 5 10 (103472737856033) true).map Grid.toRows)
private def box10732_9_gram0_right : Option (Grid 12) := box10732_9_gram0_rightRows.map Grid.ofRows
private theorem box10732_9_gram0_right_eq : splitChild? row10732Orientation.signs box10732_9_gram0_run0 0 0 5 10 (103472737856033) true = box10732_9_gram0_right := by decide +kernel

private def box10732_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram0_left.bind (run row10732Orientation.signs 7 0xa384938440314398938443989384))).map Grid.toRows)
private def box10732_9_gram1_run0 : Option (Grid 12) := box10732_9_gram1_run0Rows.map Grid.ofRows
private theorem box10732_9_gram1_run0_eq : (box10732_9_gram0_left.bind (run row10732Orientation.signs 7 0xa384938440314398938443989384)) = box10732_9_gram1_run0 := by decide +kernel

private theorem box10732_9_gram1_run : box10732_9_gram0_left.bind (run row10732Orientation.signs 7 0xa384938440314398938443989384) = box10732_9_gram1_run0 :=
  box10732_9_gram1_run0_eq

private def box10732_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram1_run0 0 0 9 10 (129475738619135) false).map Grid.toRows)
private def box10732_9_gram1_left : Option (Grid 12) := box10732_9_gram1_leftRows.map Grid.ofRows
private theorem box10732_9_gram1_left_eq : splitChild? row10732Orientation.signs box10732_9_gram1_run0 0 0 9 10 (129475738619135) false = box10732_9_gram1_left := by decide +kernel

private def box10732_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram1_run0 0 0 9 10 (129475738619135) true).map Grid.toRows)
private def box10732_9_gram1_right : Option (Grid 12) := box10732_9_gram1_rightRows.map Grid.ofRows
private theorem box10732_9_gram1_right_eq : splitChild? row10732Orientation.signs box10732_9_gram1_run0 0 0 9 10 (129475738619135) true = box10732_9_gram1_right := by decide +kernel

private def box10732_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram1_left.bind (run row10732Orientation.signs 13 0xa04242a0a04242a0a04242a0a042a041a197429664a992a6a796))).map Grid.toRows)
private def box10732_9_gram2_run0 : Option (Grid 12) := box10732_9_gram2_run0Rows.map Grid.ofRows
private theorem box10732_9_gram2_run0_eq : (box10732_9_gram1_left.bind (run row10732Orientation.signs 13 0xa04242a0a04242a0a04242a0a042a041a197429664a992a6a796)) = box10732_9_gram2_run0 := by decide +kernel

private theorem box10732_9_gram2_run : box10732_9_gram1_left.bind (run row10732Orientation.signs 13 0xa04242a0a04242a0a04242a0a042a041a197429664a992a6a796) = box10732_9_gram2_run0 :=
  box10732_9_gram2_run0_eq

private def box10732_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram2_run0 0 0 5 10 (63395072358973) false).map Grid.toRows)
private def box10732_9_gram2_left : Option (Grid 12) := box10732_9_gram2_leftRows.map Grid.ofRows
private theorem box10732_9_gram2_left_eq : splitChild? row10732Orientation.signs box10732_9_gram2_run0 0 0 5 10 (63395072358973) false = box10732_9_gram2_left := by decide +kernel

private def box10732_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram2_run0 0 0 5 10 (63395072358973) true).map Grid.toRows)
private def box10732_9_gram2_right : Option (Grid 12) := box10732_9_gram2_rightRows.map Grid.ofRows
private theorem box10732_9_gram2_right_eq : splitChild? row10732Orientation.signs box10732_9_gram2_run0 0 0 5 10 (63395072358973) true = box10732_9_gram2_right := by decide +kernel

private def box10732_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram2_left.bind (run row10732Orientation.signs 15 0xa82082a9a0868295a054504292318540324060a842a5a054a042504242a0))).map Grid.toRows)
private def box10732_9_gram3_run0 : Option (Grid 12) := box10732_9_gram3_run0Rows.map Grid.ofRows
private theorem box10732_9_gram3_run0_eq : (box10732_9_gram2_left.bind (run row10732Orientation.signs 15 0xa82082a9a0868295a054504292318540324060a842a5a054a042504242a0)) = box10732_9_gram3_run0 := by decide +kernel

private theorem box10732_9_gram3_run : box10732_9_gram2_left.bind (run row10732Orientation.signs 15 0xa82082a9a0868295a054504292318540324060a842a5a054a042504242a0) = box10732_9_gram3_run0 :=
  box10732_9_gram3_run0_eq

def box10732_9_gram3 : Tree 12 := .close 15 0xa82082a9a0868295a054504292318540324060a842a5a054a042504242a0
private theorem box10732_9_gram3_checked : box10732_9_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box10732_9_gram3_run (by decide +kernel)

private def box10732_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram2_right.bind (run row10732Orientation.signs 32 0x209550a49284908440a2a0829062806282a042a0a28082a580a2a2808540a05480a2504242a0a054a042504242a082a960a8a08682a58295854060a8a0425042429692a542a5))).map Grid.toRows)
private def box10732_9_gram4_run0 : Option (Grid 12) := box10732_9_gram4_run0Rows.map Grid.ofRows
private theorem box10732_9_gram4_run0_eq : (box10732_9_gram2_right.bind (run row10732Orientation.signs 32 0x209550a49284908440a2a0829062806282a042a0a28082a580a2a2808540a05480a2504242a0a054a042504242a082a960a8a08682a58295854060a8a0425042429692a542a5)) = box10732_9_gram4_run0 := by decide +kernel

private def box10732_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram4_run0.bind (run row10732Orientation.signs 3 0x209550a49284))).map Grid.toRows)
private def box10732_9_gram4_run32 : Option (Grid 12) := box10732_9_gram4_run32Rows.map Grid.ofRows
private theorem box10732_9_gram4_run32_eq : (box10732_9_gram4_run0.bind (run row10732Orientation.signs 3 0x209550a49284)) = box10732_9_gram4_run32 := by decide +kernel

private theorem box10732_9_gram4_run : box10732_9_gram2_right.bind (run row10732Orientation.signs 35 0x209550a49284908440a2a0829062806282a042a0a28082a580a2a2808540a05480a2504242a0a054a042504242a082a960a8a08682a58295854060a8a0425042429692a542a5) = box10732_9_gram4_run32 :=
  run_from_eq row10732Orientation.signs 32 3 0x209550a49284908440a2a0829062806282a042a0a28082a580a2a2808540a05480a2504242a0a054a042504242a082a960a8a08682a58295854060a8a0425042429692a542a5 box10732_9_gram4_run0_eq (box10732_9_gram4_run32_eq)

def box10732_9_gram4 : Tree 12 := .close 35 0x209550a49284908440a2a0829062806282a042a0a28082a580a2a2808540a05480a2504242a0a054a042504242a082a960a8a08682a58295854060a8a0425042429692a542a5
private theorem box10732_9_gram4_checked : box10732_9_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box10732_9_gram4_run (by decide +kernel)

def box10732_9_gram2 : Tree 12 := .split 13 0xa04242a0a04242a0a04242a0a042a041a197429664a992a6a796 5 10 (63395072358973) box10732_9_gram3 box10732_9_gram4
private theorem box10732_9_gram2_checked : box10732_9_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box10732_9_gram2_run box10732_9_gram2_left_eq box10732_9_gram2_right_eq box10732_9_gram3_checked box10732_9_gram4_checked

private def box10732_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram1_right.bind (run row10732Orientation.signs 3 0xa083a7b9a394))).map Grid.toRows)
private def box10732_9_gram5_run0 : Option (Grid 12) := box10732_9_gram5_run0Rows.map Grid.ofRows
private theorem box10732_9_gram5_run0_eq : (box10732_9_gram1_right.bind (run row10732Orientation.signs 3 0xa083a7b9a394)) = box10732_9_gram5_run0 := by decide +kernel

private theorem box10732_9_gram5_run : box10732_9_gram1_right.bind (run row10732Orientation.signs 3 0xa083a7b9a394) = box10732_9_gram5_run0 :=
  box10732_9_gram5_run0_eq

private def box10732_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram5_run0 0 0 5 10 (63395072358973) false).map Grid.toRows)
private def box10732_9_gram5_left : Option (Grid 12) := box10732_9_gram5_leftRows.map Grid.ofRows
private theorem box10732_9_gram5_left_eq : splitChild? row10732Orientation.signs box10732_9_gram5_run0 0 0 5 10 (63395072358973) false = box10732_9_gram5_left := by decide +kernel

private def box10732_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_9_gram5_run0 0 0 5 10 (63395072358973) true).map Grid.toRows)
private def box10732_9_gram5_right : Option (Grid 12) := box10732_9_gram5_rightRows.map Grid.ofRows
private theorem box10732_9_gram5_right_eq : splitChild? row10732Orientation.signs box10732_9_gram5_run0 0 0 5 10 (63395072358973) true = box10732_9_gram5_right := by decide +kernel

private def box10732_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram5_left.bind (run row10732Orientation.signs 13 0x4031438043104098809490629231213060a8a0545042324042a5))).map Grid.toRows)
private def box10732_9_gram6_run0 : Option (Grid 12) := box10732_9_gram6_run0Rows.map Grid.ofRows
private theorem box10732_9_gram6_run0_eq : (box10732_9_gram5_left.bind (run row10732Orientation.signs 13 0x4031438043104098809490629231213060a8a0545042324042a5)) = box10732_9_gram6_run0 := by decide +kernel

private theorem box10732_9_gram6_run : box10732_9_gram5_left.bind (run row10732Orientation.signs 13 0x4031438043104098809490629231213060a8a0545042324042a5) = box10732_9_gram6_run0 :=
  box10732_9_gram6_run0_eq

def box10732_9_gram6 : Tree 12 := .close 13 0x4031438043104098809490629231213060a8a0545042324042a5
private theorem box10732_9_gram6_checked : box10732_9_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box10732_9_gram6_run (by decide +kernel)

private def box10732_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram5_right.bind (run row10732Orientation.signs 17 0xa8208295a083a0b2b0a2b04185a9b19797a6a296b9a5b4a5b2a592a5a894a394a954))).map Grid.toRows)
private def box10732_9_gram7_run0 : Option (Grid 12) := box10732_9_gram7_run0Rows.map Grid.ofRows
private theorem box10732_9_gram7_run0_eq : (box10732_9_gram5_right.bind (run row10732Orientation.signs 17 0xa8208295a083a0b2b0a2b04185a9b19797a6a296b9a5b4a5b2a592a5a894a394a954)) = box10732_9_gram7_run0 := by decide +kernel

private theorem box10732_9_gram7_run : box10732_9_gram5_right.bind (run row10732Orientation.signs 17 0xa8208295a083a0b2b0a2b04185a9b19797a6a296b9a5b4a5b2a592a5a894a394a954) = box10732_9_gram7_run0 :=
  box10732_9_gram7_run0_eq

def box10732_9_gram7 : Tree 12 := .close 17 0xa8208295a083a0b2b0a2b04185a9b19797a6a296b9a5b4a5b2a592a5a894a394a954
private theorem box10732_9_gram7_checked : box10732_9_gram7.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box10732_9_gram7_run (by decide +kernel)

def box10732_9_gram5 : Tree 12 := .split 3 0xa083a7b9a394 5 10 (63395072358973) box10732_9_gram6 box10732_9_gram7
private theorem box10732_9_gram5_checked : box10732_9_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_9_gram5_run box10732_9_gram5_left_eq box10732_9_gram5_right_eq box10732_9_gram6_checked box10732_9_gram7_checked

def box10732_9_gram1 : Tree 12 := .split 7 0xa384938440314398938443989384 9 10 (129475738619135) box10732_9_gram2 box10732_9_gram5
private theorem box10732_9_gram1_checked : box10732_9_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_9_gram1_run box10732_9_gram1_left_eq box10732_9_gram1_right_eq box10732_9_gram2_checked box10732_9_gram5_checked

private def box10732_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_9_gram0_right.bind (run row10732Orientation.signs 17 0x806282a082a960a88295a954a054a0428241854054ba4296a2b564a592a542a54031))).map Grid.toRows)
private def box10732_9_gram8_run0 : Option (Grid 12) := box10732_9_gram8_run0Rows.map Grid.ofRows
private theorem box10732_9_gram8_run0_eq : (box10732_9_gram0_right.bind (run row10732Orientation.signs 17 0x806282a082a960a88295a954a054a0428241854054ba4296a2b564a592a542a54031)) = box10732_9_gram8_run0 := by decide +kernel

private theorem box10732_9_gram8_run : box10732_9_gram0_right.bind (run row10732Orientation.signs 17 0x806282a082a960a88295a954a054a0428241854054ba4296a2b564a592a542a54031) = box10732_9_gram8_run0 :=
  box10732_9_gram8_run0_eq

def box10732_9_gram8 : Tree 12 := .close 17 0x806282a082a960a88295a954a054a0428241854054ba4296a2b564a592a542a54031
private theorem box10732_9_gram8_checked : box10732_9_gram8.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_9_gram8_run (by decide +kernel)

def box10732_9_gram0 : Tree 12 := .split 12 0x4398938421303210439893844398a986b1944391a0412130 5 10 (103472737856033) box10732_9_gram1 box10732_9_gram8
private theorem box10732_9_gram0_checked : box10732_9_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_9_start = true :=
  Tree.checkToFrom_split_eq box10732_9_gram0_run box10732_9_gram0_left_eq box10732_9_gram0_right_eq box10732_9_gram1_checked box10732_9_gram8_checked

def box10732_9 : CoherenceTree 12 := .box box10732_9_gram0

theorem box10732_9_checked : box10732_9.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10732_9_gram0)
    box10732_9_start_eq box10732_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
