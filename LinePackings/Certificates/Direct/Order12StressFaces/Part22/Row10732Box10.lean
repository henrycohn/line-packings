module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10732_10_start : Option (Grid 12) := box10732_10_startRows.map Grid.ofRows
private theorem box10732_10_start_eq : (some (angleStart row10732Pattern row10732Cuts (207482242207841, 207851678114774))) = box10732_10_start := by decide +kernel

private def box10732_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_start.bind (run row10732Orientation.signs 18 0x213032104398938421303210439893844398a986b1944391a04190414031438021303210))).map Grid.toRows)
private def box10732_10_gram0_run0 : Option (Grid 12) := box10732_10_gram0_run0Rows.map Grid.ofRows
private theorem box10732_10_gram0_run0_eq : (box10732_10_start.bind (run row10732Orientation.signs 18 0x213032104398938421303210439893844398a986b1944391a04190414031438021303210)) = box10732_10_gram0_run0 := by decide +kernel

private theorem box10732_10_gram0_run : box10732_10_start.bind (run row10732Orientation.signs 18 0x213032104398938421303210439893844398a986b1944391a04190414031438021303210) = box10732_10_gram0_run0 :=
  box10732_10_gram0_run0_eq

private def box10732_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram0_run0 0 0 5 10 (103720664905823) false).map Grid.toRows)
private def box10732_10_gram0_left : Option (Grid 12) := box10732_10_gram0_leftRows.map Grid.ofRows
private theorem box10732_10_gram0_left_eq : splitChild? row10732Orientation.signs box10732_10_gram0_run0 0 0 5 10 (103720664905823) false = box10732_10_gram0_left := by decide +kernel

private def box10732_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram0_run0 0 0 5 10 (103720664905823) true).map Grid.toRows)
private def box10732_10_gram0_right : Option (Grid 12) := box10732_10_gram0_rightRows.map Grid.ofRows
private theorem box10732_10_gram0_right_eq : splitChild? row10732Orientation.signs box10732_10_gram0_run0 0 0 5 10 (103720664905823) true = box10732_10_gram0_right := by decide +kernel

private def box10732_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram0_left.bind (run row10732Orientation.signs 10 0xa384938443989384908440314398938443989384))).map Grid.toRows)
private def box10732_10_gram1_run0 : Option (Grid 12) := box10732_10_gram1_run0Rows.map Grid.ofRows
private theorem box10732_10_gram1_run0_eq : (box10732_10_gram0_left.bind (run row10732Orientation.signs 10 0xa384938443989384908440314398938443989384)) = box10732_10_gram1_run0 := by decide +kernel

private theorem box10732_10_gram1_run : box10732_10_gram0_left.bind (run row10732Orientation.signs 10 0xa384938443989384908440314398938443989384) = box10732_10_gram1_run0 :=
  box10732_10_gram1_run0_eq

private def box10732_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram1_run0 0 0 9 10 (129477731668083) false).map Grid.toRows)
private def box10732_10_gram1_left : Option (Grid 12) := box10732_10_gram1_leftRows.map Grid.ofRows
private theorem box10732_10_gram1_left_eq : splitChild? row10732Orientation.signs box10732_10_gram1_run0 0 0 9 10 (129477731668083) false = box10732_10_gram1_left := by decide +kernel

private def box10732_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram1_run0 0 0 9 10 (129477731668083) true).map Grid.toRows)
private def box10732_10_gram1_right : Option (Grid 12) := box10732_10_gram1_rightRows.map Grid.ofRows
private theorem box10732_10_gram1_right_eq : splitChild? row10732Orientation.signs box10732_10_gram1_run0 0 0 9 10 (129477731668083) true = box10732_10_gram1_right := by decide +kernel

private def box10732_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram1_left.bind (run row10732Orientation.signs 24 0xa04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a0424296a04164a992a6a194))).map Grid.toRows)
private def box10732_10_gram2_run0 : Option (Grid 12) := box10732_10_gram2_run0Rows.map Grid.ofRows
private theorem box10732_10_gram2_run0_eq : (box10732_10_gram1_left.bind (run row10732Orientation.signs 24 0xa04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a0424296a04164a992a6a194)) = box10732_10_gram2_run0 := by decide +kernel

private theorem box10732_10_gram2_run : box10732_10_gram1_left.bind (run row10732Orientation.signs 24 0xa04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a0424296a04164a992a6a194) = box10732_10_gram2_run0 :=
  box10732_10_gram2_run0_eq

private def box10732_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram2_run0 0 0 5 10 (64063191885036) false).map Grid.toRows)
private def box10732_10_gram2_left : Option (Grid 12) := box10732_10_gram2_leftRows.map Grid.ofRows
private theorem box10732_10_gram2_left_eq : splitChild? row10732Orientation.signs box10732_10_gram2_run0 0 0 5 10 (64063191885036) false = box10732_10_gram2_left := by decide +kernel

private def box10732_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram2_run0 0 0 5 10 (64063191885036) true).map Grid.toRows)
private def box10732_10_gram2_right : Option (Grid 12) := box10732_10_gram2_rightRows.map Grid.ofRows
private theorem box10732_10_gram2_right_eq : splitChild? row10732Orientation.signs box10732_10_gram2_run0 0 0 5 10 (64063191885036) true = box10732_10_gram2_right := by decide +kernel

private def box10732_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram2_left.bind (run row10732Orientation.signs 13 0x806282a0823082a960a88295a04292318540324042a5504242a0))).map Grid.toRows)
private def box10732_10_gram3_run0 : Option (Grid 12) := box10732_10_gram3_run0Rows.map Grid.ofRows
private theorem box10732_10_gram3_run0_eq : (box10732_10_gram2_left.bind (run row10732Orientation.signs 13 0x806282a0823082a960a88295a04292318540324042a5504242a0)) = box10732_10_gram3_run0 := by decide +kernel

private theorem box10732_10_gram3_run : box10732_10_gram2_left.bind (run row10732Orientation.signs 13 0x806282a0823082a960a88295a04292318540324042a5504242a0) = box10732_10_gram3_run0 :=
  box10732_10_gram3_run0_eq

def box10732_10_gram3 : Tree 12 := .close 13 0x806282a0823082a960a88295a04292318540324042a5504242a0
private theorem box10732_10_gram3_checked : box10732_10_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box10732_10_gram3_run (by decide +kernel)

private def box10732_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram2_right.bind (run row10732Orientation.signs 14 0xa054504242a0a08682a58295854060a8a054a0425042429692a542a5))).map Grid.toRows)
private def box10732_10_gram4_run0 : Option (Grid 12) := box10732_10_gram4_run0Rows.map Grid.ofRows
private theorem box10732_10_gram4_run0_eq : (box10732_10_gram2_right.bind (run row10732Orientation.signs 14 0xa054504242a0a08682a58295854060a8a054a0425042429692a542a5)) = box10732_10_gram4_run0 := by decide +kernel

private theorem box10732_10_gram4_run : box10732_10_gram2_right.bind (run row10732Orientation.signs 14 0xa054504242a0a08682a58295854060a8a054a0425042429692a542a5) = box10732_10_gram4_run0 :=
  box10732_10_gram4_run0_eq

private def box10732_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram4_run0 0 0 9 10 (91454273992237) false).map Grid.toRows)
private def box10732_10_gram4_left : Option (Grid 12) := box10732_10_gram4_leftRows.map Grid.ofRows
private theorem box10732_10_gram4_left_eq : splitChild? row10732Orientation.signs box10732_10_gram4_run0 0 0 9 10 (91454273992237) false = box10732_10_gram4_left := by decide +kernel

private def box10732_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram4_run0 0 0 9 10 (91454273992237) true).map Grid.toRows)
private def box10732_10_gram4_right : Option (Grid 12) := box10732_10_gram4_rightRows.map Grid.ofRows
private theorem box10732_10_gram4_right_eq : splitChild? row10732Orientation.signs box10732_10_gram4_run0 0 0 9 10 (91454273992237) true = box10732_10_gram4_right := by decide +kernel

private def box10732_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram4_left.bind (run row10732Orientation.signs 5 0x82a0a28082a9a894a094))).map Grid.toRows)
private def box10732_10_gram5_run0 : Option (Grid 12) := box10732_10_gram5_run0Rows.map Grid.ofRows
private theorem box10732_10_gram5_run0_eq : (box10732_10_gram4_left.bind (run row10732Orientation.signs 5 0x82a0a28082a9a894a094)) = box10732_10_gram5_run0 := by decide +kernel

private theorem box10732_10_gram5_run : box10732_10_gram4_left.bind (run row10732Orientation.signs 5 0x82a0a28082a9a894a094) = box10732_10_gram5_run0 :=
  box10732_10_gram5_run0_eq

def box10732_10_gram5 : Tree 12 := .close 5 0x82a0a28082a9a894a094
private theorem box10732_10_gram5_checked : box10732_10_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10732_10_gram5_run (by decide +kernel)

private def box10732_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram4_right.bind (run row10732Orientation.signs 7 0xa082a04282a082a9429692a5a894))).map Grid.toRows)
private def box10732_10_gram6_run0 : Option (Grid 12) := box10732_10_gram6_run0Rows.map Grid.ofRows
private theorem box10732_10_gram6_run0_eq : (box10732_10_gram4_right.bind (run row10732Orientation.signs 7 0xa082a04282a082a9429692a5a894)) = box10732_10_gram6_run0 := by decide +kernel

private theorem box10732_10_gram6_run : box10732_10_gram4_right.bind (run row10732Orientation.signs 7 0xa082a04282a082a9429692a5a894) = box10732_10_gram6_run0 :=
  box10732_10_gram6_run0_eq

def box10732_10_gram6 : Tree 12 := .close 7 0xa082a04282a082a9429692a5a894
private theorem box10732_10_gram6_checked : box10732_10_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box10732_10_gram6_run (by decide +kernel)

def box10732_10_gram4 : Tree 12 := .split 14 0xa054504242a0a08682a58295854060a8a054a0425042429692a542a5 9 10 (91454273992237) box10732_10_gram5 box10732_10_gram6
private theorem box10732_10_gram4_checked : box10732_10_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box10732_10_gram4_run box10732_10_gram4_left_eq box10732_10_gram4_right_eq box10732_10_gram5_checked box10732_10_gram6_checked

def box10732_10_gram2 : Tree 12 := .split 24 0xa04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a04242a0a0424296a04164a992a6a194 5 10 (64063191885036) box10732_10_gram3 box10732_10_gram4
private theorem box10732_10_gram2_checked : box10732_10_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box10732_10_gram2_run box10732_10_gram2_left_eq box10732_10_gram2_right_eq box10732_10_gram3_checked box10732_10_gram4_checked

private def box10732_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram1_right.bind (run row10732Orientation.signs 3 0xa093a7b9a394))).map Grid.toRows)
private def box10732_10_gram7_run0 : Option (Grid 12) := box10732_10_gram7_run0Rows.map Grid.ofRows
private theorem box10732_10_gram7_run0_eq : (box10732_10_gram1_right.bind (run row10732Orientation.signs 3 0xa093a7b9a394)) = box10732_10_gram7_run0 := by decide +kernel

private theorem box10732_10_gram7_run : box10732_10_gram1_right.bind (run row10732Orientation.signs 3 0xa093a7b9a394) = box10732_10_gram7_run0 :=
  box10732_10_gram7_run0_eq

private def box10732_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram7_run0 0 0 5 10 (64063191885036) false).map Grid.toRows)
private def box10732_10_gram7_left : Option (Grid 12) := box10732_10_gram7_leftRows.map Grid.ofRows
private theorem box10732_10_gram7_left_eq : splitChild? row10732Orientation.signs box10732_10_gram7_run0 0 0 5 10 (64063191885036) false = box10732_10_gram7_left := by decide +kernel

private def box10732_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_10_gram7_run0 0 0 5 10 (64063191885036) true).map Grid.toRows)
private def box10732_10_gram7_right : Option (Grid 12) := box10732_10_gram7_rightRows.map Grid.ofRows
private theorem box10732_10_gram7_right_eq : splitChild? row10732Orientation.signs box10732_10_gram7_run0 0 0 5 10 (64063191885036) true = box10732_10_gram7_right := by decide +kernel

private def box10732_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram7_left.bind (run row10732Orientation.signs 21 0xa0969084a08260829062806282a060a882a58295a082854082308295a05450428540324092a542a550a2))).map Grid.toRows)
private def box10732_10_gram8_run0 : Option (Grid 12) := box10732_10_gram8_run0Rows.map Grid.ofRows
private theorem box10732_10_gram8_run0_eq : (box10732_10_gram7_left.bind (run row10732Orientation.signs 21 0xa0969084a08260829062806282a060a882a58295a082854082308295a05450428540324092a542a550a2)) = box10732_10_gram8_run0 := by decide +kernel

private theorem box10732_10_gram8_run : box10732_10_gram7_left.bind (run row10732Orientation.signs 21 0xa0969084a08260829062806282a060a882a58295a082854082308295a05450428540324092a542a550a2) = box10732_10_gram8_run0 :=
  box10732_10_gram8_run0_eq

def box10732_10_gram8 : Tree 12 := .close 21 0xa0969084a08260829062806282a060a882a58295a082854082308295a05450428540324092a542a550a2
private theorem box10732_10_gram8_checked : box10732_10_gram8.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10732_10_gram8_run (by decide +kernel)

private def box10732_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram7_right.bind (run row10732Orientation.signs 22 0xa820a296a0868295a8946084a093a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a394a954))).map Grid.toRows)
private def box10732_10_gram9_run0 : Option (Grid 12) := box10732_10_gram9_run0Rows.map Grid.ofRows
private theorem box10732_10_gram9_run0_eq : (box10732_10_gram7_right.bind (run row10732Orientation.signs 22 0xa820a296a0868295a8946084a093a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a394a954)) = box10732_10_gram9_run0 := by decide +kernel

private theorem box10732_10_gram9_run : box10732_10_gram7_right.bind (run row10732Orientation.signs 22 0xa820a296a0868295a8946084a093a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a394a954) = box10732_10_gram9_run0 :=
  box10732_10_gram9_run0_eq

def box10732_10_gram9 : Tree 12 := .close 22 0xa820a296a0868295a8946084a093a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a394a954
private theorem box10732_10_gram9_checked : box10732_10_gram9.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box10732_10_gram9_run (by decide +kernel)

def box10732_10_gram7 : Tree 12 := .split 3 0xa093a7b9a394 5 10 (64063191885036) box10732_10_gram8 box10732_10_gram9
private theorem box10732_10_gram7_checked : box10732_10_gram7.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_10_gram7_run box10732_10_gram7_left_eq box10732_10_gram7_right_eq box10732_10_gram8_checked box10732_10_gram9_checked

def box10732_10_gram1 : Tree 12 := .split 10 0xa384938443989384908440314398938443989384 9 10 (129477731668083) box10732_10_gram2 box10732_10_gram7
private theorem box10732_10_gram1_checked : box10732_10_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_10_gram1_run box10732_10_gram1_left_eq box10732_10_gram1_right_eq box10732_10_gram2_checked box10732_10_gram7_checked

private def box10732_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_10_gram0_right.bind (run row10732Orientation.signs 19 0x806282a082a960a88295a954a054a0428241403154ba859787a64296a2b564a592a542a5a765))).map Grid.toRows)
private def box10732_10_gram10_run0 : Option (Grid 12) := box10732_10_gram10_run0Rows.map Grid.ofRows
private theorem box10732_10_gram10_run0_eq : (box10732_10_gram0_right.bind (run row10732Orientation.signs 19 0x806282a082a960a88295a954a054a0428241403154ba859787a64296a2b564a592a542a5a765)) = box10732_10_gram10_run0 := by decide +kernel

private theorem box10732_10_gram10_run : box10732_10_gram0_right.bind (run row10732Orientation.signs 19 0x806282a082a960a88295a954a054a0428241403154ba859787a64296a2b564a592a542a5a765) = box10732_10_gram10_run0 :=
  box10732_10_gram10_run0_eq

def box10732_10_gram10 : Tree 12 := .close 19 0x806282a082a960a88295a954a054a0428241403154ba859787a64296a2b564a592a542a5a765
private theorem box10732_10_gram10_checked : box10732_10_gram10.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_10_gram10_run (by decide +kernel)

def box10732_10_gram0 : Tree 12 := .split 18 0x213032104398938421303210439893844398a986b1944391a04190414031438021303210 5 10 (103720664905823) box10732_10_gram1 box10732_10_gram10
private theorem box10732_10_gram0_checked : box10732_10_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_10_start = true :=
  Tree.checkToFrom_split_eq box10732_10_gram0_run box10732_10_gram0_left_eq box10732_10_gram0_right_eq box10732_10_gram1_checked box10732_10_gram10_checked

def box10732_10 : CoherenceTree 12 := .box box10732_10_gram0

theorem box10732_10_checked : box10732_10.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10732_10_gram0)
    box10732_10_start_eq box10732_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
