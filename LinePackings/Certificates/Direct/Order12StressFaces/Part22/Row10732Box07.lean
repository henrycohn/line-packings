module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10732_7_start : Option (Grid 12) := box10732_7_startRows.map Grid.ofRows
private theorem box10732_7_start_eq : (some (angleStart row10732Pattern row10732Cuts (206373934487043, 206743370393976))) = box10732_7_start := by decide +kernel

private def box10732_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_start.bind (run row10732Orientation.signs 18 0x439893842130321043989384213032104398a986b1949384439190414031438021303210))).map Grid.toRows)
private def box10732_7_gram0_run0 : Option (Grid 12) := box10732_7_gram0_run0Rows.map Grid.ofRows
private theorem box10732_7_gram0_run0_eq : (box10732_7_start.bind (run row10732Orientation.signs 18 0x439893842130321043989384213032104398a986b1949384439190414031438021303210)) = box10732_7_gram0_run0 := by decide +kernel

private theorem box10732_7_gram0_run : box10732_7_start.bind (run row10732Orientation.signs 18 0x439893842130321043989384213032104398a986b1949384439190414031438021303210) = box10732_7_gram0_run0 :=
  box10732_7_gram0_run0_eq

private def box10732_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_7_gram0_run0 0 0 5 10 (102998911483675) false).map Grid.toRows)
private def box10732_7_gram0_left : Option (Grid 12) := box10732_7_gram0_leftRows.map Grid.ofRows
private theorem box10732_7_gram0_left_eq : splitChild? row10732Orientation.signs box10732_7_gram0_run0 0 0 5 10 (102998911483675) false = box10732_7_gram0_left := by decide +kernel

private def box10732_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_7_gram0_run0 0 0 5 10 (102998911483675) true).map Grid.toRows)
private def box10732_7_gram0_right : Option (Grid 12) := box10732_7_gram0_rightRows.map Grid.ofRows
private theorem box10732_7_gram0_right_eq : splitChild? row10732Orientation.signs box10732_7_gram0_run0 0 0 5 10 (102998911483675) true = box10732_7_gram0_right := by decide +kernel

private def box10732_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_gram0_left.bind (run row10732Orientation.signs 11 0x4398a384938490848793403143989384439842a59384))).map Grid.toRows)
private def box10732_7_gram1_run0 : Option (Grid 12) := box10732_7_gram1_run0Rows.map Grid.ofRows
private theorem box10732_7_gram1_run0_eq : (box10732_7_gram0_left.bind (run row10732Orientation.signs 11 0x4398a384938490848793403143989384439842a59384)) = box10732_7_gram1_run0 := by decide +kernel

private theorem box10732_7_gram1_run : box10732_7_gram0_left.bind (run row10732Orientation.signs 11 0x4398a384938490848793403143989384439842a59384) = box10732_7_gram1_run0 :=
  box10732_7_gram1_run0_eq

private def box10732_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_7_gram1_run0 0 0 9 10 (128729686645062) false).map Grid.toRows)
private def box10732_7_gram1_left : Option (Grid 12) := box10732_7_gram1_leftRows.map Grid.ofRows
private theorem box10732_7_gram1_left_eq : splitChild? row10732Orientation.signs box10732_7_gram1_run0 0 0 9 10 (128729686645062) false = box10732_7_gram1_left := by decide +kernel

private def box10732_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_7_gram1_run0 0 0 9 10 (128729686645062) true).map Grid.toRows)
private def box10732_7_gram1_right : Option (Grid 12) := box10732_7_gram1_rightRows.map Grid.ofRows
private theorem box10732_7_gram1_right_eq : splitChild? row10732Orientation.signs box10732_7_gram1_run0 0 0 9 10 (128729686645062) true = box10732_7_gram1_right := by decide +kernel

private def box10732_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_gram1_left.bind (run row10732Orientation.signs 20 0x806282a082a960a88295825442a08540a054a042504242a0a08660a8a042a041a197429664a992a6))).map Grid.toRows)
private def box10732_7_gram2_run0 : Option (Grid 12) := box10732_7_gram2_run0Rows.map Grid.ofRows
private theorem box10732_7_gram2_run0_eq : (box10732_7_gram1_left.bind (run row10732Orientation.signs 20 0x806282a082a960a88295825442a08540a054a042504242a0a08660a8a042a041a197429664a992a6)) = box10732_7_gram2_run0 := by decide +kernel

private theorem box10732_7_gram2_run : box10732_7_gram1_left.bind (run row10732Orientation.signs 20 0x806282a082a960a88295825442a08540a054a042504242a0a08660a8a042a041a197429664a992a6) = box10732_7_gram2_run0 :=
  box10732_7_gram2_run0_eq

def box10732_7_gram2 : Tree 12 := .close 20 0x806282a082a960a88295825442a08540a054a042504242a0a08660a8a042a041a197429664a992a6
private theorem box10732_7_gram2_checked : box10732_7_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box10732_7_gram2_run (by decide +kernel)

private def box10732_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_gram1_right.bind (run row10732Orientation.signs 7 0x74a67483648087a6a093a7b9a394))).map Grid.toRows)
private def box10732_7_gram3_run0 : Option (Grid 12) := box10732_7_gram3_run0Rows.map Grid.ofRows
private theorem box10732_7_gram3_run0_eq : (box10732_7_gram1_right.bind (run row10732Orientation.signs 7 0x74a67483648087a6a093a7b9a394)) = box10732_7_gram3_run0 := by decide +kernel

private theorem box10732_7_gram3_run : box10732_7_gram1_right.bind (run row10732Orientation.signs 7 0x74a67483648087a6a093a7b9a394) = box10732_7_gram3_run0 :=
  box10732_7_gram3_run0_eq

private def box10732_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_7_gram3_run0 0 0 5 10 (62072756478227) false).map Grid.toRows)
private def box10732_7_gram3_left : Option (Grid 12) := box10732_7_gram3_leftRows.map Grid.ofRows
private theorem box10732_7_gram3_left_eq : splitChild? row10732Orientation.signs box10732_7_gram3_run0 0 0 5 10 (62072756478227) false = box10732_7_gram3_left := by decide +kernel

private def box10732_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_7_gram3_run0 0 0 5 10 (62072756478227) true).map Grid.toRows)
private def box10732_7_gram3_right : Option (Grid 12) := box10732_7_gram3_rightRows.map Grid.ofRows
private theorem box10732_7_gram3_right_eq : splitChild? row10732Orientation.signs box10732_7_gram3_run0 0 0 5 10 (62072756478227) true = box10732_7_gram3_right := by decide +kernel

private def box10732_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_gram3_left.bind (run row10732Orientation.signs 17 0x90849062923140313240213043104098809490629231324060a842a5a05450a2a052))).map Grid.toRows)
private def box10732_7_gram4_run0 : Option (Grid 12) := box10732_7_gram4_run0Rows.map Grid.ofRows
private theorem box10732_7_gram4_run0_eq : (box10732_7_gram3_left.bind (run row10732Orientation.signs 17 0x90849062923140313240213043104098809490629231324060a842a5a05450a2a052)) = box10732_7_gram4_run0 := by decide +kernel

private theorem box10732_7_gram4_run : box10732_7_gram3_left.bind (run row10732Orientation.signs 17 0x90849062923140313240213043104098809490629231324060a842a5a05450a2a052) = box10732_7_gram4_run0 :=
  box10732_7_gram4_run0_eq

def box10732_7_gram4 : Tree 12 := .close 17 0x90849062923140313240213043104098809490629231324060a842a5a05450a2a052
private theorem box10732_7_gram4_checked : box10732_7_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box10732_7_gram4_run (by decide +kernel)

private def box10732_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_gram3_right.bind (run row10732Orientation.signs 29 0x20a88295a094a093a0b290b2b0a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054))).map Grid.toRows)
private def box10732_7_gram5_run0 : Option (Grid 12) := box10732_7_gram5_run0Rows.map Grid.ofRows
private theorem box10732_7_gram5_run0_eq : (box10732_7_gram3_right.bind (run row10732Orientation.signs 29 0x20a88295a094a093a0b290b2b0a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054)) = box10732_7_gram5_run0 := by decide +kernel

private theorem box10732_7_gram5_run : box10732_7_gram3_right.bind (run row10732Orientation.signs 29 0x20a88295a094a093a0b290b2b0a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054) = box10732_7_gram5_run0 :=
  box10732_7_gram5_run0_eq

def box10732_7_gram5 : Tree 12 := .close 29 0x20a88295a094a093a0b290b2b0a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054
private theorem box10732_7_gram5_checked : box10732_7_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box10732_7_gram5_run (by decide +kernel)

def box10732_7_gram3 : Tree 12 := .split 7 0x74a67483648087a6a093a7b9a394 5 10 (62072756478227) box10732_7_gram4 box10732_7_gram5
private theorem box10732_7_gram3_checked : box10732_7_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_7_gram3_run box10732_7_gram3_left_eq box10732_7_gram3_right_eq box10732_7_gram4_checked box10732_7_gram5_checked

def box10732_7_gram1 : Tree 12 := .split 11 0x4398a384938490848793403143989384439842a59384 9 10 (128729686645062) box10732_7_gram2 box10732_7_gram3
private theorem box10732_7_gram1_checked : box10732_7_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_7_gram1_run box10732_7_gram1_left_eq box10732_7_gram1_right_eq box10732_7_gram2_checked box10732_7_gram3_checked

private def box10732_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_7_gram0_right.bind (run row10732Orientation.signs 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9524031))).map Grid.toRows)
private def box10732_7_gram6_run0 : Option (Grid 12) := box10732_7_gram6_run0Rows.map Grid.ofRows
private theorem box10732_7_gram6_run0_eq : (box10732_7_gram0_right.bind (run row10732Orientation.signs 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9524031)) = box10732_7_gram6_run0 := by decide +kernel

private theorem box10732_7_gram6_run : box10732_7_gram0_right.bind (run row10732Orientation.signs 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9524031) = box10732_7_gram6_run0 :=
  box10732_7_gram6_run0_eq

def box10732_7_gram6 : Tree 12 := .close 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9524031
private theorem box10732_7_gram6_checked : box10732_7_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_7_gram6_run (by decide +kernel)

def box10732_7_gram0 : Tree 12 := .split 18 0x439893842130321043989384213032104398a986b1949384439190414031438021303210 5 10 (102998911483675) box10732_7_gram1 box10732_7_gram6
private theorem box10732_7_gram0_checked : box10732_7_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_7_start = true :=
  Tree.checkToFrom_split_eq box10732_7_gram0_run box10732_7_gram0_left_eq box10732_7_gram0_right_eq box10732_7_gram1_checked box10732_7_gram6_checked

def box10732_7 : CoherenceTree 12 := .box box10732_7_gram0

theorem box10732_7_checked : box10732_7.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10732_7_gram0)
    box10732_7_start_eq box10732_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
