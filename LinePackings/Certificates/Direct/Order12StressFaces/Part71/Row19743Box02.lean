module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19743_2_start : Option (Grid 12) := box19743_2_startRows.map Grid.ofRows
private theorem box19743_2_start_eq : (some (angleStart row19743Pattern row19743Cuts (204526754952379, 204896190859312))) = box19743_2_start := by decide +kernel

private def box19743_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_start.bind (run row19743Orientation.signs 23 0x215321303210439821539843814365a270515021213032104398215398432130321043986375a265215398434381))).map Grid.toRows)
private def box19743_2_gram0_run0 : Option (Grid 12) := box19743_2_gram0_run0Rows.map Grid.ofRows
private theorem box19743_2_gram0_run0_eq : (box19743_2_start.bind (run row19743Orientation.signs 23 0x215321303210439821539843814365a270515021213032104398215398432130321043986375a265215398434381)) = box19743_2_gram0_run0 := by decide +kernel

private theorem box19743_2_gram0_run : box19743_2_start.bind (run row19743Orientation.signs 23 0x215321303210439821539843814365a270515021213032104398215398432130321043986375a265215398434381) = box19743_2_gram0_run0 :=
  box19743_2_gram0_run0_eq

private def box19743_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram0_run0 0 0 1 10 (110324860391599) false).map Grid.toRows)
private def box19743_2_gram0_left : Option (Grid 12) := box19743_2_gram0_leftRows.map Grid.ofRows
private theorem box19743_2_gram0_left_eq : splitChild? row19743Orientation.signs box19743_2_gram0_run0 0 0 1 10 (110324860391599) false = box19743_2_gram0_left := by decide +kernel

private def box19743_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram0_run0 0 0 1 10 (110324860391599) true).map Grid.toRows)
private def box19743_2_gram0_right : Option (Grid 12) := box19743_2_gram0_rightRows.map Grid.ofRows
private theorem box19743_2_gram0_right_eq : splitChild? row19743Orientation.signs box19743_2_gram0_run0 0 0 1 10 (110324860391599) true = box19743_2_gram0_right := by decide +kernel

private def box19743_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram0_left.bind (run row19743Orientation.signs 16 0x2130632032102153213032102153605250212130321064a5215354a121303210))).map Grid.toRows)
private def box19743_2_gram1_run0 : Option (Grid 12) := box19743_2_gram1_run0Rows.map Grid.ofRows
private theorem box19743_2_gram1_run0_eq : (box19743_2_gram0_left.bind (run row19743Orientation.signs 16 0x2130632032102153213032102153605250212130321064a5215354a121303210)) = box19743_2_gram1_run0 := by decide +kernel

private theorem box19743_2_gram1_run : box19743_2_gram0_left.bind (run row19743Orientation.signs 16 0x2130632032102153213032102153605250212130321064a5215354a121303210) = box19743_2_gram1_run0 :=
  box19743_2_gram1_run0_eq

private def box19743_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram1_run0 0 0 3 10 (-113498243421714) false).map Grid.toRows)
private def box19743_2_gram1_left : Option (Grid 12) := box19743_2_gram1_leftRows.map Grid.ofRows
private theorem box19743_2_gram1_left_eq : splitChild? row19743Orientation.signs box19743_2_gram1_run0 0 0 3 10 (-113498243421714) false = box19743_2_gram1_left := by decide +kernel

private def box19743_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram1_run0 0 0 3 10 (-113498243421714) true).map Grid.toRows)
private def box19743_2_gram1_right : Option (Grid 12) := box19743_2_gram1_rightRows.map Grid.ofRows
private theorem box19743_2_gram1_right_eq : splitChild? row19743Orientation.signs box19743_2_gram1_run0 0 0 3 10 (-113498243421714) true = box19743_2_gram1_right := by decide +kernel

private def box19743_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943))).map Grid.toRows)
private def box19743_2_gram2_run0 : Option (Grid 12) := box19743_2_gram2_run0Rows.map Grid.ofRows
private theorem box19743_2_gram2_run0_eq : (box19743_2_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943)) = box19743_2_gram2_run0 := by decide +kernel

private theorem box19743_2_gram2_run : box19743_2_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943) = box19743_2_gram2_run0 :=
  box19743_2_gram2_run0_eq

private def box19743_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram2_run0 0 0 1 10 (63039195157742) false).map Grid.toRows)
private def box19743_2_gram2_left : Option (Grid 12) := box19743_2_gram2_leftRows.map Grid.ofRows
private theorem box19743_2_gram2_left_eq : splitChild? row19743Orientation.signs box19743_2_gram2_run0 0 0 1 10 (63039195157742) false = box19743_2_gram2_left := by decide +kernel

private def box19743_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram2_run0 0 0 1 10 (63039195157742) true).map Grid.toRows)
private def box19743_2_gram2_right : Option (Grid 12) := box19743_2_gram2_rightRows.map Grid.ofRows
private theorem box19743_2_gram2_right_eq : splitChild? row19743Orientation.signs box19743_2_gram2_run0 0 0 1 10 (63039195157742) true = box19743_2_gram2_right := by decide +kernel

private def box19743_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251))).map Grid.toRows)
private def box19743_2_gram3_run0 : Option (Grid 12) := box19743_2_gram3_run0Rows.map Grid.ofRows
private theorem box19743_2_gram3_run0_eq : (box19743_2_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251)) = box19743_2_gram3_run0 := by decide +kernel

private theorem box19743_2_gram3_run : box19743_2_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251) = box19743_2_gram3_run0 :=
  box19743_2_gram3_run0_eq

def box19743_2_gram3 : Tree 12 := .close 7 0xa652659795a4965365a254a1a251
private theorem box19743_2_gram3_checked : box19743_2_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_2_gram3_run (by decide +kernel)

private def box19743_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram2_right.bind (run row19743Orientation.signs 22 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a16120745161a791a4a07354a1a371a051))).map Grid.toRows)
private def box19743_2_gram4_run0 : Option (Grid 12) := box19743_2_gram4_run0Rows.map Grid.ofRows
private theorem box19743_2_gram4_run0_eq : (box19743_2_gram2_right.bind (run row19743Orientation.signs 22 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a16120745161a791a4a07354a1a371a051)) = box19743_2_gram4_run0 := by decide +kernel

private theorem box19743_2_gram4_run : box19743_2_gram2_right.bind (run row19743Orientation.signs 22 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a16120745161a791a4a07354a1a371a051) = box19743_2_gram4_run0 :=
  box19743_2_gram4_run0_eq

private def box19743_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram4_run0 0 0 3 10 (-154102679803722) false).map Grid.toRows)
private def box19743_2_gram4_left : Option (Grid 12) := box19743_2_gram4_leftRows.map Grid.ofRows
private theorem box19743_2_gram4_left_eq : splitChild? row19743Orientation.signs box19743_2_gram4_run0 0 0 3 10 (-154102679803722) false = box19743_2_gram4_left := by decide +kernel

private def box19743_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_2_gram4_run0 0 0 3 10 (-154102679803722) true).map Grid.toRows)
private def box19743_2_gram4_right : Option (Grid 12) := box19743_2_gram4_rightRows.map Grid.ofRows
private theorem box19743_2_gram4_right_eq : splitChild? row19743Orientation.signs box19743_2_gram4_run0 0 0 3 10 (-154102679803722) true = box19743_2_gram4_right := by decide +kernel

private def box19743_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram4_left.bind (run row19743Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19743_2_gram5_run0 : Option (Grid 12) := box19743_2_gram5_run0Rows.map Grid.ofRows
private theorem box19743_2_gram5_run0_eq : (box19743_2_gram4_left.bind (run row19743Orientation.signs 1 0xa031)) = box19743_2_gram5_run0 := by decide +kernel

private theorem box19743_2_gram5_run : box19743_2_gram4_left.bind (run row19743Orientation.signs 1 0xa031) = box19743_2_gram5_run0 :=
  box19743_2_gram5_run0_eq

def box19743_2_gram5 : Tree 12 := .close 1 0xa031
private theorem box19743_2_gram5_checked : box19743_2_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box19743_2_gram5_run (by decide +kernel)

private def box19743_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram4_right.bind (run row19743Orientation.signs 20 0x63106197637596a491a461a460a453626532a96164a06430612063a886a763a760a487a3a0738640))).map Grid.toRows)
private def box19743_2_gram6_run0 : Option (Grid 12) := box19743_2_gram6_run0Rows.map Grid.ofRows
private theorem box19743_2_gram6_run0_eq : (box19743_2_gram4_right.bind (run row19743Orientation.signs 20 0x63106197637596a491a461a460a453626532a96164a06430612063a886a763a760a487a3a0738640)) = box19743_2_gram6_run0 := by decide +kernel

private theorem box19743_2_gram6_run : box19743_2_gram4_right.bind (run row19743Orientation.signs 20 0x63106197637596a491a461a460a453626532a96164a06430612063a886a763a760a487a3a0738640) = box19743_2_gram6_run0 :=
  box19743_2_gram6_run0_eq

def box19743_2_gram6 : Tree 12 := .close 20 0x63106197637596a491a461a460a453626532a96164a06430612063a886a763a760a487a3a0738640
private theorem box19743_2_gram6_checked : box19743_2_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box19743_2_gram6_run (by decide +kernel)

def box19743_2_gram4 : Tree 12 := .split 22 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a16120745161a791a4a07354a1a371a051 3 10 (-154102679803722) box19743_2_gram5 box19743_2_gram6
private theorem box19743_2_gram4_checked : box19743_2_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box19743_2_gram4_run box19743_2_gram4_left_eq box19743_2_gram4_right_eq box19743_2_gram5_checked box19743_2_gram6_checked

def box19743_2_gram2 : Tree 12 := .split 2 0x95a4a943 1 10 (63039195157742) box19743_2_gram3 box19743_2_gram4
private theorem box19743_2_gram2_checked : box19743_2_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_2_gram2_run box19743_2_gram2_left_eq box19743_2_gram2_right_eq box19743_2_gram3_checked box19743_2_gram4_checked

private def box19743_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram1_right.bind (run row19743Orientation.signs 15 0x216565a3a6536153215363a261a2a362536261526532a13263a863a7a253))).map Grid.toRows)
private def box19743_2_gram7_run0 : Option (Grid 12) := box19743_2_gram7_run0Rows.map Grid.ofRows
private theorem box19743_2_gram7_run0_eq : (box19743_2_gram1_right.bind (run row19743Orientation.signs 15 0x216565a3a6536153215363a261a2a362536261526532a13263a863a7a253)) = box19743_2_gram7_run0 := by decide +kernel

private theorem box19743_2_gram7_run : box19743_2_gram1_right.bind (run row19743Orientation.signs 15 0x216565a3a6536153215363a261a2a362536261526532a13263a863a7a253) = box19743_2_gram7_run0 :=
  box19743_2_gram7_run0_eq

def box19743_2_gram7 : Tree 12 := .close 15 0x216565a3a6536153215363a261a2a362536261526532a13263a863a7a253
private theorem box19743_2_gram7_checked : box19743_2_gram7.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_2_gram7_run (by decide +kernel)

def box19743_2_gram1 : Tree 12 := .split 16 0x2130632032102153213032102153605250212130321064a5215354a121303210 3 10 (-113498243421714) box19743_2_gram2 box19743_2_gram7
private theorem box19743_2_gram1_checked : box19743_2_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_2_gram1_run box19743_2_gram1_left_eq box19743_2_gram1_right_eq box19743_2_gram2_checked box19743_2_gram7_checked

private def box19743_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_2_gram0_right.bind (run row19743Orientation.signs 28 0x9231213032109276927372532153536296818671726121306120321063a761a791a47253215398436052603287a1a971a351502121303210))).map Grid.toRows)
private def box19743_2_gram8_run0 : Option (Grid 12) := box19743_2_gram8_run0Rows.map Grid.ofRows
private theorem box19743_2_gram8_run0_eq : (box19743_2_gram0_right.bind (run row19743Orientation.signs 28 0x9231213032109276927372532153536296818671726121306120321063a761a791a47253215398436052603287a1a971a351502121303210)) = box19743_2_gram8_run0 := by decide +kernel

private theorem box19743_2_gram8_run : box19743_2_gram0_right.bind (run row19743Orientation.signs 28 0x9231213032109276927372532153536296818671726121306120321063a761a791a47253215398436052603287a1a971a351502121303210) = box19743_2_gram8_run0 :=
  box19743_2_gram8_run0_eq

def box19743_2_gram8 : Tree 12 := .close 28 0x9231213032109276927372532153536296818671726121306120321063a761a791a47253215398436052603287a1a971a351502121303210
private theorem box19743_2_gram8_checked : box19743_2_gram8.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_2_gram8_run (by decide +kernel)

def box19743_2_gram0 : Tree 12 := .split 23 0x215321303210439821539843814365a270515021213032104398215398432130321043986375a265215398434381 1 10 (110324860391599) box19743_2_gram1 box19743_2_gram8
private theorem box19743_2_gram0_checked : box19743_2_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_2_start = true :=
  Tree.checkToFrom_split_eq box19743_2_gram0_run box19743_2_gram0_left_eq box19743_2_gram0_right_eq box19743_2_gram1_checked box19743_2_gram8_checked

def box19743_2 : CoherenceTree 12 := .box box19743_2_gram0

theorem box19743_2_checked : box19743_2.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19743_2_gram0)
    box19743_2_start_eq box19743_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
