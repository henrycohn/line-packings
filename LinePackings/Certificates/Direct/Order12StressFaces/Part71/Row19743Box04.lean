module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19743_4_start : Option (Grid 12) := box19743_4_startRows.map Grid.ofRows
private theorem box19743_4_start_eq : (some (angleStart row19743Pattern row19743Cuts (205265626766245, 205635062673177))) = box19743_4_start := by decide +kernel

private def box19743_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_start.bind (run row19743Orientation.signs 19 0x215321303210215365a29571705154315021213032104398a2652153984365a2438021303210))).map Grid.toRows)
private def box19743_4_gram0_run0 : Option (Grid 12) := box19743_4_gram0_run0Rows.map Grid.ofRows
private theorem box19743_4_gram0_run0_eq : (box19743_4_start.bind (run row19743Orientation.signs 19 0x215321303210215365a29571705154315021213032104398a2652153984365a2438021303210)) = box19743_4_gram0_run0 := by decide +kernel

private theorem box19743_4_gram0_run : box19743_4_start.bind (run row19743Orientation.signs 19 0x215321303210215365a29571705154315021213032104398a2652153984365a2438021303210) = box19743_4_gram0_run0 :=
  box19743_4_gram0_run0_eq

private def box19743_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram0_run0 0 0 1 10 (111770001300543) false).map Grid.toRows)
private def box19743_4_gram0_left : Option (Grid 12) := box19743_4_gram0_leftRows.map Grid.ofRows
private theorem box19743_4_gram0_left_eq : splitChild? row19743Orientation.signs box19743_4_gram0_run0 0 0 1 10 (111770001300543) false = box19743_4_gram0_left := by decide +kernel

private def box19743_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram0_run0 0 0 1 10 (111770001300543) true).map Grid.toRows)
private def box19743_4_gram0_right : Option (Grid 12) := box19743_4_gram0_rightRows.map Grid.ofRows
private theorem box19743_4_gram0_right_eq : splitChild? row19743Orientation.signs box19743_4_gram0_run0 0 0 1 10 (111770001300543) true = box19743_4_gram0_right := by decide +kernel

private def box19743_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram0_left.bind (run row19743Orientation.signs 18 0x632061206052603250212130321021532130321021532130321021532130321064a554a1))).map Grid.toRows)
private def box19743_4_gram1_run0 : Option (Grid 12) := box19743_4_gram1_run0Rows.map Grid.ofRows
private theorem box19743_4_gram1_run0_eq : (box19743_4_gram0_left.bind (run row19743Orientation.signs 18 0x632061206052603250212130321021532130321021532130321021532130321064a554a1)) = box19743_4_gram1_run0 := by decide +kernel

private theorem box19743_4_gram1_run : box19743_4_gram0_left.bind (run row19743Orientation.signs 18 0x632061206052603250212130321021532130321021532130321021532130321064a554a1) = box19743_4_gram1_run0 :=
  box19743_4_gram1_run0_eq

private def box19743_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram1_run0 0 0 3 10 (-115988128491486) false).map Grid.toRows)
private def box19743_4_gram1_left : Option (Grid 12) := box19743_4_gram1_leftRows.map Grid.ofRows
private theorem box19743_4_gram1_left_eq : splitChild? row19743Orientation.signs box19743_4_gram1_run0 0 0 3 10 (-115988128491486) false = box19743_4_gram1_left := by decide +kernel

private def box19743_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram1_run0 0 0 3 10 (-115988128491486) true).map Grid.toRows)
private def box19743_4_gram1_right : Option (Grid 12) := box19743_4_gram1_rightRows.map Grid.ofRows
private theorem box19743_4_gram1_right_eq : splitChild? row19743Orientation.signs box19743_4_gram1_run0 0 0 3 10 (-115988128491486) true = box19743_4_gram1_right := by decide +kernel

private def box19743_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943))).map Grid.toRows)
private def box19743_4_gram2_run0 : Option (Grid 12) := box19743_4_gram2_run0Rows.map Grid.ofRows
private theorem box19743_4_gram2_run0_eq : (box19743_4_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943)) = box19743_4_gram2_run0 := by decide +kernel

private theorem box19743_4_gram2_run : box19743_4_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943) = box19743_4_gram2_run0 :=
  box19743_4_gram2_run0_eq

private def box19743_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram2_run0 0 0 1 10 (64837470614226) false).map Grid.toRows)
private def box19743_4_gram2_left : Option (Grid 12) := box19743_4_gram2_leftRows.map Grid.ofRows
private theorem box19743_4_gram2_left_eq : splitChild? row19743Orientation.signs box19743_4_gram2_run0 0 0 1 10 (64837470614226) false = box19743_4_gram2_left := by decide +kernel

private def box19743_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram2_run0 0 0 1 10 (64837470614226) true).map Grid.toRows)
private def box19743_4_gram2_right : Option (Grid 12) := box19743_4_gram2_rightRows.map Grid.ofRows
private theorem box19743_4_gram2_right_eq : splitChild? row19743Orientation.signs box19743_4_gram2_run0 0 0 1 10 (64837470614226) true = box19743_4_gram2_right := by decide +kernel

private def box19743_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251))).map Grid.toRows)
private def box19743_4_gram3_run0 : Option (Grid 12) := box19743_4_gram3_run0Rows.map Grid.ofRows
private theorem box19743_4_gram3_run0_eq : (box19743_4_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251)) = box19743_4_gram3_run0 := by decide +kernel

private theorem box19743_4_gram3_run : box19743_4_gram2_left.bind (run row19743Orientation.signs 7 0xa652659795a4965365a254a1a251) = box19743_4_gram3_run0 :=
  box19743_4_gram3_run0_eq

def box19743_4_gram3 : Tree 12 := .close 7 0xa652659795a4965365a254a1a251
private theorem box19743_4_gram3_checked : box19743_4_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_4_gram3_run (by decide +kernel)

private def box19743_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram2_right.bind (run row19743Orientation.signs 7 0x649796a1745161a791a454a1a051))).map Grid.toRows)
private def box19743_4_gram4_run0 : Option (Grid 12) := box19743_4_gram4_run0Rows.map Grid.ofRows
private theorem box19743_4_gram4_run0_eq : (box19743_4_gram2_right.bind (run row19743Orientation.signs 7 0x649796a1745161a791a454a1a051)) = box19743_4_gram4_run0 := by decide +kernel

private theorem box19743_4_gram4_run : box19743_4_gram2_right.bind (run row19743Orientation.signs 7 0x649796a1745161a791a454a1a051) = box19743_4_gram4_run0 :=
  box19743_4_gram4_run0_eq

private def box19743_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram4_run0 0 0 3 10 (-154713505424936) false).map Grid.toRows)
private def box19743_4_gram4_left : Option (Grid 12) := box19743_4_gram4_leftRows.map Grid.ofRows
private theorem box19743_4_gram4_left_eq : splitChild? row19743Orientation.signs box19743_4_gram4_run0 0 0 3 10 (-154713505424936) false = box19743_4_gram4_left := by decide +kernel

private def box19743_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_4_gram4_run0 0 0 3 10 (-154713505424936) true).map Grid.toRows)
private def box19743_4_gram4_right : Option (Grid 12) := box19743_4_gram4_rightRows.map Grid.ofRows
private theorem box19743_4_gram4_right_eq : splitChild? row19743Orientation.signs box19743_4_gram4_run0 0 0 3 10 (-154713505424936) true = box19743_4_gram4_right := by decide +kernel

private def box19743_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram4_left.bind (run row19743Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19743_4_gram5_run0 : Option (Grid 12) := box19743_4_gram5_run0Rows.map Grid.ofRows
private theorem box19743_4_gram5_run0_eq : (box19743_4_gram4_left.bind (run row19743Orientation.signs 1 0xa031)) = box19743_4_gram5_run0 := by decide +kernel

private theorem box19743_4_gram5_run : box19743_4_gram4_left.bind (run row19743Orientation.signs 1 0xa031) = box19743_4_gram5_run0 :=
  box19743_4_gram5_run0_eq

def box19743_4_gram5 : Tree 12 := .close 1 0xa031
private theorem box19743_4_gram5_checked : box19743_4_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box19743_4_gram5_run (by decide +kernel)

private def box19743_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram4_right.bind (run row19743Orientation.signs 19 0x619791a49653615353626532a96163206120321095a491a421535362a961612063a760a4a073))).map Grid.toRows)
private def box19743_4_gram6_run0 : Option (Grid 12) := box19743_4_gram6_run0Rows.map Grid.ofRows
private theorem box19743_4_gram6_run0_eq : (box19743_4_gram4_right.bind (run row19743Orientation.signs 19 0x619791a49653615353626532a96163206120321095a491a421535362a961612063a760a4a073)) = box19743_4_gram6_run0 := by decide +kernel

private theorem box19743_4_gram6_run : box19743_4_gram4_right.bind (run row19743Orientation.signs 19 0x619791a49653615353626532a96163206120321095a491a421535362a961612063a760a4a073) = box19743_4_gram6_run0 :=
  box19743_4_gram6_run0_eq

def box19743_4_gram6 : Tree 12 := .close 19 0x619791a49653615353626532a96163206120321095a491a421535362a961612063a760a4a073
private theorem box19743_4_gram6_checked : box19743_4_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box19743_4_gram6_run (by decide +kernel)

def box19743_4_gram4 : Tree 12 := .split 7 0x649796a1745161a791a454a1a051 3 10 (-154713505424936) box19743_4_gram5 box19743_4_gram6
private theorem box19743_4_gram4_checked : box19743_4_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box19743_4_gram4_run box19743_4_gram4_left_eq box19743_4_gram4_right_eq box19743_4_gram5_checked box19743_4_gram6_checked

def box19743_4_gram2 : Tree 12 := .split 2 0x95a4a943 1 10 (64837470614226) box19743_4_gram3 box19743_4_gram4
private theorem box19743_4_gram2_checked : box19743_4_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_4_gram2_run box19743_4_gram2_left_eq box19743_4_gram2_right_eq box19743_4_gram3_checked box19743_4_gram4_checked

private def box19743_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram1_right.bind (run row19743Orientation.signs 10 0x327663a5725363a2a3625362653263a863a7a253))).map Grid.toRows)
private def box19743_4_gram7_run0 : Option (Grid 12) := box19743_4_gram7_run0Rows.map Grid.ofRows
private theorem box19743_4_gram7_run0_eq : (box19743_4_gram1_right.bind (run row19743Orientation.signs 10 0x327663a5725363a2a3625362653263a863a7a253)) = box19743_4_gram7_run0 := by decide +kernel

private theorem box19743_4_gram7_run : box19743_4_gram1_right.bind (run row19743Orientation.signs 10 0x327663a5725363a2a3625362653263a863a7a253) = box19743_4_gram7_run0 :=
  box19743_4_gram7_run0_eq

def box19743_4_gram7 : Tree 12 := .close 10 0x327663a5725363a2a3625362653263a863a7a253
private theorem box19743_4_gram7_checked : box19743_4_gram7.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_4_gram7_run (by decide +kernel)

def box19743_4_gram1 : Tree 12 := .split 18 0x632061206052603250212130321021532130321021532130321021532130321064a554a1 3 10 (-115988128491486) box19743_4_gram2 box19743_4_gram7
private theorem box19743_4_gram1_checked : box19743_4_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_4_gram1_run box19743_4_gram1_left_eq box19743_4_gram1_right_eq box19743_4_gram2_checked box19743_4_gram7_checked

private def box19743_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_4_gram0_right.bind (run row19743Orientation.signs 28 0x923121303210927692739653725321535362653272616120321063a863a761a795a491a4a9837253215360526032a971a351502121303210))).map Grid.toRows)
private def box19743_4_gram8_run0 : Option (Grid 12) := box19743_4_gram8_run0Rows.map Grid.ofRows
private theorem box19743_4_gram8_run0_eq : (box19743_4_gram0_right.bind (run row19743Orientation.signs 28 0x923121303210927692739653725321535362653272616120321063a863a761a795a491a4a9837253215360526032a971a351502121303210)) = box19743_4_gram8_run0 := by decide +kernel

private theorem box19743_4_gram8_run : box19743_4_gram0_right.bind (run row19743Orientation.signs 28 0x923121303210927692739653725321535362653272616120321063a863a761a795a491a4a9837253215360526032a971a351502121303210) = box19743_4_gram8_run0 :=
  box19743_4_gram8_run0_eq

def box19743_4_gram8 : Tree 12 := .close 28 0x923121303210927692739653725321535362653272616120321063a863a761a795a491a4a9837253215360526032a971a351502121303210
private theorem box19743_4_gram8_checked : box19743_4_gram8.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_4_gram8_run (by decide +kernel)

def box19743_4_gram0 : Tree 12 := .split 19 0x215321303210215365a29571705154315021213032104398a2652153984365a2438021303210 1 10 (111770001300543) box19743_4_gram1 box19743_4_gram8
private theorem box19743_4_gram0_checked : box19743_4_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_4_start = true :=
  Tree.checkToFrom_split_eq box19743_4_gram0_run box19743_4_gram0_left_eq box19743_4_gram0_right_eq box19743_4_gram1_checked box19743_4_gram8_checked

def box19743_4 : CoherenceTree 12 := .box box19743_4_gram0

theorem box19743_4_checked : box19743_4.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19743_4_gram0)
    box19743_4_start_eq box19743_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
