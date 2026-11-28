module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box19743_3_start : Option (Grid 12) := box19743_3_startRows.map Grid.ofRows
private theorem box19743_3_start_eq : (some (angleStart row19743Pattern row19743Cuts (204896190859312, 205265626766245))) = box19743_3_start := by decide +kernel

private def box19743_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_start.bind (run row19743Orientation.signs 30 0x215321303210215321303210439821539843814365a23210213032104398a2652153984365a27051502121303210a2659184215365a2438021303210))).map Grid.toRows)
private def box19743_3_gram0_run0 : Option (Grid 12) := box19743_3_gram0_run0Rows.map Grid.ofRows
private theorem box19743_3_gram0_run0_eq : (box19743_3_start.bind (run row19743Orientation.signs 30 0x215321303210215321303210439821539843814365a23210213032104398a2652153984365a27051502121303210a2659184215365a2438021303210)) = box19743_3_gram0_run0 := by decide +kernel

private theorem box19743_3_gram0_run : box19743_3_start.bind (run row19743Orientation.signs 30 0x215321303210215321303210439821539843814365a23210213032104398a2652153984365a27051502121303210a2659184215365a2438021303210) = box19743_3_gram0_run0 :=
  box19743_3_gram0_run0_eq

private def box19743_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram0_run0 0 0 1 10 (111046945961443) false).map Grid.toRows)
private def box19743_3_gram0_left : Option (Grid 12) := box19743_3_gram0_leftRows.map Grid.ofRows
private theorem box19743_3_gram0_left_eq : splitChild? row19743Orientation.signs box19743_3_gram0_run0 0 0 1 10 (111046945961443) false = box19743_3_gram0_left := by decide +kernel

private def box19743_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram0_run0 0 0 1 10 (111046945961443) true).map Grid.toRows)
private def box19743_3_gram0_right : Option (Grid 12) := box19743_3_gram0_rightRows.map Grid.ofRows
private theorem box19743_3_gram0_right_eq : splitChild? row19743Orientation.signs box19743_3_gram0_run0 0 0 1 10 (111046945961443) true = box19743_3_gram0_right := by decide +kernel

private def box19743_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram0_left.bind (run row19743Orientation.signs 21 0x632061206052603250212130321021532130321021532130321021532130321064a5215354a121303210))).map Grid.toRows)
private def box19743_3_gram1_run0 : Option (Grid 12) := box19743_3_gram1_run0Rows.map Grid.ofRows
private theorem box19743_3_gram1_run0_eq : (box19743_3_gram0_left.bind (run row19743Orientation.signs 21 0x632061206052603250212130321021532130321021532130321021532130321064a5215354a121303210)) = box19743_3_gram1_run0 := by decide +kernel

private theorem box19743_3_gram1_run : box19743_3_gram0_left.bind (run row19743Orientation.signs 21 0x632061206052603250212130321021532130321021532130321021532130321064a5215354a121303210) = box19743_3_gram1_run0 :=
  box19743_3_gram1_run0_eq

private def box19743_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram1_run0 0 0 3 10 (-114720136960615) false).map Grid.toRows)
private def box19743_3_gram1_left : Option (Grid 12) := box19743_3_gram1_leftRows.map Grid.ofRows
private theorem box19743_3_gram1_left_eq : splitChild? row19743Orientation.signs box19743_3_gram1_run0 0 0 3 10 (-114720136960615) false = box19743_3_gram1_left := by decide +kernel

private def box19743_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram1_run0 0 0 3 10 (-114720136960615) true).map Grid.toRows)
private def box19743_3_gram1_right : Option (Grid 12) := box19743_3_gram1_rightRows.map Grid.ofRows
private theorem box19743_3_gram1_right_eq : splitChild? row19743Orientation.signs box19743_3_gram1_run0 0 0 3 10 (-114720136960615) true = box19743_3_gram1_right := by decide +kernel

private def box19743_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943))).map Grid.toRows)
private def box19743_3_gram2_run0 : Option (Grid 12) := box19743_3_gram2_run0Rows.map Grid.ofRows
private theorem box19743_3_gram2_run0_eq : (box19743_3_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943)) = box19743_3_gram2_run0 := by decide +kernel

private theorem box19743_3_gram2_run : box19743_3_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943) = box19743_3_gram2_run0 :=
  box19743_3_gram2_run0_eq

private def box19743_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram2_run0 0 0 1 10 (63937605559042) false).map Grid.toRows)
private def box19743_3_gram2_left : Option (Grid 12) := box19743_3_gram2_leftRows.map Grid.ofRows
private theorem box19743_3_gram2_left_eq : splitChild? row19743Orientation.signs box19743_3_gram2_run0 0 0 1 10 (63937605559042) false = box19743_3_gram2_left := by decide +kernel

private def box19743_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram2_run0 0 0 1 10 (63937605559042) true).map Grid.toRows)
private def box19743_3_gram2_right : Option (Grid 12) := box19743_3_gram2_rightRows.map Grid.ofRows
private theorem box19743_3_gram2_right_eq : splitChild? row19743Orientation.signs box19743_3_gram2_run0 0 0 1 10 (63937605559042) true = box19743_3_gram2_right := by decide +kernel

private def box19743_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram2_left.bind (run row19743Orientation.signs 10 0xa652a25121303210659721a595a4a154965354a1))).map Grid.toRows)
private def box19743_3_gram3_run0 : Option (Grid 12) := box19743_3_gram3_run0Rows.map Grid.ofRows
private theorem box19743_3_gram3_run0_eq : (box19743_3_gram2_left.bind (run row19743Orientation.signs 10 0xa652a25121303210659721a595a4a154965354a1)) = box19743_3_gram3_run0 := by decide +kernel

private theorem box19743_3_gram3_run : box19743_3_gram2_left.bind (run row19743Orientation.signs 10 0xa652a25121303210659721a595a4a154965354a1) = box19743_3_gram3_run0 :=
  box19743_3_gram3_run0_eq

def box19743_3_gram3 : Tree 12 := .close 10 0xa652a25121303210659721a595a4a154965354a1
private theorem box19743_3_gram3_checked : box19743_3_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_3_gram3_run (by decide +kernel)

private def box19743_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram2_right.bind (run row19743Orientation.signs 30 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1745161a795a491a4a07354a1a371a051))).map Grid.toRows)
private def box19743_3_gram4_run0 : Option (Grid 12) := box19743_3_gram4_run0Rows.map Grid.ofRows
private theorem box19743_3_gram4_run0_eq : (box19743_3_gram2_right.bind (run row19743Orientation.signs 30 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1745161a795a491a4a07354a1a371a051)) = box19743_3_gram4_run0 := by decide +kernel

private theorem box19743_3_gram4_run : box19743_3_gram2_right.bind (run row19743Orientation.signs 30 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1745161a795a491a4a07354a1a371a051) = box19743_3_gram4_run0 :=
  box19743_3_gram4_run0_eq

private def box19743_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram4_run0 0 0 3 10 (-154399740924960) false).map Grid.toRows)
private def box19743_3_gram4_left : Option (Grid 12) := box19743_3_gram4_leftRows.map Grid.ofRows
private theorem box19743_3_gram4_left_eq : splitChild? row19743Orientation.signs box19743_3_gram4_run0 0 0 3 10 (-154399740924960) false = box19743_3_gram4_left := by decide +kernel

private def box19743_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_3_gram4_run0 0 0 3 10 (-154399740924960) true).map Grid.toRows)
private def box19743_3_gram4_right : Option (Grid 12) := box19743_3_gram4_rightRows.map Grid.ofRows
private theorem box19743_3_gram4_right_eq : splitChild? row19743Orientation.signs box19743_3_gram4_run0 0 0 3 10 (-154399740924960) true = box19743_3_gram4_right := by decide +kernel

private def box19743_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram4_left.bind (run row19743Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19743_3_gram5_run0 : Option (Grid 12) := box19743_3_gram5_run0Rows.map Grid.ofRows
private theorem box19743_3_gram5_run0_eq : (box19743_3_gram4_left.bind (run row19743Orientation.signs 1 0xa031)) = box19743_3_gram5_run0 := by decide +kernel

private theorem box19743_3_gram5_run : box19743_3_gram4_left.bind (run row19743Orientation.signs 1 0xa031) = box19743_3_gram5_run0 :=
  box19743_3_gram5_run0_eq

def box19743_3_gram5 : Tree 12 := .close 1 0xa031
private theorem box19743_3_gram5_checked : box19743_3_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box19743_3_gram5_run (by decide +kernel)

private def box19743_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram4_right.bind (run row19743Orientation.signs 22 0x53626532635161203210659795a460a496536453215353626532a961612063a886a763a760a487a3a0738640))).map Grid.toRows)
private def box19743_3_gram6_run0 : Option (Grid 12) := box19743_3_gram6_run0Rows.map Grid.ofRows
private theorem box19743_3_gram6_run0_eq : (box19743_3_gram4_right.bind (run row19743Orientation.signs 22 0x53626532635161203210659795a460a496536453215353626532a961612063a886a763a760a487a3a0738640)) = box19743_3_gram6_run0 := by decide +kernel

private theorem box19743_3_gram6_run : box19743_3_gram4_right.bind (run row19743Orientation.signs 22 0x53626532635161203210659795a460a496536453215353626532a961612063a886a763a760a487a3a0738640) = box19743_3_gram6_run0 :=
  box19743_3_gram6_run0_eq

def box19743_3_gram6 : Tree 12 := .close 22 0x53626532635161203210659795a460a496536453215353626532a961612063a886a763a760a487a3a0738640
private theorem box19743_3_gram6_checked : box19743_3_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box19743_3_gram6_run (by decide +kernel)

def box19743_3_gram4 : Tree 12 := .split 30 0x649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1612060a4649796a1745161a795a491a4a07354a1a371a051 3 10 (-154399740924960) box19743_3_gram5 box19743_3_gram6
private theorem box19743_3_gram4_checked : box19743_3_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box19743_3_gram4_run box19743_3_gram4_left_eq box19743_3_gram4_right_eq box19743_3_gram5_checked box19743_3_gram6_checked

def box19743_3_gram2 : Tree 12 := .split 2 0x95a4a943 1 10 (63937605559042) box19743_3_gram3 box19743_3_gram4
private theorem box19743_3_gram2_checked : box19743_3_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_3_gram2_run box19743_3_gram2_left_eq box19743_3_gram2_right_eq box19743_3_gram3_checked box19743_3_gram4_checked

private def box19743_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram1_right.bind (run row19743Orientation.signs 10 0x63a5637565a363a2a3625362653263a863a7a253))).map Grid.toRows)
private def box19743_3_gram7_run0 : Option (Grid 12) := box19743_3_gram7_run0Rows.map Grid.ofRows
private theorem box19743_3_gram7_run0_eq : (box19743_3_gram1_right.bind (run row19743Orientation.signs 10 0x63a5637565a363a2a3625362653263a863a7a253)) = box19743_3_gram7_run0 := by decide +kernel

private theorem box19743_3_gram7_run : box19743_3_gram1_right.bind (run row19743Orientation.signs 10 0x63a5637565a363a2a3625362653263a863a7a253) = box19743_3_gram7_run0 :=
  box19743_3_gram7_run0_eq

def box19743_3_gram7 : Tree 12 := .close 10 0x63a5637565a363a2a3625362653263a863a7a253
private theorem box19743_3_gram7_checked : box19743_3_gram7.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_3_gram7_run (by decide +kernel)

def box19743_3_gram1 : Tree 12 := .split 21 0x632061206052603250212130321021532130321021532130321021532130321064a5215354a121303210 3 10 (-114720136960615) box19743_3_gram2 box19743_3_gram7
private theorem box19743_3_gram1_checked : box19743_3_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_3_gram1_run box19743_3_gram1_left_eq box19743_3_gram1_right_eq box19743_3_gram2_checked box19743_3_gram7_checked

private def box19743_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_3_gram0_right.bind (run row19743Orientation.signs 22 0x92312130321092769273725321535362968186717261612063a761a791a472536052603287a1a971a3515021))).map Grid.toRows)
private def box19743_3_gram8_run0 : Option (Grid 12) := box19743_3_gram8_run0Rows.map Grid.ofRows
private theorem box19743_3_gram8_run0_eq : (box19743_3_gram0_right.bind (run row19743Orientation.signs 22 0x92312130321092769273725321535362968186717261612063a761a791a472536052603287a1a971a3515021)) = box19743_3_gram8_run0 := by decide +kernel

private theorem box19743_3_gram8_run : box19743_3_gram0_right.bind (run row19743Orientation.signs 22 0x92312130321092769273725321535362968186717261612063a761a791a472536052603287a1a971a3515021) = box19743_3_gram8_run0 :=
  box19743_3_gram8_run0_eq

def box19743_3_gram8 : Tree 12 := .close 22 0x92312130321092769273725321535362968186717261612063a761a791a472536052603287a1a971a3515021
private theorem box19743_3_gram8_checked : box19743_3_gram8.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_3_gram8_run (by decide +kernel)

def box19743_3_gram0 : Tree 12 := .split 30 0x215321303210215321303210439821539843814365a23210213032104398a2652153984365a27051502121303210a2659184215365a2438021303210 1 10 (111046945961443) box19743_3_gram1 box19743_3_gram8
private theorem box19743_3_gram0_checked : box19743_3_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_3_start = true :=
  Tree.checkToFrom_split_eq box19743_3_gram0_run box19743_3_gram0_left_eq box19743_3_gram0_right_eq box19743_3_gram1_checked box19743_3_gram8_checked

def box19743_3 : CoherenceTree 12 := .box box19743_3_gram0

theorem box19743_3_checked : box19743_3.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box19743_3_gram0)
    box19743_3_start_eq box19743_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
