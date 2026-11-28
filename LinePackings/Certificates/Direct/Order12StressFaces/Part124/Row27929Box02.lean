module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27929_2_start : Option (Grid 12) := box27929_2_startRows.map Grid.ofRows
private theorem box27929_2_start_eq : (some (angleStart row27929Pattern row27929Cuts (204896190859312, 205265626766245))) = box27929_2_start := by decide +kernel

private def box27929_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_start.bind (run row27929Orientation.signs 13 0x32102130321075b852b32130321085a1213032b6a184b6537092))).map Grid.toRows)
private def box27929_2_gram0_run0 : Option (Grid 12) := box27929_2_gram0_run0Rows.map Grid.ofRows
private theorem box27929_2_gram0_run0_eq : (box27929_2_start.bind (run row27929Orientation.signs 13 0x32102130321075b852b32130321085a1213032b6a184b6537092)) = box27929_2_gram0_run0 := by decide +kernel

private theorem box27929_2_gram0_run : box27929_2_start.bind (run row27929Orientation.signs 13 0x32102130321075b852b32130321085a1213032b6a184b6537092) = box27929_2_gram0_run0 :=
  box27929_2_gram0_run0_eq

private def box27929_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_2_gram0_run0 0 0 3 7 (102058571644607) false).map Grid.toRows)
private def box27929_2_gram0_left : Option (Grid 12) := box27929_2_gram0_leftRows.map Grid.ofRows
private theorem box27929_2_gram0_left_eq : splitChild? row27929Orientation.signs box27929_2_gram0_run0 0 0 3 7 (102058571644607) false = box27929_2_gram0_left := by decide +kernel

private def box27929_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_2_gram0_run0 0 0 3 7 (102058571644607) true).map Grid.toRows)
private def box27929_2_gram0_right : Option (Grid 12) := box27929_2_gram0_rightRows.map Grid.ofRows
private theorem box27929_2_gram0_right_eq : splitChild? row27929Orientation.signs box27929_2_gram0_run0 0 0 3 7 (102058571644607) true = box27929_2_gram0_right := by decide +kernel

private def box27929_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_gram0_left.bind (run row27929Orientation.signs 4 0x507354a885b775b3))).map Grid.toRows)
private def box27929_2_gram1_run0 : Option (Grid 12) := box27929_2_gram1_run0Rows.map Grid.ofRows
private theorem box27929_2_gram1_run0_eq : (box27929_2_gram0_left.bind (run row27929Orientation.signs 4 0x507354a885b775b3)) = box27929_2_gram1_run0 := by decide +kernel

private theorem box27929_2_gram1_run : box27929_2_gram0_left.bind (run row27929Orientation.signs 4 0x507354a885b775b3) = box27929_2_gram1_run0 :=
  box27929_2_gram1_run0_eq

private def box27929_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_2_gram1_run0 0 0 0 7 (65373221810507) false).map Grid.toRows)
private def box27929_2_gram1_left : Option (Grid 12) := box27929_2_gram1_leftRows.map Grid.ofRows
private theorem box27929_2_gram1_left_eq : splitChild? row27929Orientation.signs box27929_2_gram1_run0 0 0 0 7 (65373221810507) false = box27929_2_gram1_left := by decide +kernel

private def box27929_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_2_gram1_run0 0 0 0 7 (65373221810507) true).map Grid.toRows)
private def box27929_2_gram1_right : Option (Grid 12) := box27929_2_gram1_rightRows.map Grid.ofRows
private theorem box27929_2_gram1_right_eq : splitChild? row27929Orientation.signs box27929_2_gram1_run0 0 0 0 7 (65373221810507) true = box27929_2_gram1_right := by decide +kernel

private def box27929_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_gram1_left.bind (run row27929Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box27929_2_gram2_run0 : Option (Grid 12) := box27929_2_gram2_run0Rows.map Grid.ofRows
private theorem box27929_2_gram2_run0_eq : (box27929_2_gram1_left.bind (run row27929Orientation.signs 3 0x754154707130)) = box27929_2_gram2_run0 := by decide +kernel

private theorem box27929_2_gram2_run : box27929_2_gram1_left.bind (run row27929Orientation.signs 3 0x754154707130) = box27929_2_gram2_run0 :=
  box27929_2_gram2_run0_eq

def box27929_2_gram2 : Tree 12 := .close 3 0x754154707130
private theorem box27929_2_gram2_checked : box27929_2_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27929_2_gram2_run (by decide +kernel)

private def box27929_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_gram1_right.bind (run row27929Orientation.signs 2 0x64a99470))).map Grid.toRows)
private def box27929_2_gram3_run0 : Option (Grid 12) := box27929_2_gram3_run0Rows.map Grid.ofRows
private theorem box27929_2_gram3_run0_eq : (box27929_2_gram1_right.bind (run row27929Orientation.signs 2 0x64a99470)) = box27929_2_gram3_run0 := by decide +kernel

private theorem box27929_2_gram3_run : box27929_2_gram1_right.bind (run row27929Orientation.signs 2 0x64a99470) = box27929_2_gram3_run0 :=
  box27929_2_gram3_run0_eq

private def box27929_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_2_gram3_run0 0 0 3 7 (61774546010186) false).map Grid.toRows)
private def box27929_2_gram3_left : Option (Grid 12) := box27929_2_gram3_leftRows.map Grid.ofRows
private theorem box27929_2_gram3_left_eq : splitChild? row27929Orientation.signs box27929_2_gram3_run0 0 0 3 7 (61774546010186) false = box27929_2_gram3_left := by decide +kernel

private def box27929_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_2_gram3_run0 0 0 3 7 (61774546010186) true).map Grid.toRows)
private def box27929_2_gram3_right : Option (Grid 12) := box27929_2_gram3_rightRows.map Grid.ofRows
private theorem box27929_2_gram3_right_eq : splitChild? row27929Orientation.signs box27929_2_gram3_run0 0 0 3 7 (61774546010186) true = box27929_2_gram3_right := by decide +kernel

private def box27929_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_gram3_left.bind (run row27929Orientation.signs 18 0x607460727062405164a854a885b776b38673607350737653763276815471754132707130))).map Grid.toRows)
private def box27929_2_gram4_run0 : Option (Grid 12) := box27929_2_gram4_run0Rows.map Grid.ofRows
private theorem box27929_2_gram4_run0_eq : (box27929_2_gram3_left.bind (run row27929Orientation.signs 18 0x607460727062405164a854a885b776b38673607350737653763276815471754132707130)) = box27929_2_gram4_run0 := by decide +kernel

private theorem box27929_2_gram4_run : box27929_2_gram3_left.bind (run row27929Orientation.signs 18 0x607460727062405164a854a885b776b38673607350737653763276815471754132707130) = box27929_2_gram4_run0 :=
  box27929_2_gram4_run0_eq

def box27929_2_gram4 : Tree 12 := .close 18 0x607460727062405164a854a885b776b38673607350737653763276815471754132707130
private theorem box27929_2_gram4_checked : box27929_2_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27929_2_gram4_run (by decide +kernel)

private def box27929_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_gram3_right.bind (run row27929Orientation.signs 17 0xa7545471a7517541713054a885b7a17575b37092532121303297b387978390737130))).map Grid.toRows)
private def box27929_2_gram5_run0 : Option (Grid 12) := box27929_2_gram5_run0Rows.map Grid.ofRows
private theorem box27929_2_gram5_run0_eq : (box27929_2_gram3_right.bind (run row27929Orientation.signs 17 0xa7545471a7517541713054a885b7a17575b37092532121303297b387978390737130)) = box27929_2_gram5_run0 := by decide +kernel

private theorem box27929_2_gram5_run : box27929_2_gram3_right.bind (run row27929Orientation.signs 17 0xa7545471a7517541713054a885b7a17575b37092532121303297b387978390737130) = box27929_2_gram5_run0 :=
  box27929_2_gram5_run0_eq

def box27929_2_gram5 : Tree 12 := .close 17 0xa7545471a7517541713054a885b7a17575b37092532121303297b387978390737130
private theorem box27929_2_gram5_checked : box27929_2_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27929_2_gram5_run (by decide +kernel)

def box27929_2_gram3 : Tree 12 := .split 2 0x64a99470 3 7 (61774546010186) box27929_2_gram4 box27929_2_gram5
private theorem box27929_2_gram3_checked : box27929_2_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_2_gram3_run box27929_2_gram3_left_eq box27929_2_gram3_right_eq box27929_2_gram4_checked box27929_2_gram5_checked

def box27929_2_gram1 : Tree 12 := .split 4 0x507354a885b775b3 0 7 (65373221810507) box27929_2_gram2 box27929_2_gram3
private theorem box27929_2_gram1_checked : box27929_2_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_2_gram1_run box27929_2_gram1_left_eq box27929_2_gram1_right_eq box27929_2_gram2_checked box27929_2_gram3_checked

private def box27929_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_2_gram0_right.bind (run row27929Orientation.signs 26 0x32103287829321303210328782932130321032878293213032103287829332702130732032107032213032103270213070323270))).map Grid.toRows)
private def box27929_2_gram6_run0 : Option (Grid 12) := box27929_2_gram6_run0Rows.map Grid.ofRows
private theorem box27929_2_gram6_run0_eq : (box27929_2_gram0_right.bind (run row27929Orientation.signs 26 0x32103287829321303210328782932130321032878293213032103287829332702130732032107032213032103270213070323270)) = box27929_2_gram6_run0 := by decide +kernel

private theorem box27929_2_gram6_run : box27929_2_gram0_right.bind (run row27929Orientation.signs 26 0x32103287829321303210328782932130321032878293213032103287829332702130732032107032213032103270213070323270) = box27929_2_gram6_run0 :=
  box27929_2_gram6_run0_eq

def box27929_2_gram6 : Tree 12 := .close 26 0x32103287829321303210328782932130321032878293213032103287829332702130732032107032213032103270213070323270
private theorem box27929_2_gram6_checked : box27929_2_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27929_2_gram6_run (by decide +kernel)

def box27929_2_gram0 : Tree 12 := .split 13 0x32102130321075b852b32130321085a1213032b6a184b6537092 3 7 (102058571644607) box27929_2_gram1 box27929_2_gram6
private theorem box27929_2_gram0_checked : box27929_2_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_2_start = true :=
  Tree.checkToFrom_split_eq box27929_2_gram0_run box27929_2_gram0_left_eq box27929_2_gram0_right_eq box27929_2_gram1_checked box27929_2_gram6_checked

def box27929_2 : CoherenceTree 12 := .box box27929_2_gram0

theorem box27929_2_checked : box27929_2.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27929_2_gram0)
    box27929_2_start_eq box27929_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
