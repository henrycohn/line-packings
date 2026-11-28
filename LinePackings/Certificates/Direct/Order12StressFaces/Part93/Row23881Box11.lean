module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23881_11_start : Option (Grid 12) := box23881_11_startRows.map Grid.ofRows
private theorem box23881_11_start_eq : (some (angleStart row23881Pattern row23881Cuts (207851678114774, 208221114021707))) = box23881_11_start := by decide +kernel

private def box23881_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_start.bind (run row23881Orientation.signs 7 0x2130321021303210216021303210))).map Grid.toRows)
private def box23881_11_gram0_run0 : Option (Grid 12) := box23881_11_gram0_run0Rows.map Grid.ofRows
private theorem box23881_11_gram0_run0_eq : (box23881_11_start.bind (run row23881Orientation.signs 7 0x2130321021303210216021303210)) = box23881_11_gram0_run0 := by decide +kernel

private theorem box23881_11_gram0_run : box23881_11_start.bind (run row23881Orientation.signs 7 0x2130321021303210216021303210) = box23881_11_gram0_run0 :=
  box23881_11_gram0_run0_eq

private def box23881_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_11_gram0_run0 0 0 1 11 (131546937385965) false).map Grid.toRows)
private def box23881_11_gram0_left : Option (Grid 12) := box23881_11_gram0_leftRows.map Grid.ofRows
private theorem box23881_11_gram0_left_eq : splitChild? row23881Orientation.signs box23881_11_gram0_run0 0 0 1 11 (131546937385965) false = box23881_11_gram0_left := by decide +kernel

private def box23881_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_11_gram0_run0 0 0 1 11 (131546937385965) true).map Grid.toRows)
private def box23881_11_gram0_right : Option (Grid 12) := box23881_11_gram0_rightRows.map Grid.ofRows
private theorem box23881_11_gram0_right_eq : splitChild? row23881Orientation.signs box23881_11_gram0_run0 0 0 1 11 (131546937385965) true = box23881_11_gram0_right := by decide +kernel

private def box23881_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram0_left.bind (run row23881Orientation.signs 19 0x325121303210539621536352213032105396635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_11_gram1_run0 : Option (Grid 12) := box23881_11_gram1_run0Rows.map Grid.ofRows
private theorem box23881_11_gram1_run0_eq : (box23881_11_gram0_left.bind (run row23881Orientation.signs 19 0x325121303210539621536352213032105396635221303210539663522130321021b521303210)) = box23881_11_gram1_run0 := by decide +kernel

private theorem box23881_11_gram1_run : box23881_11_gram0_left.bind (run row23881Orientation.signs 19 0x325121303210539621536352213032105396635221303210539663522130321021b521303210) = box23881_11_gram1_run0 :=
  box23881_11_gram1_run0_eq

def box23881_11_gram1 : Tree 12 := .close 19 0x325121303210539621536352213032105396635221303210539663522130321021b521303210
private theorem box23881_11_gram1_checked : box23881_11_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_11_gram1_run (by decide +kernel)

private def box23881_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210))).map Grid.toRows)
private def box23881_11_gram2_run0 : Option (Grid 12) := box23881_11_gram2_run0Rows.map Grid.ofRows
private theorem box23881_11_gram2_run0_eq : (box23881_11_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210)) = box23881_11_gram2_run0 := by decide +kernel

private theorem box23881_11_gram2_run : box23881_11_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210) = box23881_11_gram2_run0 :=
  box23881_11_gram2_run0_eq

private def box23881_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_11_gram2_run0 0 0 0 5 (168878801555288) false).map Grid.toRows)
private def box23881_11_gram2_left : Option (Grid 12) := box23881_11_gram2_leftRows.map Grid.ofRows
private theorem box23881_11_gram2_left_eq : splitChild? row23881Orientation.signs box23881_11_gram2_run0 0 0 0 5 (168878801555288) false = box23881_11_gram2_left := by decide +kernel

private def box23881_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_11_gram2_run0 0 0 0 5 (168878801555288) true).map Grid.toRows)
private def box23881_11_gram2_right : Option (Grid 12) := box23881_11_gram2_rightRows.map Grid.ofRows
private theorem box23881_11_gram2_right_eq : splitChild? row23881Orientation.signs box23881_11_gram2_run0 0 0 0 5 (168878801555288) true = box23881_11_gram2_right := by decide +kernel

private def box23881_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram2_left.bind (run row23881Orientation.signs 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150))).map Grid.toRows)
private def box23881_11_gram3_run0 : Option (Grid 12) := box23881_11_gram3_run0Rows.map Grid.ofRows
private theorem box23881_11_gram3_run0_eq : (box23881_11_gram2_left.bind (run row23881Orientation.signs 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150)) = box23881_11_gram3_run0 := by decide +kernel

private theorem box23881_11_gram3_run : box23881_11_gram2_left.bind (run row23881Orientation.signs 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150) = box23881_11_gram3_run0 :=
  box23881_11_gram3_run0_eq

def box23881_11_gram3 : Tree 12 := .close 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150
private theorem box23881_11_gram3_checked : box23881_11_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_11_gram3_run (by decide +kernel)

private def box23881_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram2_right.bind (run row23881Orientation.signs 10 0x3210b13221303210213032102160631060525310))).map Grid.toRows)
private def box23881_11_gram4_run0 : Option (Grid 12) := box23881_11_gram4_run0Rows.map Grid.ofRows
private theorem box23881_11_gram4_run0_eq : (box23881_11_gram2_right.bind (run row23881Orientation.signs 10 0x3210b13221303210213032102160631060525310)) = box23881_11_gram4_run0 := by decide +kernel

private theorem box23881_11_gram4_run : box23881_11_gram2_right.bind (run row23881Orientation.signs 10 0x3210b13221303210213032102160631060525310) = box23881_11_gram4_run0 :=
  box23881_11_gram4_run0_eq

private def box23881_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_11_gram4_run0 0 0 1 11 (169147811486513) false).map Grid.toRows)
private def box23881_11_gram4_left : Option (Grid 12) := box23881_11_gram4_leftRows.map Grid.ofRows
private theorem box23881_11_gram4_left_eq : splitChild? row23881Orientation.signs box23881_11_gram4_run0 0 0 1 11 (169147811486513) false = box23881_11_gram4_left := by decide +kernel

private def box23881_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_11_gram4_run0 0 0 1 11 (169147811486513) true).map Grid.toRows)
private def box23881_11_gram4_right : Option (Grid 12) := box23881_11_gram4_rightRows.map Grid.ofRows
private theorem box23881_11_gram4_right_eq : splitChild? row23881Orientation.signs box23881_11_gram4_run0 0 0 1 11 (169147811486513) true = box23881_11_gram4_right := by decide +kernel

private def box23881_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram4_left.bind (run row23881Orientation.signs 14 0x53966352325121303210539621606310605250315396631061b5b621))).map Grid.toRows)
private def box23881_11_gram5_run0 : Option (Grid 12) := box23881_11_gram5_run0Rows.map Grid.ofRows
private theorem box23881_11_gram5_run0_eq : (box23881_11_gram4_left.bind (run row23881Orientation.signs 14 0x53966352325121303210539621606310605250315396631061b5b621)) = box23881_11_gram5_run0 := by decide +kernel

private theorem box23881_11_gram5_run : box23881_11_gram4_left.bind (run row23881Orientation.signs 14 0x53966352325121303210539621606310605250315396631061b5b621) = box23881_11_gram5_run0 :=
  box23881_11_gram5_run0_eq

def box23881_11_gram5 : Tree 12 := .close 14 0x53966352325121303210539621606310605250315396631061b5b621
private theorem box23881_11_gram5_checked : box23881_11_gram5.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box23881_11_gram5_run (by decide +kernel)

private def box23881_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram4_right.bind (run row23881Orientation.signs 32 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b57185b965926598b385b392b381b3b253b1327032b981b381b631916061b5738581b39563b25363528532b132b38153418631b96581b3b25354b143b1b351b631))).map Grid.toRows)
private def box23881_11_gram6_run0 : Option (Grid 12) := box23881_11_gram6_run0Rows.map Grid.ofRows
private theorem box23881_11_gram6_run0_eq : (box23881_11_gram4_right.bind (run row23881Orientation.signs 32 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b57185b965926598b385b392b381b3b253b1327032b981b381b631916061b5738581b39563b25363528532b132b38153418631b96581b3b25354b143b1b351b631)) = box23881_11_gram6_run0 := by decide +kernel

private def box23881_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram6_run0.bind (run row23881Orientation.signs 32 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b5))).map Grid.toRows)
private def box23881_11_gram6_run32 : Option (Grid 12) := box23881_11_gram6_run32Rows.map Grid.ofRows
private theorem box23881_11_gram6_run32_eq : (box23881_11_gram6_run0.bind (run row23881Orientation.signs 32 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b5)) = box23881_11_gram6_run32 := by decide +kernel

private def box23881_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_11_gram6_run32.bind (run row23881Orientation.signs 7 0x529692b3b253b3815341b96081b3))).map Grid.toRows)
private def box23881_11_gram6_run64 : Option (Grid 12) := box23881_11_gram6_run64Rows.map Grid.ofRows
private theorem box23881_11_gram6_run64_eq : (box23881_11_gram6_run32.bind (run row23881Orientation.signs 7 0x529692b3b253b3815341b96081b3)) = box23881_11_gram6_run64 := by decide +kernel

private theorem box23881_11_gram6_run : box23881_11_gram4_right.bind (run row23881Orientation.signs 71 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b57185b965926598b385b392b381b3b253b1327032b981b381b631916061b5738581b39563b25363528532b132b38153418631b96581b3b25354b143b1b351b631) = box23881_11_gram6_run64 :=
  run_from_eq row23881Orientation.signs 32 39 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b57185b965926598b385b392b381b3b253b1327032b981b381b631916061b5738581b39563b25363528532b132b38153418631b96581b3b25354b143b1b351b631 box23881_11_gram6_run0_eq (run_from_eq row23881Orientation.signs 32 7 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b5 box23881_11_gram6_run32_eq (box23881_11_gram6_run64_eq))

def box23881_11_gram6 : Tree 12 := .close 71 0x529692b3b253b3815341b96081b3b9539562b381b051926592b381b3b2539562b13254b143b1b981b381b031916061b5926598b392b381b39863b25391539562b132b981b38186719160712061b57185b965926598b385b392b381b3b253b1327032b981b381b631916061b5738581b39563b25363528532b132b38153418631b96581b3b25354b143b1b351b631
private theorem box23881_11_gram6_checked : box23881_11_gram6.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box23881_11_gram6_run (by decide +kernel)

def box23881_11_gram4 : Tree 12 := .split 10 0x3210b13221303210213032102160631060525310 1 11 (169147811486513) box23881_11_gram5 box23881_11_gram6
private theorem box23881_11_gram4_checked : box23881_11_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box23881_11_gram4_run box23881_11_gram4_left_eq box23881_11_gram4_right_eq box23881_11_gram5_checked box23881_11_gram6_checked

def box23881_11_gram2 : Tree 12 := .split 5 0x50212130321021303210 0 5 (168878801555288) box23881_11_gram3 box23881_11_gram4
private theorem box23881_11_gram2_checked : box23881_11_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_11_gram2_run box23881_11_gram2_left_eq box23881_11_gram2_right_eq box23881_11_gram3_checked box23881_11_gram4_checked

def box23881_11_gram0 : Tree 12 := .split 7 0x2130321021303210216021303210 1 11 (131546937385965) box23881_11_gram1 box23881_11_gram2
private theorem box23881_11_gram0_checked : box23881_11_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_11_start = true :=
  Tree.checkToFrom_split_eq box23881_11_gram0_run box23881_11_gram0_left_eq box23881_11_gram0_right_eq box23881_11_gram1_checked box23881_11_gram2_checked

def box23881_11 : CoherenceTree 12 := .box box23881_11_gram0

theorem box23881_11_checked : box23881_11.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23881_11_gram0)
    box23881_11_start_eq box23881_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
