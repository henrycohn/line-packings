module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box22773_4_start : Option (Grid 12) := box22773_4_startRows.map Grid.ofRows
private theorem box22773_4_start_eq : (some (angleStart row22773Pattern row22773Cuts (205635062673177, 206004498580110))) = box22773_4_start := by decide +kernel

private def box22773_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_start.bind (run row22773Orientation.signs 31 0x21303210b3a5b1752153b781537132107385b1752153b781843021303210b1752153b78153718051502121303210ba857385215385716490439021303210))).map Grid.toRows)
private def box22773_4_gram0_run0 : Option (Grid 12) := box22773_4_gram0_run0Rows.map Grid.ofRows
private theorem box22773_4_gram0_run0_eq : (box22773_4_start.bind (run row22773Orientation.signs 31 0x21303210b3a5b1752153b781537132107385b1752153b781843021303210b1752153b78153718051502121303210ba857385215385716490439021303210)) = box22773_4_gram0_run0 := by decide +kernel

private theorem box22773_4_gram0_run : box22773_4_start.bind (run row22773Orientation.signs 31 0x21303210b3a5b1752153b781537132107385b1752153b781843021303210b1752153b78153718051502121303210ba857385215385716490439021303210) = box22773_4_gram0_run0 :=
  box22773_4_gram0_run0_eq

private def box22773_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_4_gram0_run0 0 0 4 8 (-111433634863455) false).map Grid.toRows)
private def box22773_4_gram0_left : Option (Grid 12) := box22773_4_gram0_leftRows.map Grid.ofRows
private theorem box22773_4_gram0_left_eq : splitChild? row22773Orientation.signs box22773_4_gram0_run0 0 0 4 8 (-111433634863455) false = box22773_4_gram0_left := by decide +kernel

private def box22773_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_4_gram0_run0 0 0 4 8 (-111433634863455) true).map Grid.toRows)
private def box22773_4_gram0_right : Option (Grid 12) := box22773_4_gram0_rightRows.map Grid.ofRows
private theorem box22773_4_gram0_right_eq : splitChild? row22773Orientation.signs box22773_4_gram0_run0 0 0 4 8 (-111433634863455) true = box22773_4_gram0_right := by decide +kernel

private def box22773_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram0_left.bind (run row22773Orientation.signs 21 0x312021b5b264b4a84287b296b974976492a384b18271b4a876b4215384b13210b4a82153b48121303210))).map Grid.toRows)
private def box22773_4_gram1_run0 : Option (Grid 12) := box22773_4_gram1_run0Rows.map Grid.ofRows
private theorem box22773_4_gram1_run0_eq : (box22773_4_gram0_left.bind (run row22773Orientation.signs 21 0x312021b5b264b4a84287b296b974976492a384b18271b4a876b4215384b13210b4a82153b48121303210)) = box22773_4_gram1_run0 := by decide +kernel

private theorem box22773_4_gram1_run : box22773_4_gram0_left.bind (run row22773Orientation.signs 21 0x312021b5b264b4a84287b296b974976492a384b18271b4a876b4215384b13210b4a82153b48121303210) = box22773_4_gram1_run0 :=
  box22773_4_gram1_run0_eq

def box22773_4_gram1 : Tree 12 := .close 21 0x312021b5b264b4a84287b296b974976492a384b18271b4a876b4215384b13210b4a82153b48121303210
private theorem box22773_4_gram1_checked : box22773_4_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_4_gram1_run (by decide +kernel)

private def box22773_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram0_right.bind (run row22773Orientation.signs 19 0x213032102153b051a051502121303210a17592a382a3215343a2b251213032105487a7842153))).map Grid.toRows)
private def box22773_4_gram2_run0 : Option (Grid 12) := box22773_4_gram2_run0Rows.map Grid.ofRows
private theorem box22773_4_gram2_run0_eq : (box22773_4_gram0_right.bind (run row22773Orientation.signs 19 0x213032102153b051a051502121303210a17592a382a3215343a2b251213032105487a7842153)) = box22773_4_gram2_run0 := by decide +kernel

private theorem box22773_4_gram2_run : box22773_4_gram0_right.bind (run row22773Orientation.signs 19 0x213032102153b051a051502121303210a17592a382a3215343a2b251213032105487a7842153) = box22773_4_gram2_run0 :=
  box22773_4_gram2_run0_eq

private def box22773_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_4_gram2_run0 0 0 3 4 (112834801111724) false).map Grid.toRows)
private def box22773_4_gram2_left : Option (Grid 12) := box22773_4_gram2_leftRows.map Grid.ofRows
private theorem box22773_4_gram2_left_eq : splitChild? row22773Orientation.signs box22773_4_gram2_run0 0 0 3 4 (112834801111724) false = box22773_4_gram2_left := by decide +kernel

private def box22773_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_4_gram2_run0 0 0 3 4 (112834801111724) true).map Grid.toRows)
private def box22773_4_gram2_right : Option (Grid 12) := box22773_4_gram2_rightRows.map Grid.ofRows
private theorem box22773_4_gram2_right_eq : splitChild? row22773Orientation.signs box22773_4_gram2_run0 0 0 3 4 (112834801111724) true = box22773_4_gram2_right := by decide +kernel

private def box22773_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram2_left.bind (run row22773Orientation.signs 6 0xa6b565404287b4a5b4755431))).map Grid.toRows)
private def box22773_4_gram3_run0 : Option (Grid 12) := box22773_4_gram3_run0Rows.map Grid.ofRows
private theorem box22773_4_gram3_run0_eq : (box22773_4_gram2_left.bind (run row22773Orientation.signs 6 0xa6b565404287b4a5b4755431)) = box22773_4_gram3_run0 := by decide +kernel

private theorem box22773_4_gram3_run : box22773_4_gram2_left.bind (run row22773Orientation.signs 6 0xa6b565404287b4a5b4755431) = box22773_4_gram3_run0 :=
  box22773_4_gram3_run0_eq

private def box22773_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_4_gram3_run0 0 0 3 4 (78680542539785) false).map Grid.toRows)
private def box22773_4_gram3_left : Option (Grid 12) := box22773_4_gram3_leftRows.map Grid.ofRows
private theorem box22773_4_gram3_left_eq : splitChild? row22773Orientation.signs box22773_4_gram3_run0 0 0 3 4 (78680542539785) false = box22773_4_gram3_left := by decide +kernel

private def box22773_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_4_gram3_run0 0 0 3 4 (78680542539785) true).map Grid.toRows)
private def box22773_4_gram3_right : Option (Grid 12) := box22773_4_gram3_rightRows.map Grid.ofRows
private theorem box22773_4_gram3_right_eq : splitChild? row22773Orientation.signs box22773_4_gram3_run0 0 0 3 4 (78680542539785) true = box22773_4_gram3_right := by decide +kernel

private def box22773_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a3b0434051b3415431))).map Grid.toRows)
private def box22773_4_gram4_run0 : Option (Grid 12) := box22773_4_gram4_run0Rows.map Grid.ofRows
private theorem box22773_4_gram4_run0_eq : (box22773_4_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a3b0434051b3415431)) = box22773_4_gram4_run0 := by decide +kernel

private theorem box22773_4_gram4_run : box22773_4_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a3b0434051b3415431) = box22773_4_gram4_run0 :=
  box22773_4_gram4_run0_eq

def box22773_4_gram4 : Tree 12 := .close 7 0x40b6b4a554a3b0434051b3415431
private theorem box22773_4_gram4_checked : box22773_4_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_4_gram4_run (by decide +kernel)

private def box22773_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram3_right.bind (run row22773Orientation.signs 24 0x312021b5b1a5b264a1b2b46242a0a120b210a0b880b4b064a064b052b296a096a6b5b9416490a64065409143a0434031))).map Grid.toRows)
private def box22773_4_gram5_run0 : Option (Grid 12) := box22773_4_gram5_run0Rows.map Grid.ofRows
private theorem box22773_4_gram5_run0_eq : (box22773_4_gram3_right.bind (run row22773Orientation.signs 24 0x312021b5b1a5b264a1b2b46242a0a120b210a0b880b4b064a064b052b296a096a6b5b9416490a64065409143a0434031)) = box22773_4_gram5_run0 := by decide +kernel

private theorem box22773_4_gram5_run : box22773_4_gram3_right.bind (run row22773Orientation.signs 24 0x312021b5b1a5b264a1b2b46242a0a120b210a0b880b4b064a064b052b296a096a6b5b9416490a64065409143a0434031) = box22773_4_gram5_run0 :=
  box22773_4_gram5_run0_eq

def box22773_4_gram5 : Tree 12 := .close 24 0x312021b5b1a5b264a1b2b46242a0a120b210a0b880b4b064a064b052b296a096a6b5b9416490a64065409143a0434031
private theorem box22773_4_gram5_checked : box22773_4_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_4_gram5_run (by decide +kernel)

def box22773_4_gram3 : Tree 12 := .split 6 0xa6b565404287b4a5b4755431 3 4 (78680542539785) box22773_4_gram4 box22773_4_gram5
private theorem box22773_4_gram3_checked : box22773_4_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_4_gram3_run box22773_4_gram3_left_eq box22773_4_gram3_right_eq box22773_4_gram4_checked box22773_4_gram5_checked

private def box22773_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram2_right.bind (run row22773Orientation.signs 32 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042b34142a0b460a6b5a064b08365a2b341b460a640a6b5b08365a2b3416490b460a640a6b5b083a043a042b34140316490b4a8b475847554a342a343a242314031))).map Grid.toRows)
private def box22773_4_gram6_run0 : Option (Grid 12) := box22773_4_gram6_run0Rows.map Grid.ofRows
private theorem box22773_4_gram6_run0_eq : (box22773_4_gram2_right.bind (run row22773Orientation.signs 32 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042b34142a0b460a6b5a064b08365a2b341b460a640a6b5b08365a2b3416490b460a640a6b5b083a043a042b34140316490b4a8b475847554a342a343a242314031)) = box22773_4_gram6_run0 := by decide +kernel

private def box22773_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram6_run0.bind (run row22773Orientation.signs 32 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042))).map Grid.toRows)
private def box22773_4_gram6_run32 : Option (Grid 12) := box22773_4_gram6_run32Rows.map Grid.ofRows
private theorem box22773_4_gram6_run32_eq : (box22773_4_gram6_run0.bind (run row22773Orientation.signs 32 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042)) = box22773_4_gram6_run32 := by decide +kernel

private def box22773_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_4_gram6_run32.bind (run row22773Orientation.signs 9 0x312021b5b1a5b264a1b2b4a042a0b4602130))).map Grid.toRows)
private def box22773_4_gram6_run64 : Option (Grid 12) := box22773_4_gram6_run64Rows.map Grid.ofRows
private theorem box22773_4_gram6_run64_eq : (box22773_4_gram6_run32.bind (run row22773Orientation.signs 9 0x312021b5b1a5b264a1b2b4a042a0b4602130)) = box22773_4_gram6_run64 := by decide +kernel

private theorem box22773_4_gram6_run : box22773_4_gram2_right.bind (run row22773Orientation.signs 73 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042b34142a0b460a6b5a064b08365a2b341b460a640a6b5b08365a2b3416490b460a640a6b5b083a043a042b34140316490b4a8b475847554a342a343a242314031) = box22773_4_gram6_run64 :=
  run_from_eq row22773Orientation.signs 32 41 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042b34142a0b460a6b5a064b08365a2b341b460a640a6b5b08365a2b3416490b460a640a6b5b083a043a042b34140316490b4a8b475847554a342a343a242314031 box22773_4_gram6_run0_eq (run_from_eq row22773Orientation.signs 32 9 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042 box22773_4_gram6_run32_eq (box22773_4_gram6_run64_eq))

def box22773_4_gram6 : Tree 12 := .close 73 0x312021b5b1a5b264a1b2b4a042a0b4602130a120b2103210b064b083b052a042b251b34142a0b460b29680a4a064b083b341b940a6b5b1a580a4b0a3b08365a2a042a13242a0a6409240a120a3b8a064a042b34142a0b460a6b5a064b08365a2b341b460a640a6b5b08365a2b3416490b460a640a6b5b083a043a042b34140316490b4a8b475847554a342a343a242314031
private theorem box22773_4_gram6_checked : box22773_4_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_4_gram6_run (by decide +kernel)

def box22773_4_gram2 : Tree 12 := .split 19 0x213032102153b051a051502121303210a17592a382a3215343a2b251213032105487a7842153 3 4 (112834801111724) box22773_4_gram3 box22773_4_gram6
private theorem box22773_4_gram2_checked : box22773_4_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_4_gram2_run box22773_4_gram2_left_eq box22773_4_gram2_right_eq box22773_4_gram3_checked box22773_4_gram6_checked

def box22773_4_gram0 : Tree 12 := .split 31 0x21303210b3a5b1752153b781537132107385b1752153b781843021303210b1752153b78153718051502121303210ba857385215385716490439021303210 4 8 (-111433634863455) box22773_4_gram1 box22773_4_gram2
private theorem box22773_4_gram0_checked : box22773_4_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_4_start = true :=
  Tree.checkToFrom_split_eq box22773_4_gram0_run box22773_4_gram0_left_eq box22773_4_gram0_right_eq box22773_4_gram1_checked box22773_4_gram2_checked

def box22773_4 : CoherenceTree 12 := .box box22773_4_gram0

theorem box22773_4_checked : box22773_4.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22773_4_gram0)
    box22773_4_start_eq box22773_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
