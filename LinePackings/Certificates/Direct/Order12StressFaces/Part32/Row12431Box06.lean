module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12431_6_start : Option (Grid 12) := box12431_6_startRows.map Grid.ofRows
private theorem box12431_6_start_eq : (some (angleStart row12431Pattern row12431Cuts (207851678114774, 208221114021707))) = box12431_6_start := by decide +kernel

private def box12431_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_6_start.bind (run row12431Orientation.signs 4 0x61a4a56421303210))).map Grid.toRows)
private def box12431_6_gram0_run0 : Option (Grid 12) := box12431_6_gram0_run0Rows.map Grid.ofRows
private theorem box12431_6_gram0_run0_eq : (box12431_6_start.bind (run row12431Orientation.signs 4 0x61a4a56421303210)) = box12431_6_gram0_run0 := by decide +kernel

private theorem box12431_6_gram0_run : box12431_6_start.bind (run row12431Orientation.signs 4 0x61a4a56421303210) = box12431_6_gram0_run0 :=
  box12431_6_gram0_run0_eq

private def box12431_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_6_gram0_run0 0 0 5 10 (112680231585333) false).map Grid.toRows)
private def box12431_6_gram0_left : Option (Grid 12) := box12431_6_gram0_leftRows.map Grid.ofRows
private theorem box12431_6_gram0_left_eq : splitChild? row12431Orientation.signs box12431_6_gram0_run0 0 0 5 10 (112680231585333) false = box12431_6_gram0_left := by decide +kernel

private def box12431_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_6_gram0_run0 0 0 5 10 (112680231585333) true).map Grid.toRows)
private def box12431_6_gram0_right : Option (Grid 12) := box12431_6_gram0_rightRows.map Grid.ofRows
private theorem box12431_6_gram0_right_eq : splitChild? row12431Orientation.signs box12431_6_gram0_run0 0 0 5 10 (112680231585333) true = box12431_6_gram0_right := by decide +kernel

private def box12431_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_6_gram0_left.bind (run row12431Orientation.signs 17 0x53a993b8b39893a5b975b37595a4a354a57153a7a354a15453a751a7b3a551a4a354))).map Grid.toRows)
private def box12431_6_gram1_run0 : Option (Grid 12) := box12431_6_gram1_run0Rows.map Grid.ofRows
private theorem box12431_6_gram1_run0_eq : (box12431_6_gram0_left.bind (run row12431Orientation.signs 17 0x53a993b8b39893a5b975b37595a4a354a57153a7a354a15453a751a7b3a551a4a354)) = box12431_6_gram1_run0 := by decide +kernel

private theorem box12431_6_gram1_run : box12431_6_gram0_left.bind (run row12431Orientation.signs 17 0x53a993b8b39893a5b975b37595a4a354a57153a7a354a15453a751a7b3a551a4a354) = box12431_6_gram1_run0 :=
  box12431_6_gram1_run0_eq

def box12431_6_gram1 : Tree 12 := .close 17 0x53a993b8b39893a5b975b37595a4a354a57153a7a354a15453a751a7b3a551a4a354
private theorem box12431_6_gram1_checked : box12431_6_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_6_gram1_run (by decide +kernel)

private theorem box12431_6_gram2_run : box12431_6_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_6_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_6_gram0_right

private def box12431_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_6_gram0_right 0 0 5 10 (141850756277336) false).map Grid.toRows)
private def box12431_6_gram2_left : Option (Grid 12) := box12431_6_gram2_leftRows.map Grid.ofRows
private theorem box12431_6_gram2_left_eq : splitChild? row12431Orientation.signs box12431_6_gram0_right 0 0 5 10 (141850756277336) false = box12431_6_gram2_left := by decide +kernel

private def box12431_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_6_gram0_right 0 0 5 10 (141850756277336) true).map Grid.toRows)
private def box12431_6_gram2_right : Option (Grid 12) := box12431_6_gram2_rightRows.map Grid.ofRows
private theorem box12431_6_gram2_right_eq : splitChild? row12431Orientation.signs box12431_6_gram0_right 0 0 5 10 (141850756277336) true = box12431_6_gram2_right := by decide +kernel

private def box12431_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_6_gram2_left.bind (run row12431Orientation.signs 32 0x6154518365828562615282a12130321051a821a853b7b38787b5a2b581a5a89587958695b29582953295b985938585ba85b9b39851a7ba75b975926595a465a4))).map Grid.toRows)
private def box12431_6_gram3_run0 : Option (Grid 12) := box12431_6_gram3_run0Rows.map Grid.ofRows
private theorem box12431_6_gram3_run0_eq : (box12431_6_gram2_left.bind (run row12431Orientation.signs 32 0x6154518365828562615282a12130321051a821a853b7b38787b5a2b581a5a89587958695b29582953295b985938585ba85b9b39851a7ba75b975926595a465a4)) = box12431_6_gram3_run0 := by decide +kernel

private theorem box12431_6_gram3_run : box12431_6_gram2_left.bind (run row12431Orientation.signs 32 0x6154518365828562615282a12130321051a821a853b7b38787b5a2b581a5a89587958695b29582953295b985938585ba85b9b39851a7ba75b975926595a465a4) = box12431_6_gram3_run0 :=
  box12431_6_gram3_run0_eq

def box12431_6_gram3 : Tree 12 := .close 32 0x6154518365828562615282a12130321051a821a853b7b38787b5a2b581a5a89587958695b29582953295b985938585ba85b9b39851a7ba75b975926595a465a4
private theorem box12431_6_gram3_checked : box12431_6_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_6_gram3_run (by decide +kernel)

private def box12431_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_6_gram2_right.bind (run row12431Orientation.signs 32 0xa59797b5b98597a4a59495b885b787b587957495b97595b885b787b58795b97597a485b787b58795749595b885b787b58795b9a485b787b58795b47597a485ba85b974a57495ba75b97595a4))).map Grid.toRows)
private def box12431_6_gram4_run0 : Option (Grid 12) := box12431_6_gram4_run0Rows.map Grid.ofRows
private theorem box12431_6_gram4_run0_eq : (box12431_6_gram2_right.bind (run row12431Orientation.signs 32 0xa59797b5b98597a4a59495b885b787b587957495b97595b885b787b58795b97597a485b787b58795749595b885b787b58795b9a485b787b58795b47597a485ba85b974a57495ba75b97595a4)) = box12431_6_gram4_run0 := by decide +kernel

private def box12431_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_6_gram4_run0.bind (run row12431Orientation.signs 6 0xa59797b5b98597a4a59495b8))).map Grid.toRows)
private def box12431_6_gram4_run32 : Option (Grid 12) := box12431_6_gram4_run32Rows.map Grid.ofRows
private theorem box12431_6_gram4_run32_eq : (box12431_6_gram4_run0.bind (run row12431Orientation.signs 6 0xa59797b5b98597a4a59495b8)) = box12431_6_gram4_run32 := by decide +kernel

private theorem box12431_6_gram4_run : box12431_6_gram2_right.bind (run row12431Orientation.signs 38 0xa59797b5b98597a4a59495b885b787b587957495b97595b885b787b58795b97597a485b787b58795749595b885b787b58795b9a485b787b58795b47597a485ba85b974a57495ba75b97595a4) = box12431_6_gram4_run32 :=
  run_from_eq row12431Orientation.signs 32 6 0xa59797b5b98597a4a59495b885b787b587957495b97595b885b787b58795b97597a485b787b58795749595b885b787b58795b9a485b787b58795b47597a485ba85b974a57495ba75b97595a4 box12431_6_gram4_run0_eq (box12431_6_gram4_run32_eq)

def box12431_6_gram4 : Tree 12 := .close 38 0xa59797b5b98597a4a59495b885b787b587957495b97595b885b787b58795b97597a485b787b58795749595b885b787b58795b9a485b787b58795b47597a485ba85b974a57495ba75b97595a4
private theorem box12431_6_gram4_checked : box12431_6_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_6_gram4_run (by decide +kernel)

def box12431_6_gram2 : Tree 12 := .split 0 0x0 5 10 (141850756277336) box12431_6_gram3 box12431_6_gram4
private theorem box12431_6_gram2_checked : box12431_6_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_6_gram2_run box12431_6_gram2_left_eq box12431_6_gram2_right_eq box12431_6_gram3_checked box12431_6_gram4_checked

def box12431_6_gram0 : Tree 12 := .split 4 0x61a4a56421303210 5 10 (112680231585333) box12431_6_gram1 box12431_6_gram2
private theorem box12431_6_gram0_checked : box12431_6_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_6_start = true :=
  Tree.checkToFrom_split_eq box12431_6_gram0_run box12431_6_gram0_left_eq box12431_6_gram0_right_eq box12431_6_gram1_checked box12431_6_gram2_checked

def box12431_6 : CoherenceTree 12 := .box box12431_6_gram0

theorem box12431_6_checked : box12431_6.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12431_6_gram0)
    box12431_6_start_eq box12431_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
