module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11109_2_start : Option (Grid 12) := box11109_2_startRows.map Grid.ofRows
private theorem box11109_2_start_eq : (some (angleStart row11109Pattern row11109Cuts (204526754952379, 204896190859312))) = box11109_2_start := by decide +kernel

private def box11109_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_start.bind (run row11109Orientation.signs 1 0x4021))).map Grid.toRows)
private def box11109_2_gram0_run0 : Option (Grid 12) := box11109_2_gram0_run0Rows.map Grid.ofRows
private theorem box11109_2_gram0_run0_eq : (box11109_2_start.bind (run row11109Orientation.signs 1 0x4021)) = box11109_2_gram0_run0 := by decide +kernel

private theorem box11109_2_gram0_run : box11109_2_start.bind (run row11109Orientation.signs 1 0x4021) = box11109_2_gram0_run0 :=
  box11109_2_gram0_run0_eq

private def box11109_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram0_run0 0 0 4 5 (110324860391599) false).map Grid.toRows)
private def box11109_2_gram0_left : Option (Grid 12) := box11109_2_gram0_leftRows.map Grid.ofRows
private theorem box11109_2_gram0_left_eq : splitChild? row11109Orientation.signs box11109_2_gram0_run0 0 0 4 5 (110324860391599) false = box11109_2_gram0_left := by decide +kernel

private def box11109_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram0_run0 0 0 4 5 (110324860391599) true).map Grid.toRows)
private def box11109_2_gram0_right : Option (Grid 12) := box11109_2_gram0_rightRows.map Grid.ofRows
private theorem box11109_2_gram0_right_eq : splitChild? row11109Orientation.signs box11109_2_gram0_run0 0 0 4 5 (110324860391599) true = box11109_2_gram0_right := by decide +kernel

private theorem box11109_2_gram1_run : box11109_2_gram0_left.bind (run row11109Orientation.signs 0 0x0) = box11109_2_gram0_left :=
  run_from_zero row11109Orientation.signs 0 box11109_2_gram0_left

private def box11109_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram0_left 0 0 5 9 (-110324860391599) false).map Grid.toRows)
private def box11109_2_gram1_left : Option (Grid 12) := box11109_2_gram1_leftRows.map Grid.ofRows
private theorem box11109_2_gram1_left_eq : splitChild? row11109Orientation.signs box11109_2_gram0_left 0 0 5 9 (-110324860391599) false = box11109_2_gram1_left := by decide +kernel

private def box11109_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram0_left 0 0 5 9 (-110324860391599) true).map Grid.toRows)
private def box11109_2_gram1_right : Option (Grid 12) := box11109_2_gram1_rightRows.map Grid.ofRows
private theorem box11109_2_gram1_right_eq : splitChild? row11109Orientation.signs box11109_2_gram0_left 0 0 5 9 (-110324860391599) true = box11109_2_gram1_right := by decide +kernel

private def box11109_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_2_gram2_run0 : Option (Grid 12) := box11109_2_gram2_run0Rows.map Grid.ofRows
private theorem box11109_2_gram2_run0_eq : (box11109_2_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_2_gram2_run0 := by decide +kernel

private theorem box11109_2_gram2_run : box11109_2_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_2_gram2_run0 :=
  box11109_2_gram2_run0_eq

def box11109_2_gram2 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_2_gram2_checked : box11109_2_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11109_2_gram2_run (by decide +kernel)

private def box11109_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram1_right.bind (run row11109Orientation.signs 1 0x98b5))).map Grid.toRows)
private def box11109_2_gram3_run0 : Option (Grid 12) := box11109_2_gram3_run0Rows.map Grid.ofRows
private theorem box11109_2_gram3_run0_eq : (box11109_2_gram1_right.bind (run row11109Orientation.signs 1 0x98b5)) = box11109_2_gram3_run0 := by decide +kernel

private theorem box11109_2_gram3_run : box11109_2_gram1_right.bind (run row11109Orientation.signs 1 0x98b5) = box11109_2_gram3_run0 :=
  box11109_2_gram3_run0_eq

private def box11109_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram3_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box11109_2_gram3_left : Option (Grid 12) := box11109_2_gram3_leftRows.map Grid.ofRows
private theorem box11109_2_gram3_left_eq : splitChild? row11109Orientation.signs box11109_2_gram3_run0 0 0 4 5 (63039195157742) false = box11109_2_gram3_left := by decide +kernel

private def box11109_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram3_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box11109_2_gram3_right : Option (Grid 12) := box11109_2_gram3_rightRows.map Grid.ofRows
private theorem box11109_2_gram3_right_eq : splitChild? row11109Orientation.signs box11109_2_gram3_run0 0 0 4 5 (63039195157742) true = box11109_2_gram3_right := by decide +kernel

private def box11109_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram3_left.bind (run row11109Orientation.signs 3 0x75a975966594))).map Grid.toRows)
private def box11109_2_gram4_run0 : Option (Grid 12) := box11109_2_gram4_run0Rows.map Grid.ofRows
private theorem box11109_2_gram4_run0_eq : (box11109_2_gram3_left.bind (run row11109Orientation.signs 3 0x75a975966594)) = box11109_2_gram4_run0 := by decide +kernel

private theorem box11109_2_gram4_run : box11109_2_gram3_left.bind (run row11109Orientation.signs 3 0x75a975966594) = box11109_2_gram4_run0 :=
  box11109_2_gram4_run0_eq

private def box11109_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram4_run0 0 0 5 9 (-63039195157743) false).map Grid.toRows)
private def box11109_2_gram4_left : Option (Grid 12) := box11109_2_gram4_leftRows.map Grid.ofRows
private theorem box11109_2_gram4_left_eq : splitChild? row11109Orientation.signs box11109_2_gram4_run0 0 0 5 9 (-63039195157743) false = box11109_2_gram4_left := by decide +kernel

private def box11109_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_2_gram4_run0 0 0 5 9 (-63039195157743) true).map Grid.toRows)
private def box11109_2_gram4_right : Option (Grid 12) := box11109_2_gram4_rightRows.map Grid.ofRows
private theorem box11109_2_gram4_right_eq : splitChild? row11109Orientation.signs box11109_2_gram4_run0 0 0 5 9 (-63039195157743) true = box11109_2_gram4_right := by decide +kernel

private def box11109_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram4_left.bind (run row11109Orientation.signs 6 0x87a5a89587a9759898b58795))).map Grid.toRows)
private def box11109_2_gram5_run0 : Option (Grid 12) := box11109_2_gram5_run0Rows.map Grid.ofRows
private theorem box11109_2_gram5_run0_eq : (box11109_2_gram4_left.bind (run row11109Orientation.signs 6 0x87a5a89587a9759898b58795)) = box11109_2_gram5_run0 := by decide +kernel

private theorem box11109_2_gram5_run : box11109_2_gram4_left.bind (run row11109Orientation.signs 6 0x87a5a89587a9759898b58795) = box11109_2_gram5_run0 :=
  box11109_2_gram5_run0_eq

def box11109_2_gram5 : Tree 12 := .close 6 0x87a5a89587a9759898b58795
private theorem box11109_2_gram5_checked : box11109_2_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11109_2_gram5_run (by decide +kernel)

private def box11109_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram4_right.bind (run row11109Orientation.signs 5 0x64b9b6a9b695a6956594))).map Grid.toRows)
private def box11109_2_gram6_run0 : Option (Grid 12) := box11109_2_gram6_run0Rows.map Grid.ofRows
private theorem box11109_2_gram6_run0_eq : (box11109_2_gram4_right.bind (run row11109Orientation.signs 5 0x64b9b6a9b695a6956594)) = box11109_2_gram6_run0 := by decide +kernel

private theorem box11109_2_gram6_run : box11109_2_gram4_right.bind (run row11109Orientation.signs 5 0x64b9b6a9b695a6956594) = box11109_2_gram6_run0 :=
  box11109_2_gram6_run0_eq

def box11109_2_gram6 : Tree 12 := .close 5 0x64b9b6a9b695a6956594
private theorem box11109_2_gram6_checked : box11109_2_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11109_2_gram6_run (by decide +kernel)

def box11109_2_gram4 : Tree 12 := .split 3 0x75a975966594 5 9 (-63039195157743) box11109_2_gram5 box11109_2_gram6
private theorem box11109_2_gram4_checked : box11109_2_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_2_gram4_run box11109_2_gram4_left_eq box11109_2_gram4_right_eq box11109_2_gram5_checked box11109_2_gram6_checked

private def box11109_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram3_right.bind (run row11109Orientation.signs 32 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a8428432403121304310321084a532844082a8424031213084204310321084a53284a8424031213084204310321032844031214043104031431040824021214084a5a852a2548452))).map Grid.toRows)
private def box11109_2_gram7_run0 : Option (Grid 12) := box11109_2_gram7_run0Rows.map Grid.ofRows
private theorem box11109_2_gram7_run0_eq : (box11109_2_gram3_right.bind (run row11109Orientation.signs 32 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a8428432403121304310321084a532844082a8424031213084204310321084a53284a8424031213084204310321032844031214043104031431040824021214084a5a852a2548452)) = box11109_2_gram7_run0 := by decide +kernel

private def box11109_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram7_run0.bind (run row11109Orientation.signs 32 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a842843240312130))).map Grid.toRows)
private def box11109_2_gram7_run32 : Option (Grid 12) := box11109_2_gram7_run32Rows.map Grid.ofRows
private theorem box11109_2_gram7_run32_eq : (box11109_2_gram7_run0.bind (run row11109Orientation.signs 32 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a842843240312130)) = box11109_2_gram7_run32 := by decide +kernel

private theorem box11109_2_gram7_run : box11109_2_gram3_right.bind (run row11109Orientation.signs 64 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a8428432403121304310321084a532844082a8424031213084204310321084a53284a8424031213084204310321032844031214043104031431040824021214084a5a852a2548452) = box11109_2_gram7_run32 :=
  run_from_eq row11109Orientation.signs 32 32 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a8428432403121304310321084a532844082a8424031213084204310321084a53284a8424031213084204310321032844031214043104031431040824021214084a5a852a2548452 box11109_2_gram7_run0_eq (box11109_2_gram7_run32_eq)

def box11109_2_gram7 : Tree 12 := .close 64 0x817281327281827172612130321032847183817287328132726187214321213032103284814381728432726121304310321084a532844082a8428432403121304310321084a532844082a8424031213084204310321084a53284a8424031213084204310321032844031214043104031431040824021214084a5a852a2548452
private theorem box11109_2_gram7_checked : box11109_2_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11109_2_gram7_run (by decide +kernel)

def box11109_2_gram3 : Tree 12 := .split 1 0x98b5 4 5 (63039195157742) box11109_2_gram4 box11109_2_gram7
private theorem box11109_2_gram3_checked : box11109_2_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11109_2_gram3_run box11109_2_gram3_left_eq box11109_2_gram3_right_eq box11109_2_gram4_checked box11109_2_gram7_checked

def box11109_2_gram1 : Tree 12 := .split 0 0x0 5 9 (-110324860391599) box11109_2_gram2 box11109_2_gram3
private theorem box11109_2_gram1_checked : box11109_2_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11109_2_gram1_run box11109_2_gram1_left_eq box11109_2_gram1_right_eq box11109_2_gram2_checked box11109_2_gram3_checked

private def box11109_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_2_gram0_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_2_gram8_run0 : Option (Grid 12) := box11109_2_gram8_run0Rows.map Grid.ofRows
private theorem box11109_2_gram8_run0_eq : (box11109_2_gram0_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_2_gram8_run0 := by decide +kernel

private theorem box11109_2_gram8_run : box11109_2_gram0_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_2_gram8_run0 :=
  box11109_2_gram8_run0_eq

def box11109_2_gram8 : Tree 12 := .close 1 0x42a5
private theorem box11109_2_gram8_checked : box11109_2_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box11109_2_gram8_run (by decide +kernel)

def box11109_2_gram0 : Tree 12 := .split 1 0x4021 4 5 (110324860391599) box11109_2_gram1 box11109_2_gram8
private theorem box11109_2_gram0_checked : box11109_2_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_2_start = true :=
  Tree.checkToFrom_split_eq box11109_2_gram0_run box11109_2_gram0_left_eq box11109_2_gram0_right_eq box11109_2_gram1_checked box11109_2_gram8_checked

def box11109_2 : CoherenceTree 12 := .box box11109_2_gram0

theorem box11109_2_checked : box11109_2.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11109_2_gram0)
    box11109_2_start_eq box11109_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
