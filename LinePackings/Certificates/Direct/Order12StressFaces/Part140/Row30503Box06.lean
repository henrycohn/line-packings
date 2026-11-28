module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30503_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30503Pattern row30503Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30503_6_start : Option (Grid 12) := box30503_6_startRows.map Grid.ofRows
private theorem box30503_6_start_eq : (some (angleStart row30503Pattern row30503Cuts (208590549928640, 208959985835573))) = box30503_6_start := by decide +kernel

private def box30503_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_start.bind (run row30503Orientation.signs 16 0x3160329853865086319092808520508680939063859754974297539690868763))).map Grid.toRows)
private def box30503_6_gram0_run0 : Option (Grid 12) := box30503_6_gram0_run0Rows.map Grid.ofRows
private theorem box30503_6_gram0_run0_eq : (box30503_6_start.bind (run row30503Orientation.signs 16 0x3160329853865086319092808520508680939063859754974297539690868763)) = box30503_6_gram0_run0 := by decide +kernel

private theorem box30503_6_gram0_run : box30503_6_start.bind (run row30503Orientation.signs 16 0x3160329853865086319092808520508680939063859754974297539690868763) = box30503_6_gram0_run0 :=
  box30503_6_gram0_run0_eq

private def box30503_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_6_gram0_run0 0 0 2 3 (111276480963955) false).map Grid.toRows)
private def box30503_6_gram0_left : Option (Grid 12) := box30503_6_gram0_leftRows.map Grid.ofRows
private theorem box30503_6_gram0_left_eq : splitChild? row30503Orientation.signs box30503_6_gram0_run0 0 0 2 3 (111276480963955) false = box30503_6_gram0_left := by decide +kernel

private def box30503_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_6_gram0_run0 0 0 2 3 (111276480963955) true).map Grid.toRows)
private def box30503_6_gram0_right : Option (Grid 12) := box30503_6_gram0_rightRows.map Grid.ofRows
private theorem box30503_6_gram0_right_eq : splitChild? row30503Orientation.signs box30503_6_gram0_run0 0 0 2 3 (111276480963955) true = box30503_6_gram0_right := by decide +kernel

private def box30503_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram0_left.bind (run row30503Orientation.signs 6 0x215353625320329882632130))).map Grid.toRows)
private def box30503_6_gram1_run0 : Option (Grid 12) := box30503_6_gram1_run0Rows.map Grid.ofRows
private theorem box30503_6_gram1_run0_eq : (box30503_6_gram0_left.bind (run row30503Orientation.signs 6 0x215353625320329882632130)) = box30503_6_gram1_run0 := by decide +kernel

private theorem box30503_6_gram1_run : box30503_6_gram0_left.bind (run row30503Orientation.signs 6 0x215353625320329882632130) = box30503_6_gram1_run0 :=
  box30503_6_gram1_run0_eq

def box30503_6_gram1 : Tree 12 := .close 6 0x215353625320329882632130
private theorem box30503_6_gram1_checked : box30503_6_gram1.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box30503_6_gram1_run (by decide +kernel)

private def box30503_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram0_right.bind (run row30503Orientation.signs 8 0xb093b392b982b698b098b295b9829230))).map Grid.toRows)
private def box30503_6_gram2_run0 : Option (Grid 12) := box30503_6_gram2_run0Rows.map Grid.ofRows
private theorem box30503_6_gram2_run0_eq : (box30503_6_gram0_right.bind (run row30503Orientation.signs 8 0xb093b392b982b698b098b295b9829230)) = box30503_6_gram2_run0 := by decide +kernel

private theorem box30503_6_gram2_run : box30503_6_gram0_right.bind (run row30503Orientation.signs 8 0xb093b392b982b698b098b295b9829230) = box30503_6_gram2_run0 :=
  box30503_6_gram2_run0_eq

private def box30503_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_6_gram2_run0 0 0 2 3 (136013661336259) false).map Grid.toRows)
private def box30503_6_gram2_left : Option (Grid 12) := box30503_6_gram2_leftRows.map Grid.ofRows
private theorem box30503_6_gram2_left_eq : splitChild? row30503Orientation.signs box30503_6_gram2_run0 0 0 2 3 (136013661336259) false = box30503_6_gram2_left := by decide +kernel

private def box30503_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_6_gram2_run0 0 0 2 3 (136013661336259) true).map Grid.toRows)
private def box30503_6_gram2_right : Option (Grid 12) := box30503_6_gram2_rightRows.map Grid.ofRows
private theorem box30503_6_gram2_right_eq : splitChild? row30503Orientation.signs box30503_6_gram2_run0 0 0 2 3 (136013661336259) true = box30503_6_gram2_right := by decide +kernel

private def box30503_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram2_left.bind (run row30503Orientation.signs 16 0xb295429540915431b982439191b5b160b680b082b29595868563916392305320))).map Grid.toRows)
private def box30503_6_gram3_run0 : Option (Grid 12) := box30503_6_gram3_run0Rows.map Grid.ofRows
private theorem box30503_6_gram3_run0_eq : (box30503_6_gram2_left.bind (run row30503Orientation.signs 16 0xb295429540915431b982439191b5b160b680b082b29595868563916392305320)) = box30503_6_gram3_run0 := by decide +kernel

private theorem box30503_6_gram3_run : box30503_6_gram2_left.bind (run row30503Orientation.signs 16 0xb295429540915431b982439191b5b160b680b082b29595868563916392305320) = box30503_6_gram3_run0 :=
  box30503_6_gram3_run0_eq

private def box30503_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_6_gram3_run0 0 0 2 3 (123645071150107) false).map Grid.toRows)
private def box30503_6_gram3_left : Option (Grid 12) := box30503_6_gram3_leftRows.map Grid.ofRows
private theorem box30503_6_gram3_left_eq : splitChild? row30503Orientation.signs box30503_6_gram3_run0 0 0 2 3 (123645071150107) false = box30503_6_gram3_left := by decide +kernel

private def box30503_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_6_gram3_run0 0 0 2 3 (123645071150107) true).map Grid.toRows)
private def box30503_6_gram3_right : Option (Grid 12) := box30503_6_gram3_rightRows.map Grid.ofRows
private theorem box30503_6_gram3_right_eq : splitChild? row30503Orientation.signs box30503_6_gram3_run0 0 0 2 3 (123645071150107) true = box30503_6_gram3_right := by decide +kernel

private def box30503_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram3_left.bind (run row30503Orientation.signs 32 0x9741712074ba216397536153b7927592b492b982428121807160316021609230318691b581b5b2959265826580939563856390639753425361535362605276327032603250325320))).map Grid.toRows)
private def box30503_6_gram4_run0 : Option (Grid 12) := box30503_6_gram4_run0Rows.map Grid.ofRows
private theorem box30503_6_gram4_run0_eq : (box30503_6_gram3_left.bind (run row30503Orientation.signs 32 0x9741712074ba216397536153b7927592b492b982428121807160316021609230318691b581b5b2959265826580939563856390639753425361535362605276327032603250325320)) = box30503_6_gram4_run0 := by decide +kernel

private def box30503_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram4_run0.bind (run row30503Orientation.signs 4 0x9741712074ba2163))).map Grid.toRows)
private def box30503_6_gram4_run32 : Option (Grid 12) := box30503_6_gram4_run32Rows.map Grid.ofRows
private theorem box30503_6_gram4_run32_eq : (box30503_6_gram4_run0.bind (run row30503Orientation.signs 4 0x9741712074ba2163)) = box30503_6_gram4_run32 := by decide +kernel

private theorem box30503_6_gram4_run : box30503_6_gram3_left.bind (run row30503Orientation.signs 36 0x9741712074ba216397536153b7927592b492b982428121807160316021609230318691b581b5b2959265826580939563856390639753425361535362605276327032603250325320) = box30503_6_gram4_run32 :=
  run_from_eq row30503Orientation.signs 32 4 0x9741712074ba216397536153b7927592b492b982428121807160316021609230318691b581b5b2959265826580939563856390639753425361535362605276327032603250325320 box30503_6_gram4_run0_eq (box30503_6_gram4_run32_eq)

def box30503_6_gram4 : Tree 12 := .close 36 0x9741712074ba216397536153b7927592b492b982428121807160316021609230318691b581b5b2959265826580939563856390639753425361535362605276327032603250325320
private theorem box30503_6_gram4_checked : box30503_6_gram4.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30503_6_gram4_run (by decide +kernel)

private def box30503_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram3_right.bind (run row30503Orientation.signs 32 0x91749783876376537592716074ba91b571949783876376536153b7927592b492b9824280b160316074ba958691b5b795b29542958093978387638563826387927592b492b9829072607253627632703292305320))).map Grid.toRows)
private def box30503_6_gram5_run0 : Option (Grid 12) := box30503_6_gram5_run0Rows.map Grid.ofRows
private theorem box30503_6_gram5_run0_eq : (box30503_6_gram3_right.bind (run row30503Orientation.signs 32 0x91749783876376537592716074ba91b571949783876376536153b7927592b492b9824280b160316074ba958691b5b795b29542958093978387638563826387927592b492b9829072607253627632703292305320)) = box30503_6_gram5_run0 := by decide +kernel

private def box30503_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram5_run0.bind (run row30503Orientation.signs 10 0x91749783876376537592716074ba91b571949783))).map Grid.toRows)
private def box30503_6_gram5_run32 : Option (Grid 12) := box30503_6_gram5_run32Rows.map Grid.ofRows
private theorem box30503_6_gram5_run32_eq : (box30503_6_gram5_run0.bind (run row30503Orientation.signs 10 0x91749783876376537592716074ba91b571949783)) = box30503_6_gram5_run32 := by decide +kernel

private theorem box30503_6_gram5_run : box30503_6_gram3_right.bind (run row30503Orientation.signs 42 0x91749783876376537592716074ba91b571949783876376536153b7927592b492b9824280b160316074ba958691b5b795b29542958093978387638563826387927592b492b9829072607253627632703292305320) = box30503_6_gram5_run32 :=
  run_from_eq row30503Orientation.signs 32 10 0x91749783876376537592716074ba91b571949783876376536153b7927592b492b9824280b160316074ba958691b5b795b29542958093978387638563826387927592b492b9829072607253627632703292305320 box30503_6_gram5_run0_eq (box30503_6_gram5_run32_eq)

def box30503_6_gram5 : Tree 12 := .close 42 0x91749783876376537592716074ba91b571949783876376536153b7927592b492b9824280b160316074ba958691b5b795b29542958093978387638563826387927592b492b9829072607253627632703292305320
private theorem box30503_6_gram5_checked : box30503_6_gram5.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30503_6_gram5_run (by decide +kernel)

def box30503_6_gram3 : Tree 12 := .split 16 0xb295429540915431b982439191b5b160b680b082b29595868563916392305320 2 3 (123645071150107) box30503_6_gram4 box30503_6_gram5
private theorem box30503_6_gram3_checked : box30503_6_gram3.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30503_6_gram3_run box30503_6_gram3_left_eq box30503_6_gram3_right_eq box30503_6_gram4_checked box30503_6_gram5_checked

private def box30503_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_6_gram2_right.bind (run row30503Orientation.signs 1 0x6032))).map Grid.toRows)
private def box30503_6_gram6_run0 : Option (Grid 12) := box30503_6_gram6_run0Rows.map Grid.ofRows
private theorem box30503_6_gram6_run0_eq : (box30503_6_gram2_right.bind (run row30503Orientation.signs 1 0x6032)) = box30503_6_gram6_run0 := by decide +kernel

private theorem box30503_6_gram6_run : box30503_6_gram2_right.bind (run row30503Orientation.signs 1 0x6032) = box30503_6_gram6_run0 :=
  box30503_6_gram6_run0_eq

def box30503_6_gram6 : Tree 12 := .close 1 0x6032
private theorem box30503_6_gram6_checked : box30503_6_gram6.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30503_6_gram6_run (by decide +kernel)

def box30503_6_gram2 : Tree 12 := .split 8 0xb093b392b982b698b098b295b9829230 2 3 (136013661336259) box30503_6_gram3 box30503_6_gram6
private theorem box30503_6_gram2_checked : box30503_6_gram2.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30503_6_gram2_run box30503_6_gram2_left_eq box30503_6_gram2_right_eq box30503_6_gram3_checked box30503_6_gram6_checked

def box30503_6_gram0 : Tree 12 := .split 16 0x3160329853865086319092808520508680939063859754974297539690868763 2 3 (111276480963955) box30503_6_gram1 box30503_6_gram2
private theorem box30503_6_gram0_checked : box30503_6_gram0.checkToFrom row30503Orientation.signs (fun _ => false) box30503_6_start = true :=
  Tree.checkToFrom_split_eq box30503_6_gram0_run box30503_6_gram0_left_eq box30503_6_gram0_right_eq box30503_6_gram1_checked box30503_6_gram2_checked

def box30503_6 : CoherenceTree 12 := .box box30503_6_gram0

theorem box30503_6_checked : box30503_6.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30503Pattern) (s := row30503Orientation.signs) (cuts := row30503Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30503_6_gram0)
    box30503_6_start_eq box30503_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
