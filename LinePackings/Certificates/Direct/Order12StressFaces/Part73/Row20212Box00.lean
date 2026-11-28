module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box20212_0_start : Option (Grid 12) := box20212_0_startRows.map Grid.ofRows
private theorem box20212_0_start_eq : (some (angleStart row20212Pattern row20212Cuts (203787883138514, 204526754952379))) = box20212_0_start := by decide +kernel

private def box20212_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_start.bind (run row20212Orientation.signs 9 0x92533240432121303210ba71214021303210))).map Grid.toRows)
private def box20212_0_gram0_run0 : Option (Grid 12) := box20212_0_gram0_run0Rows.map Grid.ofRows
private theorem box20212_0_gram0_run0_eq : (box20212_0_start.bind (run row20212Orientation.signs 9 0x92533240432121303210ba71214021303210)) = box20212_0_gram0_run0 := by decide +kernel

private theorem box20212_0_gram0_run : box20212_0_start.bind (run row20212Orientation.signs 9 0x92533240432121303210ba71214021303210) = box20212_0_gram0_run0 :=
  box20212_0_gram0_run0_eq

private def box20212_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_0_gram0_run0 0 0 5 6 (74823328549248) false).map Grid.toRows)
private def box20212_0_gram0_left : Option (Grid 12) := box20212_0_gram0_leftRows.map Grid.ofRows
private theorem box20212_0_gram0_left_eq : splitChild? row20212Orientation.signs box20212_0_gram0_run0 0 0 5 6 (74823328549248) false = box20212_0_gram0_left := by decide +kernel

private def box20212_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_0_gram0_run0 0 0 5 6 (74823328549248) true).map Grid.toRows)
private def box20212_0_gram0_right : Option (Grid 12) := box20212_0_gram0_rightRows.map Grid.ofRows
private theorem box20212_0_gram0_right_eq : splitChild? row20212Orientation.signs box20212_0_gram0_run0 0 0 5 6 (74823328549248) true = box20212_0_gram0_right := by decide +kernel

private def box20212_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_gram0_left.bind (run row20212Orientation.signs 32 0x4253a2b1b2a19241432132402140213072a6a296725342539143a9429342a2b1405192414321502132402140213042539143934240514321502132402130425340514321502132402130425343213240213092654253))).map Grid.toRows)
private def box20212_0_gram1_run0 : Option (Grid 12) := box20212_0_gram1_run0Rows.map Grid.ofRows
private theorem box20212_0_gram1_run0_eq : (box20212_0_gram0_left.bind (run row20212Orientation.signs 32 0x4253a2b1b2a19241432132402140213072a6a296725342539143a9429342a2b1405192414321502132402140213042539143934240514321502132402130425340514321502132402130425343213240213092654253)) = box20212_0_gram1_run0 := by decide +kernel

private def box20212_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_gram1_run0.bind (run row20212Orientation.signs 11 0x4253a2b1b2a19241432132402140213072a6a2967253))).map Grid.toRows)
private def box20212_0_gram1_run32 : Option (Grid 12) := box20212_0_gram1_run32Rows.map Grid.ofRows
private theorem box20212_0_gram1_run32_eq : (box20212_0_gram1_run0.bind (run row20212Orientation.signs 11 0x4253a2b1b2a19241432132402140213072a6a2967253)) = box20212_0_gram1_run32 := by decide +kernel

private theorem box20212_0_gram1_run : box20212_0_gram0_left.bind (run row20212Orientation.signs 43 0x4253a2b1b2a19241432132402140213072a6a296725342539143a9429342a2b1405192414321502132402140213042539143934240514321502132402130425340514321502132402130425343213240213092654253) = box20212_0_gram1_run32 :=
  run_from_eq row20212Orientation.signs 32 11 0x4253a2b1b2a19241432132402140213072a6a296725342539143a9429342a2b1405192414321502132402140213042539143934240514321502132402130425340514321502132402130425343213240213092654253 box20212_0_gram1_run0_eq (box20212_0_gram1_run32_eq)

private def box20212_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_0_gram1_run32 0 0 5 6 (44216603311579) false).map Grid.toRows)
private def box20212_0_gram1_left : Option (Grid 12) := box20212_0_gram1_leftRows.map Grid.ofRows
private theorem box20212_0_gram1_left_eq : splitChild? row20212Orientation.signs box20212_0_gram1_run32 0 0 5 6 (44216603311579) false = box20212_0_gram1_left := by decide +kernel

private def box20212_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_0_gram1_run32 0 0 5 6 (44216603311579) true).map Grid.toRows)
private def box20212_0_gram1_right : Option (Grid 12) := box20212_0_gram1_rightRows.map Grid.ofRows
private theorem box20212_0_gram1_right_eq : splitChild? row20212Orientation.signs box20212_0_gram1_run32 0 0 5 6 (44216603311579) true = box20212_0_gram1_right := by decide +kernel

private def box20212_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_gram1_left.bind (run row20212Orientation.signs 32 0xb398b9659365b9836372b652b352653272b1b6a176a1b2a1ba7193b8a29663959365619464536372b352a9427132a2b172b176a1b2a172a1924191a6a296a942924161949143934276b1b6a192656194b65264526152))).map Grid.toRows)
private def box20212_0_gram2_run0 : Option (Grid 12) := box20212_0_gram2_run0Rows.map Grid.ofRows
private theorem box20212_0_gram2_run0_eq : (box20212_0_gram1_left.bind (run row20212Orientation.signs 32 0xb398b9659365b9836372b652b352653272b1b6a176a1b2a1ba7193b8a29663959365619464536372b352a9427132a2b172b176a1b2a172a1924191a6a296a942924161949143934276b1b6a192656194b65264526152)) = box20212_0_gram2_run0 := by decide +kernel

private def box20212_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_gram2_run0.bind (run row20212Orientation.signs 11 0xb398b9659365b9836372b652b352653272b1b6a176a1))).map Grid.toRows)
private def box20212_0_gram2_run32 : Option (Grid 12) := box20212_0_gram2_run32Rows.map Grid.ofRows
private theorem box20212_0_gram2_run32_eq : (box20212_0_gram2_run0.bind (run row20212Orientation.signs 11 0xb398b9659365b9836372b652b352653272b1b6a176a1)) = box20212_0_gram2_run32 := by decide +kernel

private theorem box20212_0_gram2_run : box20212_0_gram1_left.bind (run row20212Orientation.signs 43 0xb398b9659365b9836372b652b352653272b1b6a176a1b2a1ba7193b8a29663959365619464536372b352a9427132a2b172b176a1b2a172a1924191a6a296a942924161949143934276b1b6a192656194b65264526152) = box20212_0_gram2_run32 :=
  run_from_eq row20212Orientation.signs 32 11 0xb398b9659365b9836372b652b352653272b1b6a176a1b2a1ba7193b8a29663959365619464536372b352a9427132a2b172b176a1b2a172a1924191a6a296a942924161949143934276b1b6a192656194b65264526152 box20212_0_gram2_run0_eq (box20212_0_gram2_run32_eq)

def box20212_0_gram2 : Tree 12 := .close 43 0xb398b9659365b9836372b652b352653272b1b6a176a1b2a1ba7193b8a29663959365619464536372b352a9427132a2b172b176a1b2a172a1924191a6a296a942924161949143934276b1b6a192656194b65264526152
private theorem box20212_0_gram2_checked : box20212_0_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box20212_0_gram2_run (by decide +kernel)

private def box20212_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_gram1_right.bind (run row20212Orientation.signs 3 0x926592549562))).map Grid.toRows)
private def box20212_0_gram3_run0 : Option (Grid 12) := box20212_0_gram3_run0Rows.map Grid.ofRows
private theorem box20212_0_gram3_run0_eq : (box20212_0_gram1_right.bind (run row20212Orientation.signs 3 0x926592549562)) = box20212_0_gram3_run0 := by decide +kernel

private theorem box20212_0_gram3_run : box20212_0_gram1_right.bind (run row20212Orientation.signs 3 0x926592549562) = box20212_0_gram3_run0 :=
  box20212_0_gram3_run0_eq

def box20212_0_gram3 : Tree 12 := .close 3 0x926592549562
private theorem box20212_0_gram3_checked : box20212_0_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_0_gram3_run (by decide +kernel)

def box20212_0_gram1 : Tree 12 := .split 43 0x4253a2b1b2a19241432132402140213072a6a296725342539143a9429342a2b1405192414321502132402140213042539143934240514321502132402130425340514321502132402130425343213240213092654253 5 6 (44216603311579) box20212_0_gram2 box20212_0_gram3
private theorem box20212_0_gram1_checked : box20212_0_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_0_gram1_run box20212_0_gram1_left_eq box20212_0_gram1_right_eq box20212_0_gram2_checked box20212_0_gram3_checked

private def box20212_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_0_gram0_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_0_gram4_run0 : Option (Grid 12) := box20212_0_gram4_run0Rows.map Grid.ofRows
private theorem box20212_0_gram4_run0_eq : (box20212_0_gram0_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_0_gram4_run0 := by decide +kernel

private theorem box20212_0_gram4_run : box20212_0_gram0_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_0_gram4_run0 :=
  box20212_0_gram4_run0_eq

def box20212_0_gram4 : Tree 12 := .close 1 0x9562
private theorem box20212_0_gram4_checked : box20212_0_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_0_gram4_run (by decide +kernel)

def box20212_0_gram0 : Tree 12 := .split 9 0x92533240432121303210ba71214021303210 5 6 (74823328549248) box20212_0_gram1 box20212_0_gram4
private theorem box20212_0_gram0_checked : box20212_0_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_0_start = true :=
  Tree.checkToFrom_split_eq box20212_0_gram0_run box20212_0_gram0_left_eq box20212_0_gram0_right_eq box20212_0_gram1_checked box20212_0_gram4_checked

def box20212_0 : CoherenceTree 12 := .box box20212_0_gram0

theorem box20212_0_checked : box20212_0.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box20212_0_gram0)
    box20212_0_start_eq box20212_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
