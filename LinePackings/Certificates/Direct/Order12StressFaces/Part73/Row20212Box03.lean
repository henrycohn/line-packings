module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box20212_3_start : Option (Grid 12) := box20212_3_startRows.map Grid.ofRows
private theorem box20212_3_start_eq : (some (angleStart row20212Pattern row20212Cuts (205265626766245, 205635062673177))) = box20212_3_start := by decide +kernel

private def box20212_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_start.bind (run row20212Orientation.signs 16 0x405192534253432150213240213042533240432121303210ba71214021303210))).map Grid.toRows)
private def box20212_3_gram0_run0 : Option (Grid 12) := box20212_3_gram0_run0Rows.map Grid.ofRows
private theorem box20212_3_gram0_run0_eq : (box20212_3_start.bind (run row20212Orientation.signs 16 0x405192534253432150213240213042533240432121303210ba71214021303210)) = box20212_3_gram0_run0 := by decide +kernel

private theorem box20212_3_gram0_run : box20212_3_start.bind (run row20212Orientation.signs 16 0x405192534253432150213240213042533240432121303210ba71214021303210) = box20212_3_gram0_run0 :=
  box20212_3_gram0_run0_eq

private def box20212_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_3_gram0_run0 0 0 5 6 (77609465449625) false).map Grid.toRows)
private def box20212_3_gram0_left : Option (Grid 12) := box20212_3_gram0_leftRows.map Grid.ofRows
private theorem box20212_3_gram0_left_eq : splitChild? row20212Orientation.signs box20212_3_gram0_run0 0 0 5 6 (77609465449625) false = box20212_3_gram0_left := by decide +kernel

private def box20212_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_3_gram0_run0 0 0 5 6 (77609465449625) true).map Grid.toRows)
private def box20212_3_gram0_right : Option (Grid 12) := box20212_3_gram0_rightRows.map Grid.ofRows
private theorem box20212_3_gram0_right_eq : splitChild? row20212Orientation.signs box20212_3_gram0_run0 0 0 5 6 (77609465449625) true = box20212_3_gram0_right := by decide +kernel

private def box20212_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_gram0_left.bind (run row20212Orientation.signs 32 0x924163208453914360529342405193419241b4214321502132402130425391439342405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021309265405143215021324021402130))).map Grid.toRows)
private def box20212_3_gram1_run0 : Option (Grid 12) := box20212_3_gram1_run0Rows.map Grid.ofRows
private theorem box20212_3_gram1_run0_eq : (box20212_3_gram0_left.bind (run row20212Orientation.signs 32 0x924163208453914360529342405193419241b4214321502132402130425391439342405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021309265405143215021324021402130)) = box20212_3_gram1_run0 := by decide +kernel

private def box20212_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_gram1_run0.bind (run row20212Orientation.signs 18 0x924163208453914360529342405193419241b42143215021324021304253914393424051))).map Grid.toRows)
private def box20212_3_gram1_run32 : Option (Grid 12) := box20212_3_gram1_run32Rows.map Grid.ofRows
private theorem box20212_3_gram1_run32_eq : (box20212_3_gram1_run0.bind (run row20212Orientation.signs 18 0x924163208453914360529342405193419241b42143215021324021304253914393424051)) = box20212_3_gram1_run32 := by decide +kernel

private theorem box20212_3_gram1_run : box20212_3_gram0_left.bind (run row20212Orientation.signs 50 0x924163208453914360529342405193419241b4214321502132402130425391439342405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021309265405143215021324021402130) = box20212_3_gram1_run32 :=
  run_from_eq row20212Orientation.signs 32 18 0x924163208453914360529342405193419241b4214321502132402130425391439342405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021309265405143215021324021402130 box20212_3_gram1_run0_eq (box20212_3_gram1_run32_eq)

private def box20212_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_3_gram1_run32 0 0 5 6 (47757202688767) false).map Grid.toRows)
private def box20212_3_gram1_left : Option (Grid 12) := box20212_3_gram1_leftRows.map Grid.ofRows
private theorem box20212_3_gram1_left_eq : splitChild? row20212Orientation.signs box20212_3_gram1_run32 0 0 5 6 (47757202688767) false = box20212_3_gram1_left := by decide +kernel

private def box20212_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_3_gram1_run32 0 0 5 6 (47757202688767) true).map Grid.toRows)
private def box20212_3_gram1_right : Option (Grid 12) := box20212_3_gram1_rightRows.map Grid.ofRows
private theorem box20212_3_gram1_right_eq : splitChild? row20212Orientation.signs box20212_3_gram1_run32 0 0 5 6 (47757202688767) true = box20212_3_gram1_right := by decide +kernel

private def box20212_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_gram1_left.bind (run row20212Orientation.signs 32 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b05264326032b2a18490b980a29663958043b052a942a2b1b2a1849063a7a296a942a34293429042a2b1b2a1b94192419031a296a942914292419143934292656152))).map Grid.toRows)
private def box20212_3_gram2_run0 : Option (Grid 12) := box20212_3_gram2_run0Rows.map Grid.ofRows
private theorem box20212_3_gram2_run0_eq : (box20212_3_gram1_left.bind (run row20212Orientation.signs 32 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b05264326032b2a18490b980a29663958043b052a942a2b1b2a1849063a7a296a942a34293429042a2b1b2a1b94192419031a296a942914292419143934292656152)) = box20212_3_gram2_run0 := by decide +kernel

private def box20212_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_gram2_run0.bind (run row20212Orientation.signs 29 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b052))).map Grid.toRows)
private def box20212_3_gram2_run32 : Option (Grid 12) := box20212_3_gram2_run32Rows.map Grid.ofRows
private theorem box20212_3_gram2_run32_eq : (box20212_3_gram2_run0.bind (run row20212Orientation.signs 29 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b052)) = box20212_3_gram2_run32 := by decide +kernel

private theorem box20212_3_gram2_run : box20212_3_gram1_left.bind (run row20212Orientation.signs 61 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b05264326032b2a18490b980a29663958043b052a942a2b1b2a1849063a7a296a942a34293429042a2b1b2a1b94192419031a296a942914292419143934292656152) = box20212_3_gram2_run32 :=
  run_from_eq row20212Orientation.signs 32 29 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b05264326032b2a18490b980a29663958043b052a942a2b1b2a1849063a7a296a942a34293429042a2b1b2a1b94192419031a296a942914292419143934292656152 box20212_3_gram2_run0_eq (box20212_3_gram2_run32_eq)

def box20212_3_gram2 : Tree 12 := .close 61 0x965363926372536272b176a163b993b8b39872b5b695b965619475637263b3526432b6a176a1b2a1ba61a2616321b980b695619480439062b05264326032b2a18490b980a29663958043b052a942a2b1b2a1849063a7a296a942a34293429042a2b1b2a1b94192419031a296a942914292419143934292656152
private theorem box20212_3_gram2_checked : box20212_3_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box20212_3_gram2_run (by decide +kernel)

private def box20212_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_gram1_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_3_gram3_run0 : Option (Grid 12) := box20212_3_gram3_run0Rows.map Grid.ofRows
private theorem box20212_3_gram3_run0_eq : (box20212_3_gram1_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_3_gram3_run0 := by decide +kernel

private theorem box20212_3_gram3_run : box20212_3_gram1_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_3_gram3_run0 :=
  box20212_3_gram3_run0_eq

def box20212_3_gram3 : Tree 12 := .close 1 0x9562
private theorem box20212_3_gram3_checked : box20212_3_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_3_gram3_run (by decide +kernel)

def box20212_3_gram1 : Tree 12 := .split 50 0x924163208453914360529342405193419241b4214321502132402130425391439342405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021309265405143215021324021402130 5 6 (47757202688767) box20212_3_gram2 box20212_3_gram3
private theorem box20212_3_gram1_checked : box20212_3_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_3_gram1_run box20212_3_gram1_left_eq box20212_3_gram1_right_eq box20212_3_gram2_checked box20212_3_gram3_checked

private def box20212_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_3_gram0_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_3_gram4_run0 : Option (Grid 12) := box20212_3_gram4_run0Rows.map Grid.ofRows
private theorem box20212_3_gram4_run0_eq : (box20212_3_gram0_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_3_gram4_run0 := by decide +kernel

private theorem box20212_3_gram4_run : box20212_3_gram0_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_3_gram4_run0 :=
  box20212_3_gram4_run0_eq

def box20212_3_gram4 : Tree 12 := .close 1 0x9562
private theorem box20212_3_gram4_checked : box20212_3_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_3_gram4_run (by decide +kernel)

def box20212_3_gram0 : Tree 12 := .split 16 0x405192534253432150213240213042533240432121303210ba71214021303210 5 6 (77609465449625) box20212_3_gram1 box20212_3_gram4
private theorem box20212_3_gram0_checked : box20212_3_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_3_start = true :=
  Tree.checkToFrom_split_eq box20212_3_gram0_run box20212_3_gram0_left_eq box20212_3_gram0_right_eq box20212_3_gram1_checked box20212_3_gram4_checked

def box20212_3 : CoherenceTree 12 := .box box20212_3_gram0

theorem box20212_3_checked : box20212_3.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box20212_3_gram0)
    box20212_3_start_eq box20212_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
