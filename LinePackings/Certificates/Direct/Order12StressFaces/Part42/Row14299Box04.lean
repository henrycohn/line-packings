module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box14299_4_start : Option (Grid 12) := box14299_4_startRows.map Grid.ofRows
private theorem box14299_4_start_eq : (some (angleStart row14299Pattern row14299Cuts (205635062673177, 206004498580110))) = box14299_4_start := by decide +kernel

private def box14299_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_start.bind (run row14299Orientation.signs 12 0x2130321040312130431032108295a09343a1408184902130))).map Grid.toRows)
private def box14299_4_gram0_run0 : Option (Grid 12) := box14299_4_gram0_run0Rows.map Grid.ofRows
private theorem box14299_4_gram0_run0_eq : (box14299_4_start.bind (run row14299Orientation.signs 12 0x2130321040312130431032108295a09343a1408184902130)) = box14299_4_gram0_run0 := by decide +kernel

private theorem box14299_4_gram0_run : box14299_4_start.bind (run row14299Orientation.signs 12 0x2130321040312130431032108295a09343a1408184902130) = box14299_4_gram0_run0 :=
  box14299_4_gram0_run0_eq

private def box14299_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_4_gram0_run0 0 0 3 11 (-93031637141132) false).map Grid.toRows)
private def box14299_4_gram0_left : Option (Grid 12) := box14299_4_gram0_leftRows.map Grid.ofRows
private theorem box14299_4_gram0_left_eq : splitChild? row14299Orientation.signs box14299_4_gram0_run0 0 0 3 11 (-93031637141132) false = box14299_4_gram0_left := by decide +kernel

private def box14299_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_4_gram0_run0 0 0 3 11 (-93031637141132) true).map Grid.toRows)
private def box14299_4_gram0_right : Option (Grid 12) := box14299_4_gram0_rightRows.map Grid.ofRows
private theorem box14299_4_gram0_right_eq : splitChild? row14299Orientation.signs box14299_4_gram0_run0 0 0 3 11 (-93031637141132) true = box14299_4_gram0_right := by decide +kernel

private def box14299_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram0_left.bind (run row14299Orientation.signs 20 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b073b3904310b097b093b073))).map Grid.toRows)
private def box14299_4_gram1_run0 : Option (Grid 12) := box14299_4_gram1_run0Rows.map Grid.ofRows
private theorem box14299_4_gram1_run0_eq : (box14299_4_gram0_left.bind (run row14299Orientation.signs 20 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b073b3904310b097b093b073)) = box14299_4_gram1_run0 := by decide +kernel

private theorem box14299_4_gram1_run : box14299_4_gram0_left.bind (run row14299Orientation.signs 20 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b073b3904310b097b093b073) = box14299_4_gram1_run0 :=
  box14299_4_gram1_run0_eq

private def box14299_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_4_gram1_run0 0 0 3 4 (90982602811544) false).map Grid.toRows)
private def box14299_4_gram1_left : Option (Grid 12) := box14299_4_gram1_leftRows.map Grid.ofRows
private theorem box14299_4_gram1_left_eq : splitChild? row14299Orientation.signs box14299_4_gram1_run0 0 0 3 4 (90982602811544) false = box14299_4_gram1_left := by decide +kernel

private def box14299_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_4_gram1_run0 0 0 3 4 (90982602811544) true).map Grid.toRows)
private def box14299_4_gram1_right : Option (Grid 12) := box14299_4_gram1_rightRows.map Grid.ofRows
private theorem box14299_4_gram1_right_eq : splitChild? row14299Orientation.signs box14299_4_gram1_run0 0 0 3 4 (90982602811544) true = box14299_4_gram1_right := by decide +kernel

private def box14299_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram1_left.bind (run row14299Orientation.signs 26 0xa052a0945084a54343a1a231403184b0b097a3945394a194538497839143508243a184b0b940984070b9a194b07391434031b390))).map Grid.toRows)
private def box14299_4_gram2_run0 : Option (Grid 12) := box14299_4_gram2_run0Rows.map Grid.ofRows
private theorem box14299_4_gram2_run0_eq : (box14299_4_gram1_left.bind (run row14299Orientation.signs 26 0xa052a0945084a54343a1a231403184b0b097a3945394a194538497839143508243a184b0b940984070b9a194b07391434031b390)) = box14299_4_gram2_run0 := by decide +kernel

private theorem box14299_4_gram2_run : box14299_4_gram1_left.bind (run row14299Orientation.signs 26 0xa052a0945084a54343a1a231403184b0b097a3945394a194538497839143508243a184b0b940984070b9a194b07391434031b390) = box14299_4_gram2_run0 :=
  box14299_4_gram2_run0_eq

def box14299_4_gram2 : Tree 12 := .close 26 0xa052a0945084a54343a1a231403184b0b097a3945394a194538497839143508243a184b0b940984070b9a194b07391434031b390
private theorem box14299_4_gram2_checked : box14299_4_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_4_gram2_run (by decide +kernel)

private def box14299_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram1_right.bind (run row14299Orientation.signs 8 0x30b770b3b073b0434031b34043104031))).map Grid.toRows)
private def box14299_4_gram3_run0 : Option (Grid 12) := box14299_4_gram3_run0Rows.map Grid.ofRows
private theorem box14299_4_gram3_run0_eq : (box14299_4_gram1_right.bind (run row14299Orientation.signs 8 0x30b770b3b073b0434031b34043104031)) = box14299_4_gram3_run0 := by decide +kernel

private theorem box14299_4_gram3_run : box14299_4_gram1_right.bind (run row14299Orientation.signs 8 0x30b770b3b073b0434031b34043104031) = box14299_4_gram3_run0 :=
  box14299_4_gram3_run0_eq

def box14299_4_gram3 : Tree 12 := .close 8 0x30b770b3b073b0434031b34043104031
private theorem box14299_4_gram3_checked : box14299_4_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_4_gram3_run (by decide +kernel)

def box14299_4_gram1 : Tree 12 := .split 20 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b073b3904310b097b093b073 3 4 (90982602811544) box14299_4_gram2 box14299_4_gram3
private theorem box14299_4_gram1_checked : box14299_4_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_4_gram1_run box14299_4_gram1_left_eq box14299_4_gram1_right_eq box14299_4_gram2_checked box14299_4_gram3_checked

private def box14299_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram0_right.bind (run row14299Orientation.signs 8 0x4310403143104031431087b340314310))).map Grid.toRows)
private def box14299_4_gram4_run0 : Option (Grid 12) := box14299_4_gram4_run0Rows.map Grid.ofRows
private theorem box14299_4_gram4_run0_eq : (box14299_4_gram0_right.bind (run row14299Orientation.signs 8 0x4310403143104031431087b340314310)) = box14299_4_gram4_run0 := by decide +kernel

private theorem box14299_4_gram4_run : box14299_4_gram0_right.bind (run row14299Orientation.signs 8 0x4310403143104031431087b340314310) = box14299_4_gram4_run0 :=
  box14299_4_gram4_run0_eq

private def box14299_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_4_gram4_run0 0 0 3 4 (90982602811544) false).map Grid.toRows)
private def box14299_4_gram4_left : Option (Grid 12) := box14299_4_gram4_leftRows.map Grid.ofRows
private theorem box14299_4_gram4_left_eq : splitChild? row14299Orientation.signs box14299_4_gram4_run0 0 0 3 4 (90982602811544) false = box14299_4_gram4_left := by decide +kernel

private def box14299_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_4_gram4_run0 0 0 3 4 (90982602811544) true).map Grid.toRows)
private def box14299_4_gram4_right : Option (Grid 12) := box14299_4_gram4_rightRows.map Grid.ofRows
private theorem box14299_4_gram4_right_eq : splitChild? row14299Orientation.signs box14299_4_gram4_run0 0 0 3 4 (90982602811544) true = box14299_4_gram4_right := by decide +kernel

private def box14299_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram4_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543a781a271539872a6a89581a370939783a781a271984072a6a895a543a781a871a731a23140315398a895a394a1948193a543914343a198405394a19491434031))).map Grid.toRows)
private def box14299_4_gram5_run0 : Option (Grid 12) := box14299_4_gram5_run0Rows.map Grid.ofRows
private theorem box14299_4_gram5_run0_eq : (box14299_4_gram4_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543a781a271539872a6a89581a370939783a781a271984072a6a895a543a781a871a731a23140315398a895a394a1948193a543914343a198405394a19491434031)) = box14299_4_gram5_run0 := by decide +kernel

private def box14299_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram5_run0.bind (run row14299Orientation.signs 20 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543))).map Grid.toRows)
private def box14299_4_gram5_run32 : Option (Grid 12) := box14299_4_gram5_run32Rows.map Grid.ofRows
private theorem box14299_4_gram5_run32_eq : (box14299_4_gram5_run0.bind (run row14299Orientation.signs 20 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543)) = box14299_4_gram5_run32 := by decide +kernel

private theorem box14299_4_gram5_run : box14299_4_gram4_left.bind (run row14299Orientation.signs 52 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543a781a271539872a6a89581a370939783a781a271984072a6a895a543a781a871a731a23140315398a895a394a1948193a543914343a198405394a19491434031) = box14299_4_gram5_run32 :=
  run_from_eq row14299Orientation.signs 32 20 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543a781a271539872a6a89581a370939783a781a271984072a6a895a543a781a871a731a23140315398a895a394a1948193a543914343a198405394a19491434031 box14299_4_gram5_run0_eq (box14299_4_gram5_run32_eq)

def box14299_4_gram5 : Tree 12 := .close 52 0xa062a23121303210219772a692856072a27182a0a83072a6a076a0946072a781a27172a6a895a543a781a271539872a6a89581a370939783a781a271984072a6a895a543a781a871a731a23140315398a895a394a1948193a543914343a198405394a19491434031
private theorem box14299_4_gram5_checked : box14299_4_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_4_gram5_run (by decide +kernel)

private def box14299_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_4_gram4_right.bind (run row14299Orientation.signs 23 0x805282a1a841a831a2312150a830a394a194a0945184508481939143904380435082403198408430431080434031))).map Grid.toRows)
private def box14299_4_gram6_run0 : Option (Grid 12) := box14299_4_gram6_run0Rows.map Grid.ofRows
private theorem box14299_4_gram6_run0_eq : (box14299_4_gram4_right.bind (run row14299Orientation.signs 23 0x805282a1a841a831a2312150a830a394a194a0945184508481939143904380435082403198408430431080434031)) = box14299_4_gram6_run0 := by decide +kernel

private theorem box14299_4_gram6_run : box14299_4_gram4_right.bind (run row14299Orientation.signs 23 0x805282a1a841a831a2312150a830a394a194a0945184508481939143904380435082403198408430431080434031) = box14299_4_gram6_run0 :=
  box14299_4_gram6_run0_eq

def box14299_4_gram6 : Tree 12 := .close 23 0x805282a1a841a831a2312150a830a394a194a0945184508481939143904380435082403198408430431080434031
private theorem box14299_4_gram6_checked : box14299_4_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_4_gram6_run (by decide +kernel)

def box14299_4_gram4 : Tree 12 := .split 8 0x4310403143104031431087b340314310 3 4 (90982602811544) box14299_4_gram5 box14299_4_gram6
private theorem box14299_4_gram4_checked : box14299_4_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_4_gram4_run box14299_4_gram4_left_eq box14299_4_gram4_right_eq box14299_4_gram5_checked box14299_4_gram6_checked

def box14299_4_gram0 : Tree 12 := .split 12 0x2130321040312130431032108295a09343a1408184902130 3 11 (-93031637141132) box14299_4_gram1 box14299_4_gram4
private theorem box14299_4_gram0_checked : box14299_4_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_4_start = true :=
  Tree.checkToFrom_split_eq box14299_4_gram0_run box14299_4_gram0_left_eq box14299_4_gram0_right_eq box14299_4_gram1_checked box14299_4_gram4_checked

def box14299_4 : CoherenceTree 12 := .box box14299_4_gram0

theorem box14299_4_checked : box14299_4.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box14299_4_gram0)
    box14299_4_start_eq box14299_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
