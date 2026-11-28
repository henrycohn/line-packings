module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box14299_5_start : Option (Grid 12) := box14299_5_startRows.map Grid.ofRows
private theorem box14299_5_start_eq : (some (angleStart row14299Pattern row14299Cuts (206004498580110, 206373934487043))) = box14299_5_start := by decide +kernel

private def box14299_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_start.bind (run row14299Orientation.signs 13 0x403121304310321040312130321043a121303210a194a0932130))).map Grid.toRows)
private def box14299_5_gram0_run0 : Option (Grid 12) := box14299_5_gram0_run0Rows.map Grid.ofRows
private theorem box14299_5_gram0_run0_eq : (box14299_5_start.bind (run row14299Orientation.signs 13 0x403121304310321040312130321043a121303210a194a0932130)) = box14299_5_gram0_run0 := by decide +kernel

private theorem box14299_5_gram0_run : box14299_5_start.bind (run row14299Orientation.signs 13 0x403121304310321040312130321043a121303210a194a0932130) = box14299_5_gram0_run0 :=
  box14299_5_gram0_run0_eq

private def box14299_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_5_gram0_run0 0 0 3 11 (-93827184948784) false).map Grid.toRows)
private def box14299_5_gram0_left : Option (Grid 12) := box14299_5_gram0_leftRows.map Grid.ofRows
private theorem box14299_5_gram0_left_eq : splitChild? row14299Orientation.signs box14299_5_gram0_run0 0 0 3 11 (-93827184948784) false = box14299_5_gram0_left := by decide +kernel

private def box14299_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_5_gram0_run0 0 0 3 11 (-93827184948784) true).map Grid.toRows)
private def box14299_5_gram0_right : Option (Grid 12) := box14299_5_gram0_rightRows.map Grid.ofRows
private theorem box14299_5_gram0_right_eq : splitChild? row14299Orientation.signs box14299_5_gram0_run0 0 0 3 11 (-93827184948784) true = box14299_5_gram0_right := by decide +kernel

private def box14299_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram0_left.bind (run row14299Orientation.signs 18 0xb073b390b073b3904310b0734031b3904310b0734031b3904310b097b093b07340314310))).map Grid.toRows)
private def box14299_5_gram1_run0 : Option (Grid 12) := box14299_5_gram1_run0Rows.map Grid.ofRows
private theorem box14299_5_gram1_run0_eq : (box14299_5_gram0_left.bind (run row14299Orientation.signs 18 0xb073b390b073b3904310b0734031b3904310b0734031b3904310b097b093b07340314310)) = box14299_5_gram1_run0 := by decide +kernel

private theorem box14299_5_gram1_run : box14299_5_gram0_left.bind (run row14299Orientation.signs 18 0xb073b390b073b3904310b0734031b3904310b0734031b3904310b097b093b07340314310) = box14299_5_gram1_run0 :=
  box14299_5_gram1_run0_eq

private def box14299_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_5_gram1_run0 0 0 3 4 (91797686658180) false).map Grid.toRows)
private def box14299_5_gram1_left : Option (Grid 12) := box14299_5_gram1_leftRows.map Grid.ofRows
private theorem box14299_5_gram1_left_eq : splitChild? row14299Orientation.signs box14299_5_gram1_run0 0 0 3 4 (91797686658180) false = box14299_5_gram1_left := by decide +kernel

private def box14299_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_5_gram1_run0 0 0 3 4 (91797686658180) true).map Grid.toRows)
private def box14299_5_gram1_right : Option (Grid 12) := box14299_5_gram1_rightRows.map Grid.ofRows
private theorem box14299_5_gram1_right_eq : splitChild? row14299Orientation.signs box14299_5_gram1_run0 0 0 3 4 (91797686658180) true = box14299_5_gram1_right := by decide +kernel

private def box14299_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram1_left.bind (run row14299Orientation.signs 31 0x431040a990a4a05240315084a543508243a1a231403184b0b097a3945394a19453849783914343a184b0b940984070b9a1949783b0739143403198b0b390))).map Grid.toRows)
private def box14299_5_gram2_run0 : Option (Grid 12) := box14299_5_gram2_run0Rows.map Grid.ofRows
private theorem box14299_5_gram2_run0_eq : (box14299_5_gram1_left.bind (run row14299Orientation.signs 31 0x431040a990a4a05240315084a543508243a1a231403184b0b097a3945394a19453849783914343a184b0b940984070b9a1949783b0739143403198b0b390)) = box14299_5_gram2_run0 := by decide +kernel

private theorem box14299_5_gram2_run : box14299_5_gram1_left.bind (run row14299Orientation.signs 31 0x431040a990a4a05240315084a543508243a1a231403184b0b097a3945394a19453849783914343a184b0b940984070b9a1949783b0739143403198b0b390) = box14299_5_gram2_run0 :=
  box14299_5_gram2_run0_eq

def box14299_5_gram2 : Tree 12 := .close 31 0x431040a990a4a05240315084a543508243a1a231403184b0b097a3945394a19453849783914343a184b0b940984070b9a1949783b0739143403198b0b390
private theorem box14299_5_gram2_checked : box14299_5_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_5_gram2_run (by decide +kernel)

private def box14299_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram1_right.bind (run row14299Orientation.signs 9 0xb073b0434031b3404310b073b0434031b340))).map Grid.toRows)
private def box14299_5_gram3_run0 : Option (Grid 12) := box14299_5_gram3_run0Rows.map Grid.ofRows
private theorem box14299_5_gram3_run0_eq : (box14299_5_gram1_right.bind (run row14299Orientation.signs 9 0xb073b0434031b3404310b073b0434031b340)) = box14299_5_gram3_run0 := by decide +kernel

private theorem box14299_5_gram3_run : box14299_5_gram1_right.bind (run row14299Orientation.signs 9 0xb073b0434031b3404310b073b0434031b340) = box14299_5_gram3_run0 :=
  box14299_5_gram3_run0_eq

def box14299_5_gram3 : Tree 12 := .close 9 0xb073b0434031b3404310b073b0434031b340
private theorem box14299_5_gram3_checked : box14299_5_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_5_gram3_run (by decide +kernel)

def box14299_5_gram1 : Tree 12 := .split 18 0xb073b390b073b3904310b0734031b3904310b0734031b3904310b097b093b07340314310 3 4 (91797686658180) box14299_5_gram2 box14299_5_gram3
private theorem box14299_5_gram1_checked : box14299_5_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_5_gram1_run box14299_5_gram1_left_eq box14299_5_gram1_right_eq box14299_5_gram2_checked box14299_5_gram3_checked

private def box14299_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram0_right.bind (run row14299Orientation.signs 4 0x431087b340314310))).map Grid.toRows)
private def box14299_5_gram4_run0 : Option (Grid 12) := box14299_5_gram4_run0Rows.map Grid.ofRows
private theorem box14299_5_gram4_run0_eq : (box14299_5_gram0_right.bind (run row14299Orientation.signs 4 0x431087b340314310)) = box14299_5_gram4_run0 := by decide +kernel

private theorem box14299_5_gram4_run : box14299_5_gram0_right.bind (run row14299Orientation.signs 4 0x431087b340314310) = box14299_5_gram4_run0 :=
  box14299_5_gram4_run0_eq

private def box14299_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_5_gram4_run0 0 0 3 4 (91797686658180) false).map Grid.toRows)
private def box14299_5_gram4_left : Option (Grid 12) := box14299_5_gram4_leftRows.map Grid.ofRows
private theorem box14299_5_gram4_left_eq : splitChild? row14299Orientation.signs box14299_5_gram4_run0 0 0 3 4 (91797686658180) false = box14299_5_gram4_left := by decide +kernel

private def box14299_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_5_gram4_run0 0 0 3 4 (91797686658180) true).map Grid.toRows)
private def box14299_5_gram4_right : Option (Grid 12) := box14299_5_gram4_rightRows.map Grid.ofRows
private theorem box14299_5_gram4_right_eq : splitChild? row14299Orientation.signs box14299_5_gram4_run0 0 0 3 4 (91797686658180) true = box14299_5_gram4_right := by decide +kernel

private def box14299_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram4_left.bind (run row14299Orientation.signs 32 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a27140319840a830421072a6a895a194a094a543914343a1a781a731a231a03140315398a895a3945394a1948193a543914343a19840a8305394a194a09491434031))).map Grid.toRows)
private def box14299_5_gram5_run0 : Option (Grid 12) := box14299_5_gram5_run0Rows.map Grid.ofRows
private theorem box14299_5_gram5_run0_eq : (box14299_5_gram4_left.bind (run row14299Orientation.signs 32 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a27140319840a830421072a6a895a194a094a543914343a1a781a731a231a03140315398a895a3945394a1948193a543914343a19840a8305394a194a09491434031)) = box14299_5_gram5_run0 := by decide +kernel

private def box14299_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram5_run0.bind (run row14299Orientation.signs 32 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a271))).map Grid.toRows)
private def box14299_5_gram5_run32 : Option (Grid 12) := box14299_5_gram5_run32Rows.map Grid.ofRows
private theorem box14299_5_gram5_run32_eq : (box14299_5_gram5_run0.bind (run row14299Orientation.signs 32 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a271)) = box14299_5_gram5_run32 := by decide +kernel

private def box14299_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram5_run32.bind (run row14299Orientation.signs 10 0x40a990a4a062a231324021303210429592856072))).map Grid.toRows)
private def box14299_5_gram5_run64 : Option (Grid 12) := box14299_5_gram5_run64Rows.map Grid.ofRows
private theorem box14299_5_gram5_run64_eq : (box14299_5_gram5_run32.bind (run row14299Orientation.signs 10 0x40a990a4a062a231324021303210429592856072)) = box14299_5_gram5_run64 := by decide +kernel

private theorem box14299_5_gram5_run : box14299_5_gram4_left.bind (run row14299Orientation.signs 74 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a27140319840a830421072a6a895a194a094a543914343a1a781a731a231a03140315398a895a3945394a1948193a543914343a19840a8305394a194a09491434031) = box14299_5_gram5_run64 :=
  run_from_eq row14299Orientation.signs 32 42 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a27140319840a830421072a6a895a194a094a543914343a1a781a731a231a03140315398a895a3945394a1948193a543914343a19840a8305394a194a09491434031 box14299_5_gram5_run0_eq (run_from_eq row14299Orientation.signs 32 10 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a271 box14299_5_gram5_run32_eq (box14299_5_gram5_run64_eq))

def box14299_5_gram5 : Tree 12 := .close 74 0x40a990a4a062a23132402130321042959285607282a0a83072a6a0766072a781a27172a6a895a09481a370939783a543a781a271539872a6a89581a3a543a781a271a7319840539872a6a895a39481a3a781a27140319840a830421072a6a895a194a094a543914343a1a781a731a231a03140315398a895a3945394a1948193a543914343a19840a8305394a194a09491434031
private theorem box14299_5_gram5_checked : box14299_5_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_5_gram5_run (by decide +kernel)

private def box14299_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_5_gram4_right.bind (run row14299Orientation.signs 20 0xa052a581a841a831a231a830a394a194a09451845084819391439043403198408430431080434031))).map Grid.toRows)
private def box14299_5_gram6_run0 : Option (Grid 12) := box14299_5_gram6_run0Rows.map Grid.ofRows
private theorem box14299_5_gram6_run0_eq : (box14299_5_gram4_right.bind (run row14299Orientation.signs 20 0xa052a581a841a831a231a830a394a194a09451845084819391439043403198408430431080434031)) = box14299_5_gram6_run0 := by decide +kernel

private theorem box14299_5_gram6_run : box14299_5_gram4_right.bind (run row14299Orientation.signs 20 0xa052a581a841a831a231a830a394a194a09451845084819391439043403198408430431080434031) = box14299_5_gram6_run0 :=
  box14299_5_gram6_run0_eq

def box14299_5_gram6 : Tree 12 := .close 20 0xa052a581a841a831a231a830a394a194a09451845084819391439043403198408430431080434031
private theorem box14299_5_gram6_checked : box14299_5_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_5_gram6_run (by decide +kernel)

def box14299_5_gram4 : Tree 12 := .split 4 0x431087b340314310 3 4 (91797686658180) box14299_5_gram5 box14299_5_gram6
private theorem box14299_5_gram4_checked : box14299_5_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_5_gram4_run box14299_5_gram4_left_eq box14299_5_gram4_right_eq box14299_5_gram5_checked box14299_5_gram6_checked

def box14299_5_gram0 : Tree 12 := .split 13 0x403121304310321040312130321043a121303210a194a0932130 3 11 (-93827184948784) box14299_5_gram1 box14299_5_gram4
private theorem box14299_5_gram0_checked : box14299_5_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_5_start = true :=
  Tree.checkToFrom_split_eq box14299_5_gram0_run box14299_5_gram0_left_eq box14299_5_gram0_right_eq box14299_5_gram1_checked box14299_5_gram4_checked

def box14299_5 : CoherenceTree 12 := .box box14299_5_gram0

theorem box14299_5_checked : box14299_5.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box14299_5_gram0)
    box14299_5_start_eq box14299_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
