module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box14299_3_start : Option (Grid 12) := box14299_3_startRows.map Grid.ofRows
private theorem box14299_3_start_eq : (some (angleStart row14299Pattern row14299Cuts (205265626766245, 205635062673177))) = box14299_3_start := by decide +kernel

private def box14299_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_start.bind (run row14299Orientation.signs 12 0x403121304310321043a1403121303210a194a09343a12130))).map Grid.toRows)
private def box14299_3_gram0_run0 : Option (Grid 12) := box14299_3_gram0_run0Rows.map Grid.ofRows
private theorem box14299_3_gram0_run0_eq : (box14299_3_start.bind (run row14299Orientation.signs 12 0x403121304310321043a1403121303210a194a09343a12130)) = box14299_3_gram0_run0 := by decide +kernel

private theorem box14299_3_gram0_run : box14299_3_start.bind (run row14299Orientation.signs 12 0x403121304310321043a1403121303210a194a09343a12130) = box14299_3_gram0_run0 :=
  box14299_3_gram0_run0_eq

private def box14299_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_3_gram0_run0 0 0 3 11 (-92177677921508) false).map Grid.toRows)
private def box14299_3_gram0_left : Option (Grid 12) := box14299_3_gram0_leftRows.map Grid.ofRows
private theorem box14299_3_gram0_left_eq : splitChild? row14299Orientation.signs box14299_3_gram0_run0 0 0 3 11 (-92177677921508) false = box14299_3_gram0_left := by decide +kernel

private def box14299_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_3_gram0_run0 0 0 3 11 (-92177677921508) true).map Grid.toRows)
private def box14299_3_gram0_right : Option (Grid 12) := box14299_3_gram0_rightRows.map Grid.ofRows
private theorem box14299_3_gram0_right_eq : splitChild? row14299Orientation.signs box14299_3_gram0_run0 0 0 3 11 (-92177677921508) true = box14299_3_gram0_right := by decide +kernel

private def box14299_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram0_left.bind (run row14299Orientation.signs 26 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b0734031b3904310b0734031b3904310b093b07340314310))).map Grid.toRows)
private def box14299_3_gram1_run0 : Option (Grid 12) := box14299_3_gram1_run0Rows.map Grid.ofRows
private theorem box14299_3_gram1_run0_eq : (box14299_3_gram0_left.bind (run row14299Orientation.signs 26 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b0734031b3904310b0734031b3904310b093b07340314310)) = box14299_3_gram1_run0 := by decide +kernel

private theorem box14299_3_gram1_run : box14299_3_gram0_left.bind (run row14299Orientation.signs 26 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b0734031b3904310b0734031b3904310b093b07340314310) = box14299_3_gram1_run0 :=
  box14299_3_gram1_run0_eq

private def box14299_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_3_gram1_run0 0 0 3 4 (90169379311674) false).map Grid.toRows)
private def box14299_3_gram1_left : Option (Grid 12) := box14299_3_gram1_leftRows.map Grid.ofRows
private theorem box14299_3_gram1_left_eq : splitChild? row14299Orientation.signs box14299_3_gram1_run0 0 0 3 4 (90169379311674) false = box14299_3_gram1_left := by decide +kernel

private def box14299_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_3_gram1_run0 0 0 3 4 (90169379311674) true).map Grid.toRows)
private def box14299_3_gram1_right : Option (Grid 12) := box14299_3_gram1_rightRows.map Grid.ofRows
private theorem box14299_3_gram1_right_eq : splitChild? row14299Orientation.signs box14299_3_gram1_run0 0 0 3 4 (90169379311674) true = box14299_3_gram1_right := by decide +kernel

private def box14299_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram1_left.bind (run row14299Orientation.signs 20 0x9430431040a990a4a052a23140315084a543508243a184b05394a1945384b0739143403184b0b390))).map Grid.toRows)
private def box14299_3_gram2_run0 : Option (Grid 12) := box14299_3_gram2_run0Rows.map Grid.ofRows
private theorem box14299_3_gram2_run0_eq : (box14299_3_gram1_left.bind (run row14299Orientation.signs 20 0x9430431040a990a4a052a23140315084a543508243a184b05394a1945384b0739143403184b0b390)) = box14299_3_gram2_run0 := by decide +kernel

private theorem box14299_3_gram2_run : box14299_3_gram1_left.bind (run row14299Orientation.signs 20 0x9430431040a990a4a052a23140315084a543508243a184b05394a1945384b0739143403184b0b390) = box14299_3_gram2_run0 :=
  box14299_3_gram2_run0_eq

def box14299_3_gram2 : Tree 12 := .close 20 0x9430431040a990a4a052a23140315084a543508243a184b05394a1945384b0739143403184b0b390
private theorem box14299_3_gram2_checked : box14299_3_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_3_gram2_run (by decide +kernel)

private def box14299_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram1_right.bind (run row14299Orientation.signs 8 0x30b770b3b073b0434031b34043104031))).map Grid.toRows)
private def box14299_3_gram3_run0 : Option (Grid 12) := box14299_3_gram3_run0Rows.map Grid.ofRows
private theorem box14299_3_gram3_run0_eq : (box14299_3_gram1_right.bind (run row14299Orientation.signs 8 0x30b770b3b073b0434031b34043104031)) = box14299_3_gram3_run0 := by decide +kernel

private theorem box14299_3_gram3_run : box14299_3_gram1_right.bind (run row14299Orientation.signs 8 0x30b770b3b073b0434031b34043104031) = box14299_3_gram3_run0 :=
  box14299_3_gram3_run0_eq

def box14299_3_gram3 : Tree 12 := .close 8 0x30b770b3b073b0434031b34043104031
private theorem box14299_3_gram3_checked : box14299_3_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_3_gram3_run (by decide +kernel)

def box14299_3_gram1 : Tree 12 := .split 26 0xb073b390b073b390b073b390b073b390b073b390b073b390b073b390b0734031b3904310b0734031b3904310b093b07340314310 3 4 (90169379311674) box14299_3_gram2 box14299_3_gram3
private theorem box14299_3_gram1_checked : box14299_3_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_3_gram1_run box14299_3_gram1_left_eq box14299_3_gram1_right_eq box14299_3_gram2_checked box14299_3_gram3_checked

private def box14299_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram0_right.bind (run row14299Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box14299_3_gram4_run0 : Option (Grid 12) := box14299_3_gram4_run0Rows.map Grid.ofRows
private theorem box14299_3_gram4_run0_eq : (box14299_3_gram0_right.bind (run row14299Orientation.signs 5 0x43104031431040314310)) = box14299_3_gram4_run0 := by decide +kernel

private theorem box14299_3_gram4_run : box14299_3_gram0_right.bind (run row14299Orientation.signs 5 0x43104031431040314310) = box14299_3_gram4_run0 :=
  box14299_3_gram4_run0_eq

private def box14299_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_3_gram4_run0 0 0 3 4 (90169379311674) false).map Grid.toRows)
private def box14299_3_gram4_left : Option (Grid 12) := box14299_3_gram4_leftRows.map Grid.ofRows
private theorem box14299_3_gram4_left_eq : splitChild? row14299Orientation.signs box14299_3_gram4_run0 0 0 3 4 (90169379311674) false = box14299_3_gram4_left := by decide +kernel

private def box14299_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_3_gram4_run0 0 0 3 4 (90169379311674) true).map Grid.toRows)
private def box14299_3_gram4_right : Option (Grid 12) := box14299_3_gram4_rightRows.map Grid.ofRows
private theorem box14299_3_gram4_right_eq : splitChild? row14299Orientation.signs box14299_3_gram4_run0 0 0 3 4 (90169379311674) true = box14299_3_gram4_right := by decide +kernel

private def box14299_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram4_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781a27172a6a895a781a271a7319840a83072a6a895a09481a3a54343a1a781a23140315398a895a394a1948193a543914343a19840a8305394a194a09491434031))).map Grid.toRows)
private def box14299_3_gram5_run0 : Option (Grid 12) := box14299_3_gram5_run0Rows.map Grid.ofRows
private theorem box14299_3_gram5_run0_eq : (box14299_3_gram4_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781a27172a6a895a781a271a7319840a83072a6a895a09481a3a54343a1a781a23140315398a895a394a1948193a543914343a19840a8305394a194a09491434031)) = box14299_3_gram5_run0 := by decide +kernel

private def box14299_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram5_run0.bind (run row14299Orientation.signs 17 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781))).map Grid.toRows)
private def box14299_3_gram5_run32 : Option (Grid 12) := box14299_3_gram5_run32Rows.map Grid.ofRows
private theorem box14299_3_gram5_run32_eq : (box14299_3_gram5_run0.bind (run row14299Orientation.signs 17 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781)) = box14299_3_gram5_run32 := by decide +kernel

private theorem box14299_3_gram5_run : box14299_3_gram4_left.bind (run row14299Orientation.signs 49 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781a27172a6a895a781a271a7319840a83072a6a895a09481a3a54343a1a781a23140315398a895a394a1948193a543914343a19840a8305394a194a09491434031) = box14299_3_gram5_run32 :=
  run_from_eq row14299Orientation.signs 32 17 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781a27172a6a895a781a271a7319840a83072a6a895a09481a3a54343a1a781a23140315398a895a394a1948193a543914343a19840a8305394a194a09491434031 box14299_3_gram5_run0_eq (box14299_3_gram5_run32_eq)

def box14299_3_gram5 : Tree 12 := .close 49 0xa062a23121303210219772a692856072a781a271827172a687b381a370939783a781a27172a6a895a781a271a7319840a83072a6a895a09481a3a54343a1a781a23140315398a895a394a1948193a543914343a19840a8305394a194a09491434031
private theorem box14299_3_gram5_checked : box14299_3_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_3_gram5_run (by decide +kernel)

private def box14299_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_3_gram4_right.bind (run row14299Orientation.signs 22 0x805282a1a841a831a2312150a830a394a194a094518450848193914390435082403198408430431080434031))).map Grid.toRows)
private def box14299_3_gram6_run0 : Option (Grid 12) := box14299_3_gram6_run0Rows.map Grid.ofRows
private theorem box14299_3_gram6_run0_eq : (box14299_3_gram4_right.bind (run row14299Orientation.signs 22 0x805282a1a841a831a2312150a830a394a194a094518450848193914390435082403198408430431080434031)) = box14299_3_gram6_run0 := by decide +kernel

private theorem box14299_3_gram6_run : box14299_3_gram4_right.bind (run row14299Orientation.signs 22 0x805282a1a841a831a2312150a830a394a194a094518450848193914390435082403198408430431080434031) = box14299_3_gram6_run0 :=
  box14299_3_gram6_run0_eq

def box14299_3_gram6 : Tree 12 := .close 22 0x805282a1a841a831a2312150a830a394a194a094518450848193914390435082403198408430431080434031
private theorem box14299_3_gram6_checked : box14299_3_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_3_gram6_run (by decide +kernel)

def box14299_3_gram4 : Tree 12 := .split 5 0x43104031431040314310 3 4 (90169379311674) box14299_3_gram5 box14299_3_gram6
private theorem box14299_3_gram4_checked : box14299_3_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_3_gram4_run box14299_3_gram4_left_eq box14299_3_gram4_right_eq box14299_3_gram5_checked box14299_3_gram6_checked

def box14299_3_gram0 : Tree 12 := .split 12 0x403121304310321043a1403121303210a194a09343a12130 3 11 (-92177677921508) box14299_3_gram1 box14299_3_gram4
private theorem box14299_3_gram0_checked : box14299_3_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_3_start = true :=
  Tree.checkToFrom_split_eq box14299_3_gram0_run box14299_3_gram0_left_eq box14299_3_gram0_right_eq box14299_3_gram1_checked box14299_3_gram4_checked

def box14299_3 : CoherenceTree 12 := .box box14299_3_gram0

theorem box14299_3_checked : box14299_3.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box14299_3_gram0)
    box14299_3_start_eq box14299_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
