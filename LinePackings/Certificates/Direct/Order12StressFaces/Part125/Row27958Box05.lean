module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27958_5_start : Option (Grid 12) := box27958_5_startRows.map Grid.ofRows
private theorem box27958_5_start_eq : (some (angleStart row27958Pattern row27958Cuts (207851678114774, 208221114021707))) = box27958_5_start := by decide +kernel

private def box27958_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_5_start.bind (run row27958Orientation.signs 6 0x321095837381857185412150))).map Grid.toRows)
private def box27958_5_gram0_run0 : Option (Grid 12) := box27958_5_gram0_run0Rows.map Grid.ofRows
private theorem box27958_5_gram0_run0_eq : (box27958_5_start.bind (run row27958Orientation.signs 6 0x321095837381857185412150)) = box27958_5_gram0_run0 := by decide +kernel

private theorem box27958_5_gram0_run : box27958_5_start.bind (run row27958Orientation.signs 6 0x321095837381857185412150) = box27958_5_gram0_run0 :=
  box27958_5_gram0_run0_eq

private def box27958_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_5_gram0_run0 0 0 3 7 (104740745525692) false).map Grid.toRows)
private def box27958_5_gram0_left : Option (Grid 12) := box27958_5_gram0_leftRows.map Grid.ofRows
private theorem box27958_5_gram0_left_eq : splitChild? row27958Orientation.signs box27958_5_gram0_run0 0 0 3 7 (104740745525692) false = box27958_5_gram0_left := by decide +kernel

private def box27958_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_5_gram0_run0 0 0 3 7 (104740745525692) true).map Grid.toRows)
private def box27958_5_gram0_right : Option (Grid 12) := box27958_5_gram0_rightRows.map Grid.ofRows
private theorem box27958_5_gram0_right_eq : splitChild? row27958Orientation.signs box27958_5_gram0_run0 0 0 3 7 (104740745525692) true = box27958_5_gram0_right := by decide +kernel

private theorem box27958_5_gram1_run : box27958_5_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_5_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_5_gram0_left

private def box27958_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_5_gram0_left 0 0 3 7 (67182417224227) false).map Grid.toRows)
private def box27958_5_gram1_left : Option (Grid 12) := box27958_5_gram1_leftRows.map Grid.ofRows
private theorem box27958_5_gram1_left_eq : splitChild? row27958Orientation.signs box27958_5_gram0_left 0 0 3 7 (67182417224227) false = box27958_5_gram1_left := by decide +kernel

private def box27958_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_5_gram0_left 0 0 3 7 (67182417224227) true).map Grid.toRows)
private def box27958_5_gram1_right : Option (Grid 12) := box27958_5_gram1_rightRows.map Grid.ofRows
private theorem box27958_5_gram1_right_eq : splitChild? row27958Orientation.signs box27958_5_gram0_left 0 0 3 7 (67182417224227) true = box27958_5_gram1_right := by decide +kernel

private def box27958_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_5_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371))).map Grid.toRows)
private def box27958_5_gram2_run0 : Option (Grid 12) := box27958_5_gram2_run0Rows.map Grid.ofRows
private theorem box27958_5_gram2_run0_eq : (box27958_5_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371)) = box27958_5_gram2_run0 := by decide +kernel

private theorem box27958_5_gram2_run : box27958_5_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371) = box27958_5_gram2_run0 :=
  box27958_5_gram2_run0_eq

def box27958_5_gram2 : Tree 12 := .close 3 0xb783b7535371
private theorem box27958_5_gram2_checked : box27958_5_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_5_gram2_run (by decide +kernel)

private def box27958_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_5_gram1_right.bind (run row27958Orientation.signs 32 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b832a58193a2538571527142512130321032a5a39591758193a2535341213095b832a5a39591759573917391438571437195b894b843759783b9738173b7535371))).map Grid.toRows)
private def box27958_5_gram3_run0 : Option (Grid 12) := box27958_5_gram3_run0Rows.map Grid.ofRows
private theorem box27958_5_gram3_run0_eq : (box27958_5_gram1_right.bind (run row27958Orientation.signs 32 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b832a58193a2538571527142512130321032a5a39591758193a2535341213095b832a5a39591759573917391438571437195b894b843759783b9738173b7535371)) = box27958_5_gram3_run0 := by decide +kernel

private def box27958_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_5_gram3_run0.bind (run row27958Orientation.signs 23 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b8))).map Grid.toRows)
private def box27958_5_gram3_run32 : Option (Grid 12) := box27958_5_gram3_run32Rows.map Grid.ofRows
private theorem box27958_5_gram3_run32_eq : (box27958_5_gram3_run0.bind (run row27958Orientation.signs 23 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b8)) = box27958_5_gram3_run32 := by decide +kernel

private theorem box27958_5_gram3_run : box27958_5_gram1_right.bind (run row27958Orientation.signs 55 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b832a58193a2538571527142512130321032a5a39591758193a2535341213095b832a5a39591759573917391438571437195b894b843759783b9738173b7535371) = box27958_5_gram3_run32 :=
  run_from_eq row27958Orientation.signs 32 23 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b832a58193a2538571527142512130321032a5a39591758193a2535341213095b832a5a39591759573917391438571437195b894b843759783b9738173b7535371 box27958_5_gram3_run0_eq (box27958_5_gram3_run32_eq)

def box27958_5_gram3 : Tree 12 := .close 55 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5a395ba53b253a253a352847152712130321095b832a58193a2538571527142512130321032a5a39591758193a2535341213095b832a5a39591759573917391438571437195b894b843759783b9738173b7535371
private theorem box27958_5_gram3_checked : box27958_5_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27958_5_gram3_run (by decide +kernel)

def box27958_5_gram1 : Tree 12 := .split 0 0x0 3 7 (67182417224227) box27958_5_gram2 box27958_5_gram3
private theorem box27958_5_gram1_checked : box27958_5_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_5_gram1_run box27958_5_gram1_left_eq box27958_5_gram1_right_eq box27958_5_gram2_checked box27958_5_gram3_checked

private def box27958_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_5_gram0_right.bind (run row27958Orientation.signs 32 0xa5939573a543a352437173215321435021303210a2b6a39597839573ba53b253a35252717321532195402130321097835271405173215021213032102173504343713271))).map Grid.toRows)
private def box27958_5_gram4_run0 : Option (Grid 12) := box27958_5_gram4_run0Rows.map Grid.ofRows
private theorem box27958_5_gram4_run0_eq : (box27958_5_gram0_right.bind (run row27958Orientation.signs 32 0xa5939573a543a352437173215321435021303210a2b6a39597839573ba53b253a35252717321532195402130321097835271405173215021213032102173504343713271)) = box27958_5_gram4_run0 := by decide +kernel

private def box27958_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_5_gram4_run0.bind (run row27958Orientation.signs 2 0xa5939573))).map Grid.toRows)
private def box27958_5_gram4_run32 : Option (Grid 12) := box27958_5_gram4_run32Rows.map Grid.ofRows
private theorem box27958_5_gram4_run32_eq : (box27958_5_gram4_run0.bind (run row27958Orientation.signs 2 0xa5939573)) = box27958_5_gram4_run32 := by decide +kernel

private theorem box27958_5_gram4_run : box27958_5_gram0_right.bind (run row27958Orientation.signs 34 0xa5939573a543a352437173215321435021303210a2b6a39597839573ba53b253a35252717321532195402130321097835271405173215021213032102173504343713271) = box27958_5_gram4_run32 :=
  run_from_eq row27958Orientation.signs 32 2 0xa5939573a543a352437173215321435021303210a2b6a39597839573ba53b253a35252717321532195402130321097835271405173215021213032102173504343713271 box27958_5_gram4_run0_eq (box27958_5_gram4_run32_eq)

def box27958_5_gram4 : Tree 12 := .close 34 0xa5939573a543a352437173215321435021303210a2b6a39597839573ba53b253a35252717321532195402130321097835271405173215021213032102173504343713271
private theorem box27958_5_gram4_checked : box27958_5_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_5_gram4_run (by decide +kernel)

def box27958_5_gram0 : Tree 12 := .split 6 0x321095837381857185412150 3 7 (104740745525692) box27958_5_gram1 box27958_5_gram4
private theorem box27958_5_gram0_checked : box27958_5_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_5_start = true :=
  Tree.checkToFrom_split_eq box27958_5_gram0_run box27958_5_gram0_left_eq box27958_5_gram0_right_eq box27958_5_gram1_checked box27958_5_gram4_checked

def box27958_5 : CoherenceTree 12 := .box box27958_5_gram0

theorem box27958_5_checked : box27958_5.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27958_5_gram0)
    box27958_5_start_eq box27958_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
