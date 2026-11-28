module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27959_0_start : Option (Grid 12) := box27959_0_startRows.map Grid.ofRows
private theorem box27959_0_start_eq : (some (angleStart row27959Pattern row27959Cuts (203787883138514, 205265626766245))) = box27959_0_start := by decide +kernel

private def box27959_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_0_start.bind (run row27959Orientation.signs 13 0x32107398a174a781215097a8a174a78150212150a18485718541))).map Grid.toRows)
private def box27959_0_gram0_run0 : Option (Grid 12) := box27959_0_gram0_run0Rows.map Grid.ofRows
private theorem box27959_0_gram0_run0_eq : (box27959_0_start.bind (run row27959Orientation.signs 13 0x32107398a174a781215097a8a174a78150212150a18485718541)) = box27959_0_gram0_run0 := by decide +kernel

private theorem box27959_0_gram0_run : box27959_0_start.bind (run row27959Orientation.signs 13 0x32107398a174a781215097a8a174a78150212150a18485718541) = box27959_0_gram0_run0 :=
  box27959_0_gram0_run0_eq

private def box27959_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_0_gram0_run0 0 0 3 7 (85920129251650) false).map Grid.toRows)
private def box27959_0_gram0_left : Option (Grid 12) := box27959_0_gram0_leftRows.map Grid.ofRows
private theorem box27959_0_gram0_left_eq : splitChild? row27959Orientation.signs box27959_0_gram0_run0 0 0 3 7 (85920129251650) false = box27959_0_gram0_left := by decide +kernel

private def box27959_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_0_gram0_run0 0 0 3 7 (85920129251650) true).map Grid.toRows)
private def box27959_0_gram0_right : Option (Grid 12) := box27959_0_gram0_rightRows.map Grid.ofRows
private theorem box27959_0_gram0_right_eq : splitChild? row27959Orientation.signs box27959_0_gram0_run0 0 0 3 7 (85920129251650) true = box27959_0_gram0_right := by decide +kernel

private def box27959_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_0_gram0_left.bind (run row27959Orientation.signs 6 0x705453414031437143757031))).map Grid.toRows)
private def box27959_0_gram1_run0 : Option (Grid 12) := box27959_0_gram1_run0Rows.map Grid.ofRows
private theorem box27959_0_gram1_run0_eq : (box27959_0_gram0_left.bind (run row27959Orientation.signs 6 0x705453414031437143757031)) = box27959_0_gram1_run0 := by decide +kernel

private theorem box27959_0_gram1_run : box27959_0_gram0_left.bind (run row27959Orientation.signs 6 0x705453414031437143757031) = box27959_0_gram1_run0 :=
  box27959_0_gram1_run0_eq

private def box27959_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_0_gram1_run0 0 0 3 7 (49765003662780) false).map Grid.toRows)
private def box27959_0_gram1_left : Option (Grid 12) := box27959_0_gram1_leftRows.map Grid.ofRows
private theorem box27959_0_gram1_left_eq : splitChild? row27959Orientation.signs box27959_0_gram1_run0 0 0 3 7 (49765003662780) false = box27959_0_gram1_left := by decide +kernel

private def box27959_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_0_gram1_run0 0 0 3 7 (49765003662780) true).map Grid.toRows)
private def box27959_0_gram1_right : Option (Grid 12) := box27959_0_gram1_rightRows.map Grid.ofRows
private theorem box27959_0_gram1_right_eq : splitChild? row27959Orientation.signs box27959_0_gram1_run0 0 0 3 7 (49765003662780) true = box27959_0_gram1_right := by decide +kernel

private def box27959_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_0_gram1_left.bind (run row27959Orientation.signs 14 0x312021a832b7a2b6b2a6b2738273a25382703270ba748073b7537031))).map Grid.toRows)
private def box27959_0_gram2_run0 : Option (Grid 12) := box27959_0_gram2_run0Rows.map Grid.ofRows
private theorem box27959_0_gram2_run0_eq : (box27959_0_gram1_left.bind (run row27959Orientation.signs 14 0x312021a832b7a2b6b2a6b2738273a25382703270ba748073b7537031)) = box27959_0_gram2_run0 := by decide +kernel

private theorem box27959_0_gram2_run : box27959_0_gram1_left.bind (run row27959Orientation.signs 14 0x312021a832b7a2b6b2a6b2738273a25382703270ba748073b7537031) = box27959_0_gram2_run0 :=
  box27959_0_gram2_run0_eq

def box27959_0_gram2 : Tree 12 := .close 14 0x312021a832b7a2b6b2a6b2738273a25382703270ba748073b7537031
private theorem box27959_0_gram2_checked : box27959_0_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_0_gram2_run (by decide +kernel)

private def box27959_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_0_gram1_right.bind (run row27959Orientation.signs 32 0xb1a5b175ba74a574a193b173a753ba92ba62a352b732a29121909210321021a8a2b692b6b2a696a582a592839573827391732173ba53b753b253a253a35253413270a2b69783ba53b253a3525371437170313270))).map Grid.toRows)
private def box27959_0_gram3_run0 : Option (Grid 12) := box27959_0_gram3_run0Rows.map Grid.ofRows
private theorem box27959_0_gram3_run0_eq : (box27959_0_gram1_right.bind (run row27959Orientation.signs 32 0xb1a5b175ba74a574a193b173a753ba92ba62a352b732a29121909210321021a8a2b692b6b2a696a582a592839573827391732173ba53b753b253a253a35253413270a2b69783ba53b253a3525371437170313270)) = box27959_0_gram3_run0 := by decide +kernel

private def box27959_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_0_gram3_run0.bind (run row27959Orientation.signs 10 0xb1a5b175ba74a574a193b173a753ba92ba62a352))).map Grid.toRows)
private def box27959_0_gram3_run32 : Option (Grid 12) := box27959_0_gram3_run32Rows.map Grid.ofRows
private theorem box27959_0_gram3_run32_eq : (box27959_0_gram3_run0.bind (run row27959Orientation.signs 10 0xb1a5b175ba74a574a193b173a753ba92ba62a352)) = box27959_0_gram3_run32 := by decide +kernel

private theorem box27959_0_gram3_run : box27959_0_gram1_right.bind (run row27959Orientation.signs 42 0xb1a5b175ba74a574a193b173a753ba92ba62a352b732a29121909210321021a8a2b692b6b2a696a582a592839573827391732173ba53b753b253a253a35253413270a2b69783ba53b253a3525371437170313270) = box27959_0_gram3_run32 :=
  run_from_eq row27959Orientation.signs 32 10 0xb1a5b175ba74a574a193b173a753ba92ba62a352b732a29121909210321021a8a2b692b6b2a696a582a592839573827391732173ba53b753b253a253a35253413270a2b69783ba53b253a3525371437170313270 box27959_0_gram3_run0_eq (box27959_0_gram3_run32_eq)

def box27959_0_gram3 : Tree 12 := .close 42 0xb1a5b175ba74a574a193b173a753ba92ba62a352b732a29121909210321021a8a2b692b6b2a696a582a592839573827391732173ba53b753b253a253a35253413270a2b69783ba53b253a3525371437170313270
private theorem box27959_0_gram3_checked : box27959_0_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27959_0_gram3_run (by decide +kernel)

def box27959_0_gram1 : Tree 12 := .split 6 0x705453414031437143757031 3 7 (49765003662780) box27959_0_gram2 box27959_0_gram3
private theorem box27959_0_gram1_checked : box27959_0_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_0_gram1_run box27959_0_gram1_left_eq box27959_0_gram1_right_eq box27959_0_gram2_checked box27959_0_gram3_checked

private def box27959_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_0_gram0_right.bind (run row27959Orientation.signs 29 0x312021a8a2b682a532a5a395a184957382738173ba53b253a352a281537132707398a2b697838273ba53b253a3525371703173989783a3713271))).map Grid.toRows)
private def box27959_0_gram4_run0 : Option (Grid 12) := box27959_0_gram4_run0Rows.map Grid.ofRows
private theorem box27959_0_gram4_run0_eq : (box27959_0_gram0_right.bind (run row27959Orientation.signs 29 0x312021a8a2b682a532a5a395a184957382738173ba53b253a352a281537132707398a2b697838273ba53b253a3525371703173989783a3713271)) = box27959_0_gram4_run0 := by decide +kernel

private theorem box27959_0_gram4_run : box27959_0_gram0_right.bind (run row27959Orientation.signs 29 0x312021a8a2b682a532a5a395a184957382738173ba53b253a352a281537132707398a2b697838273ba53b253a3525371703173989783a3713271) = box27959_0_gram4_run0 :=
  box27959_0_gram4_run0_eq

def box27959_0_gram4 : Tree 12 := .close 29 0x312021a8a2b682a532a5a395a184957382738173ba53b253a352a281537132707398a2b697838273ba53b253a3525371703173989783a3713271
private theorem box27959_0_gram4_checked : box27959_0_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_0_gram4_run (by decide +kernel)

def box27959_0_gram0 : Tree 12 := .split 13 0x32107398a174a781215097a8a174a78150212150a18485718541 3 7 (85920129251650) box27959_0_gram1 box27959_0_gram4
private theorem box27959_0_gram0_checked : box27959_0_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_0_start = true :=
  Tree.checkToFrom_split_eq box27959_0_gram0_run box27959_0_gram0_left_eq box27959_0_gram0_right_eq box27959_0_gram1_checked box27959_0_gram4_checked

def box27959_0 : CoherenceTree 12 := .box box27959_0_gram0

theorem box27959_0_checked : box27959_0.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27959_0_gram0)
    box27959_0_start_eq box27959_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
