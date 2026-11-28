module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11136_5_start : Option (Grid 12) := box11136_5_startRows.map Grid.ofRows
private theorem box11136_5_start_eq : (some (angleStart row11136Pattern row11136Cuts (206743370393976, 207112806300908))) = box11136_5_start := by decide +kernel

private def box11136_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_start.bind (run row11136Orientation.signs 10 0x3210214086b993a895a795b654b6b04240212140))).map Grid.toRows)
private def box11136_5_gram0_run0 : Option (Grid 12) := box11136_5_gram0_run0Rows.map Grid.ofRows
private theorem box11136_5_gram0_run0_eq : (box11136_5_start.bind (run row11136Orientation.signs 10 0x3210214086b993a895a795b654b6b04240212140)) = box11136_5_gram0_run0 := by decide +kernel

private theorem box11136_5_gram0_run : box11136_5_start.bind (run row11136Orientation.signs 10 0x3210214086b993a895a795b654b6b04240212140) = box11136_5_gram0_run0 :=
  box11136_5_gram0_run0_eq

private def box11136_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_5_gram0_run0 0 0 4 7 (-129504713210391) false).map Grid.toRows)
private def box11136_5_gram0_left : Option (Grid 12) := box11136_5_gram0_leftRows.map Grid.ofRows
private theorem box11136_5_gram0_left_eq : splitChild? row11136Orientation.signs box11136_5_gram0_run0 0 0 4 7 (-129504713210391) false = box11136_5_gram0_left := by decide +kernel

private def box11136_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_5_gram0_run0 0 0 4 7 (-129504713210391) true).map Grid.toRows)
private def box11136_5_gram0_right : Option (Grid 12) := box11136_5_gram0_rightRows.map Grid.ofRows
private theorem box11136_5_gram0_right_eq : splitChild? row11136Orientation.signs box11136_5_gram0_run0 0 0 4 7 (-129504713210391) true = box11136_5_gram0_right := by decide +kernel

private theorem box11136_5_gram1_run : box11136_5_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_5_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_5_gram0_left

private def box11136_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_5_gram0_left 0 0 4 7 (-168308759755650) false).map Grid.toRows)
private def box11136_5_gram1_left : Option (Grid 12) := box11136_5_gram1_leftRows.map Grid.ofRows
private theorem box11136_5_gram1_left_eq : splitChild? row11136Orientation.signs box11136_5_gram0_left 0 0 4 7 (-168308759755650) false = box11136_5_gram1_left := by decide +kernel

private def box11136_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_5_gram0_left 0 0 4 7 (-168308759755650) true).map Grid.toRows)
private def box11136_5_gram1_right : Option (Grid 12) := box11136_5_gram1_rightRows.map Grid.ofRows
private theorem box11136_5_gram1_right_eq : splitChild? row11136Orientation.signs box11136_5_gram0_left 0 0 4 7 (-168308759755650) true = box11136_5_gram1_right := by decide +kernel

private def box11136_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram1_left.bind (run row11136Orientation.signs 25 0x10434352534240b1b471b031403153bab398b198a3b7b9a754a7437663948194b37493745374b174917484a3974391434371))).map Grid.toRows)
private def box11136_5_gram2_run0 : Option (Grid 12) := box11136_5_gram2_run0Rows.map Grid.ofRows
private theorem box11136_5_gram2_run0_eq : (box11136_5_gram1_left.bind (run row11136Orientation.signs 25 0x10434352534240b1b471b031403153bab398b198a3b7b9a754a7437663948194b37493745374b174917484a3974391434371)) = box11136_5_gram2_run0 := by decide +kernel

private theorem box11136_5_gram2_run : box11136_5_gram1_left.bind (run row11136Orientation.signs 25 0x10434352534240b1b471b031403153bab398b198a3b7b9a754a7437663948194b37493745374b174917484a3974391434371) = box11136_5_gram2_run0 :=
  box11136_5_gram2_run0_eq

def box11136_5_gram2 : Tree 12 := .close 25 0x10434352534240b1b471b031403153bab398b198a3b7b9a754a7437663948194b37493745374b174917484a3974391434371
private theorem box11136_5_gram2_checked : box11136_5_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_5_gram2_run (by decide +kernel)

private def box11136_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram1_right.bind (run row11136Orientation.signs 32 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b96482a321303210b698a39782b68496b9643254213086a993a8b6985397a2b5b174b964a964b2543254b698b9a795a7b4a754a753a7a697a39753974397a6749764))).map Grid.toRows)
private def box11136_5_gram3_run0 : Option (Grid 12) := box11136_5_gram3_run0Rows.map Grid.ofRows
private theorem box11136_5_gram3_run0_eq : (box11136_5_gram1_right.bind (run row11136Orientation.signs 32 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b96482a321303210b698a39782b68496b9643254213086a993a8b6985397a2b5b174b964a964b2543254b698b9a795a7b4a754a753a7a697a39753974397a6749764)) = box11136_5_gram3_run0 := by decide +kernel

private def box11136_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram3_run0.bind (run row11136Orientation.signs 29 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b964))).map Grid.toRows)
private def box11136_5_gram3_run32 : Option (Grid 12) := box11136_5_gram3_run32Rows.map Grid.ofRows
private theorem box11136_5_gram3_run32_eq : (box11136_5_gram3_run0.bind (run row11136Orientation.signs 29 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b964)) = box11136_5_gram3_run32 := by decide +kernel

private theorem box11136_5_gram3_run : box11136_5_gram1_right.bind (run row11136Orientation.signs 61 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b96482a321303210b698a39782b68496b9643254213086a993a8b6985397a2b5b174b964a964b2543254b698b9a795a7b4a754a753a7a697a39753974397a6749764) = box11136_5_gram3_run32 :=
  run_from_eq row11136Orientation.signs 32 29 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b96482a321303210b698a39782b68496b9643254213086a993a8b6985397a2b5b174b964a964b2543254b698b9a795a7b4a754a753a7a697a39753974397a6749764 box11136_5_gram3_run0_eq (box11136_5_gram3_run32_eq)

def box11136_5_gram3 : Tree 12 := .close 61 0x813282312130321032a882b681b621b6b1868694b18384b2b342b1428142213032a8b69882b684968694b96482a3819384b23210b69882b6b96482a321303210b698a39782b68496b9643254213086a993a8b6985397a2b5b174b964a964b2543254b698b9a795a7b4a754a753a7a697a39753974397a6749764
private theorem box11136_5_gram3_checked : box11136_5_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11136_5_gram3_run (by decide +kernel)

def box11136_5_gram1 : Tree 12 := .split 0 0x0 4 7 (-168308759755650) box11136_5_gram2 box11136_5_gram3
private theorem box11136_5_gram1_checked : box11136_5_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_5_gram1_run box11136_5_gram1_left_eq box11136_5_gram1_right_eq box11136_5_gram2_checked box11136_5_gram3_checked

private def box11136_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram0_right.bind (run row11136Orientation.signs 32 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a674b6a774b6a675b6a765a7a675a67474b6b6a765a7a674a675746565a754a772a4a674))).map Grid.toRows)
private def box11136_5_gram4_run0 : Option (Grid 12) := box11136_5_gram4_run0Rows.map Grid.ofRows
private theorem box11136_5_gram4_run0_eq : (box11136_5_gram0_right.bind (run row11136Orientation.signs 32 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a674b6a774b6a675b6a765a7a675a67474b6b6a765a7a674a675746565a754a772a4a674)) = box11136_5_gram4_run0 := by decide +kernel

private def box11136_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram4_run0.bind (run row11136Orientation.signs 9 0x93a874b6a675a674a964b6a765a774b6a675))).map Grid.toRows)
private def box11136_5_gram4_run32 : Option (Grid 12) := box11136_5_gram4_run32Rows.map Grid.ofRows
private theorem box11136_5_gram4_run32_eq : (box11136_5_gram4_run0.bind (run row11136Orientation.signs 9 0x93a874b6a675a674a964b6a765a774b6a675)) = box11136_5_gram4_run32 := by decide +kernel

private theorem box11136_5_gram4_run : box11136_5_gram0_right.bind (run row11136Orientation.signs 41 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a674b6a774b6a675b6a765a7a675a67474b6b6a765a7a674a675746565a754a772a4a674) = box11136_5_gram4_run32 :=
  run_from_eq row11136Orientation.signs 32 9 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a674b6a774b6a675b6a765a7a675a67474b6b6a765a7a674a675746565a754a772a4a674 box11136_5_gram4_run0_eq (box11136_5_gram4_run32_eq)

private def box11136_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_5_gram4_run32 0 0 4 7 (-99624635845175) false).map Grid.toRows)
private def box11136_5_gram4_left : Option (Grid 12) := box11136_5_gram4_leftRows.map Grid.ofRows
private theorem box11136_5_gram4_left_eq : splitChild? row11136Orientation.signs box11136_5_gram4_run32 0 0 4 7 (-99624635845175) false = box11136_5_gram4_left := by decide +kernel

private def box11136_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_5_gram4_run32 0 0 4 7 (-99624635845175) true).map Grid.toRows)
private def box11136_5_gram4_right : Option (Grid 12) := box11136_5_gram4_rightRows.map Grid.ofRows
private theorem box11136_5_gram4_right_eq : splitChild? row11136Orientation.signs box11136_5_gram4_run32 0 0 4 7 (-99624635845175) true = box11136_5_gram4_right := by decide +kernel

private def box11136_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram4_left.bind (run row11136Orientation.signs 7 0xb476b698b964b698b9a7b4a79764))).map Grid.toRows)
private def box11136_5_gram5_run0 : Option (Grid 12) := box11136_5_gram5_run0Rows.map Grid.ofRows
private theorem box11136_5_gram5_run0_eq : (box11136_5_gram4_left.bind (run row11136Orientation.signs 7 0xb476b698b964b698b9a7b4a79764)) = box11136_5_gram5_run0 := by decide +kernel

private theorem box11136_5_gram5_run : box11136_5_gram4_left.bind (run row11136Orientation.signs 7 0xb476b698b964b698b9a7b4a79764) = box11136_5_gram5_run0 :=
  box11136_5_gram5_run0_eq

def box11136_5_gram5 : Tree 12 := .close 7 0xb476b698b964b698b9a7b4a79764
private theorem box11136_5_gram5_checked : box11136_5_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11136_5_gram5_run (by decide +kernel)

private def box11136_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_5_gram4_right.bind (run row11136Orientation.signs 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264))).map Grid.toRows)
private def box11136_5_gram6_run0 : Option (Grid 12) := box11136_5_gram6_run0Rows.map Grid.ofRows
private theorem box11136_5_gram6_run0_eq : (box11136_5_gram4_right.bind (run row11136Orientation.signs 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264)) = box11136_5_gram6_run0 := by decide +kernel

private theorem box11136_5_gram6_run : box11136_5_gram4_right.bind (run row11136Orientation.signs 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264) = box11136_5_gram6_run0 :=
  box11136_5_gram6_run0_eq

def box11136_5_gram6 : Tree 12 := .close 16 0x321032a993a8a3972196a27661a4a194a974a6749274a1749174a96497647264
private theorem box11136_5_gram6_checked : box11136_5_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11136_5_gram6_run (by decide +kernel)

def box11136_5_gram4 : Tree 12 := .split 41 0x93a874b6a675a674a964b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a675a674b6a765a774b6a674b6a774b6a675b6a765a7a675a67474b6b6a765a7a674a675746565a754a772a4a674 4 7 (-99624635845175) box11136_5_gram5 box11136_5_gram6
private theorem box11136_5_gram4_checked : box11136_5_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_5_gram4_run box11136_5_gram4_left_eq box11136_5_gram4_right_eq box11136_5_gram5_checked box11136_5_gram6_checked

def box11136_5_gram0 : Tree 12 := .split 10 0x3210214086b993a895a795b654b6b04240212140 4 7 (-129504713210391) box11136_5_gram1 box11136_5_gram4
private theorem box11136_5_gram0_checked : box11136_5_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_5_start = true :=
  Tree.checkToFrom_split_eq box11136_5_gram0_run box11136_5_gram0_left_eq box11136_5_gram0_right_eq box11136_5_gram1_checked box11136_5_gram4_checked

def box11136_5 : CoherenceTree 12 := .box box11136_5_gram0

theorem box11136_5_checked : box11136_5.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11136_5_gram0)
    box11136_5_start_eq box11136_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
