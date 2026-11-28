module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram366_run : box27686_19_gram365_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram365_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram365_left

private def box27686_19_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram365_left 0 0 3 7 (-18512424242896) false).map Grid.toRows)
private def box27686_19_gram366_left : Option (Grid 12) := box27686_19_gram366_leftRows.map Grid.ofRows
private theorem box27686_19_gram366_left_eq : splitChild? row27686Orientation.signs box27686_19_gram365_left 0 0 3 7 (-18512424242896) false = box27686_19_gram366_left := by decide +kernel

private def box27686_19_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram365_left 0 0 3 7 (-18512424242896) true).map Grid.toRows)
private def box27686_19_gram366_right : Option (Grid 12) := box27686_19_gram366_rightRows.map Grid.ofRows
private theorem box27686_19_gram366_right_eq : splitChild? row27686Orientation.signs box27686_19_gram365_left 0 0 3 7 (-18512424242896) true = box27686_19_gram366_right := by decide +kernel

private def box27686_19_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram366_left.bind (run row27686Orientation.signs 2 0x97419143))).map Grid.toRows)
private def box27686_19_gram367_run0 : Option (Grid 12) := box27686_19_gram367_run0Rows.map Grid.ofRows
private theorem box27686_19_gram367_run0_eq : (box27686_19_gram366_left.bind (run row27686Orientation.signs 2 0x97419143)) = box27686_19_gram367_run0 := by decide +kernel

private theorem box27686_19_gram367_run : box27686_19_gram366_left.bind (run row27686Orientation.signs 2 0x97419143) = box27686_19_gram367_run0 :=
  box27686_19_gram367_run0_eq

private def box27686_19_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram367_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram367_left : Option (Grid 12) := box27686_19_gram367_leftRows.map Grid.ofRows
private theorem box27686_19_gram367_left_eq : splitChild? row27686Orientation.signs box27686_19_gram367_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram367_left := by decide +kernel

private def box27686_19_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram367_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram367_right : Option (Grid 12) := box27686_19_gram367_rightRows.map Grid.ofRows
private theorem box27686_19_gram367_right_eq : splitChild? row27686Orientation.signs box27686_19_gram367_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram367_right := by decide +kernel

private def box27686_19_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram367_left.bind (run row27686Orientation.signs 13 0xa9409740809198714031974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram368_run0 : Option (Grid 12) := box27686_19_gram368_run0Rows.map Grid.ofRows
private theorem box27686_19_gram368_run0_eq : (box27686_19_gram367_left.bind (run row27686Orientation.signs 13 0xa9409740809198714031974087a3a0739143a471a37143717031)) = box27686_19_gram368_run0 := by decide +kernel

private theorem box27686_19_gram368_run : box27686_19_gram367_left.bind (run row27686Orientation.signs 13 0xa9409740809198714031974087a3a0739143a471a37143717031) = box27686_19_gram368_run0 :=
  box27686_19_gram368_run0_eq

private def box27686_19_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram368_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram368_left : Option (Grid 12) := box27686_19_gram368_leftRows.map Grid.ofRows
private theorem box27686_19_gram368_left_eq : splitChild? row27686Orientation.signs box27686_19_gram368_run0 0 0 1 10 (127148088925996) false = box27686_19_gram368_left := by decide +kernel

private def box27686_19_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram368_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram368_right : Option (Grid 12) := box27686_19_gram368_rightRows.map Grid.ofRows
private theorem box27686_19_gram368_right_eq : splitChild? row27686Orientation.signs box27686_19_gram368_run0 0 0 1 10 (127148088925996) true = box27686_19_gram368_right := by decide +kernel

private def box27686_19_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram368_left.bind (run row27686Orientation.signs 8 0xa094a08480a38493a983a471a371a041))).map Grid.toRows)
private def box27686_19_gram369_run0 : Option (Grid 12) := box27686_19_gram369_run0Rows.map Grid.ofRows
private theorem box27686_19_gram369_run0_eq : (box27686_19_gram368_left.bind (run row27686Orientation.signs 8 0xa094a08480a38493a983a471a371a041)) = box27686_19_gram369_run0 := by decide +kernel

private theorem box27686_19_gram369_run : box27686_19_gram368_left.bind (run row27686Orientation.signs 8 0xa094a08480a38493a983a471a371a041) = box27686_19_gram369_run0 :=
  box27686_19_gram369_run0_eq

def box27686_19_gram369 : Tree 12 := .close 8 0xa094a08480a38493a983a471a371a041
private theorem box27686_19_gram369_checked : box27686_19_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram368_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram369_run (by decide +kernel)

private def box27686_19_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram368_right.bind (run row27686Orientation.signs 10 0x73a88793a341a49090a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_19_gram370_run0 : Option (Grid 12) := box27686_19_gram370_run0Rows.map Grid.ofRows
private theorem box27686_19_gram370_run0_eq : (box27686_19_gram368_right.bind (run row27686Orientation.signs 10 0x73a88793a341a49090a3a983a471a371a341a041)) = box27686_19_gram370_run0 := by decide +kernel

private theorem box27686_19_gram370_run : box27686_19_gram368_right.bind (run row27686Orientation.signs 10 0x73a88793a341a49090a3a983a471a371a341a041) = box27686_19_gram370_run0 :=
  box27686_19_gram370_run0_eq

def box27686_19_gram370 : Tree 12 := .close 10 0x73a88793a341a49090a3a983a471a371a341a041
private theorem box27686_19_gram370_checked : box27686_19_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram370_run (by decide +kernel)

def box27686_19_gram368 : Tree 12 := .split 13 0xa9409740809198714031974087a3a0739143a471a37143717031 1 10 (127148088925996) box27686_19_gram369 box27686_19_gram370
private theorem box27686_19_gram368_checked : box27686_19_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram368_run box27686_19_gram368_left_eq box27686_19_gram368_right_eq box27686_19_gram369_checked box27686_19_gram370_checked

private def box27686_19_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram367_right.bind (run row27686Orientation.signs 20 0xb783b39898735031974087939871537140313270974087a375a39143a072a471a371437197317031))).map Grid.toRows)
private def box27686_19_gram371_run0 : Option (Grid 12) := box27686_19_gram371_run0Rows.map Grid.ofRows
private theorem box27686_19_gram371_run0_eq : (box27686_19_gram367_right.bind (run row27686Orientation.signs 20 0xb783b39898735031974087939871537140313270974087a375a39143a072a471a371437197317031)) = box27686_19_gram371_run0 := by decide +kernel

private theorem box27686_19_gram371_run : box27686_19_gram367_right.bind (run row27686Orientation.signs 20 0xb783b39898735031974087939871537140313270974087a375a39143a072a471a371437197317031) = box27686_19_gram371_run0 :=
  box27686_19_gram371_run0_eq

private def box27686_19_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram371_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram371_left : Option (Grid 12) := box27686_19_gram371_leftRows.map Grid.ofRows
private theorem box27686_19_gram371_left_eq : splitChild? row27686Orientation.signs box27686_19_gram371_run0 0 0 1 10 (127148088925996) false = box27686_19_gram371_left := by decide +kernel

private def box27686_19_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram371_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram371_right : Option (Grid 12) := box27686_19_gram371_rightRows.map Grid.ofRows
private theorem box27686_19_gram371_right_eq : splitChild? row27686Orientation.signs box27686_19_gram371_run0 0 0 1 10 (127148088925996) true = box27686_19_gram371_right := by decide +kernel

private def box27686_19_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram371_left.bind (run row27686Orientation.signs 32 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794a094a084917498a397a387a380a3b193a9839873b573a27352738173807360525371a341a041a940b39884a7b79487a384939873527387a175a1a471a371a041))).map Grid.toRows)
private def box27686_19_gram372_run0 : Option (Grid 12) := box27686_19_gram372_run0Rows.map Grid.ofRows
private theorem box27686_19_gram372_run0_eq : (box27686_19_gram371_left.bind (run row27686Orientation.signs 32 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794a094a084917498a397a387a380a3b193a9839873b573a27352738173807360525371a341a041a940b39884a7b79487a384939873527387a175a1a471a371a041)) = box27686_19_gram372_run0 := by decide +kernel

private def box27686_19_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram372_run0.bind (run row27686Orientation.signs 17 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794))).map Grid.toRows)
private def box27686_19_gram372_run32 : Option (Grid 12) := box27686_19_gram372_run32Rows.map Grid.ofRows
private theorem box27686_19_gram372_run32_eq : (box27686_19_gram372_run0.bind (run row27686Orientation.signs 17 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794)) = box27686_19_gram372_run32 := by decide +kernel

private theorem box27686_19_gram372_run : box27686_19_gram371_left.bind (run row27686Orientation.signs 49 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794a094a084917498a397a387a380a3b193a9839873b573a27352738173807360525371a341a041a940b39884a7b79487a384939873527387a175a1a471a371a041) = box27686_19_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794a094a084917498a397a387a380a3b193a9839873b573a27352738173807360525371a341a041a940b39884a7b79487a384939873527387a175a1a471a371a041 box27686_19_gram372_run0_eq (box27686_19_gram372_run32_eq)

def box27686_19_gram372 : Tree 12 := .close 49 0xb763b753769296726352b781874192a032a0a940632063b8b398b198a38790a4b794a094a084917498a397a387a380a3b193a9839873b573a27352738173807360525371a341a041a940b39884a7b79487a384939873527387a175a1a471a371a041
private theorem box27686_19_gram372_checked : box27686_19_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram372_run (by decide +kernel)

private def box27686_19_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram371_right.bind (run row27686Orientation.signs 32 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b2659873b573a653635260525041503192a0a9406320b398b79497a387a392a390a3a9839873a2735273605254715371a341a041a94087a35273a07375a1a471a371))).map Grid.toRows)
private def box27686_19_gram373_run0 : Option (Grid 12) := box27686_19_gram373_run0Rows.map Grid.ofRows
private theorem box27686_19_gram373_run0_eq : (box27686_19_gram371_right.bind (run row27686Orientation.signs 32 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b2659873b573a653635260525041503192a0a9406320b398b79497a387a392a390a3a9839873a2735273605254715371a341a041a94087a35273a07375a1a471a371)) = box27686_19_gram373_run0 := by decide +kernel

private def box27686_19_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram373_run0.bind (run row27686Orientation.signs 32 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b265))).map Grid.toRows)
private def box27686_19_gram373_run32 : Option (Grid 12) := box27686_19_gram373_run32Rows.map Grid.ofRows
private theorem box27686_19_gram373_run32_eq : (box27686_19_gram373_run0.bind (run row27686Orientation.signs 32 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b265)) = box27686_19_gram373_run32 := by decide +kernel

private def box27686_19_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram373_run32.bind (run row27686Orientation.signs 1 0xa175))).map Grid.toRows)
private def box27686_19_gram373_run64 : Option (Grid 12) := box27686_19_gram373_run64Rows.map Grid.ofRows
private theorem box27686_19_gram373_run64_eq : (box27686_19_gram373_run32.bind (run row27686Orientation.signs 1 0xa175)) = box27686_19_gram373_run64 := by decide +kernel

private theorem box27686_19_gram373_run : box27686_19_gram371_right.bind (run row27686Orientation.signs 65 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b2659873b573a653635260525041503192a0a9406320b398b79497a387a392a390a3a9839873a2735273605254715371a341a041a94087a35273a07375a1a471a371) = box27686_19_gram373_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b2659873b573a653635260525041503192a0a9406320b398b79497a387a392a390a3a9839873a2735273605254715371a341a041a94087a35273a07375a1a471a371 box27686_19_gram373_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b265 box27686_19_gram373_run32_eq (box27686_19_gram373_run64_eq))

def box27686_19_gram373 : Tree 12 := .close 65 0xa17575b3b7a3b573b763763263b9b3a9a9b8b3a8b375b793ba90b375b065b573b792b7a8b265b573b792ba909670b265b065b093b573b79276929610b39861a5b2659873b573a653635260525041503192a0a9406320b398b79497a387a392a390a3a9839873a2735273605254715371a341a041a94087a35273a07375a1a471a371
private theorem box27686_19_gram373_checked : box27686_19_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram373_run (by decide +kernel)

def box27686_19_gram371 : Tree 12 := .split 20 0xb783b39898735031974087939871537140313270974087a375a39143a072a471a371437197317031 1 10 (127148088925996) box27686_19_gram372 box27686_19_gram373
private theorem box27686_19_gram371_checked : box27686_19_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram367_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram371_run box27686_19_gram371_left_eq box27686_19_gram371_right_eq box27686_19_gram372_checked box27686_19_gram373_checked

def box27686_19_gram367 : Tree 12 := .split 2 0x97419143 1 7 (-104195473702613) box27686_19_gram368 box27686_19_gram371
private theorem box27686_19_gram367_checked : box27686_19_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram366_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram367_run box27686_19_gram367_left_eq box27686_19_gram367_right_eq box27686_19_gram368_checked box27686_19_gram371_checked

private theorem box27686_19_gram374_run : box27686_19_gram366_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram366_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram366_right

private def box27686_19_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram366_right 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram374_left : Option (Grid 12) := box27686_19_gram374_leftRows.map Grid.ofRows
private theorem box27686_19_gram374_left_eq : splitChild? row27686Orientation.signs box27686_19_gram366_right 0 0 1 7 (-104195473702613) false = box27686_19_gram374_left := by decide +kernel

private def box27686_19_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram366_right 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram374_right : Option (Grid 12) := box27686_19_gram374_rightRows.map Grid.ofRows
private theorem box27686_19_gram374_right_eq : splitChild? row27686Orientation.signs box27686_19_gram366_right 0 0 1 7 (-104195473702613) true = box27686_19_gram374_right := by decide +kernel

private def box27686_19_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram374_left.bind (run row27686Orientation.signs 23 0xb398879384939873984084938073809198718471843140313270a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram375_run0 : Option (Grid 12) := box27686_19_gram375_run0Rows.map Grid.ofRows
private theorem box27686_19_gram375_run0_eq : (box27686_19_gram374_left.bind (run row27686Orientation.signs 23 0xb398879384939873984084938073809198718471843140313270a940974087a3a0739143a471a371437197417031)) = box27686_19_gram375_run0 := by decide +kernel

private theorem box27686_19_gram375_run : box27686_19_gram374_left.bind (run row27686Orientation.signs 23 0xb398879384939873984084938073809198718471843140313270a940974087a3a0739143a471a371437197417031) = box27686_19_gram375_run0 :=
  box27686_19_gram375_run0_eq

private def box27686_19_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram375_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram375_left : Option (Grid 12) := box27686_19_gram375_leftRows.map Grid.ofRows
private theorem box27686_19_gram375_left_eq : splitChild? row27686Orientation.signs box27686_19_gram375_run0 0 0 1 10 (127148088925996) false = box27686_19_gram375_left := by decide +kernel

private def box27686_19_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram375_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram375_right : Option (Grid 12) := box27686_19_gram375_rightRows.map Grid.ofRows
private theorem box27686_19_gram375_right_eq : splitChild? row27686Orientation.signs box27686_19_gram375_run0 0 0 1 10 (127148088925996) true = box27686_19_gram375_right := by decide +kernel

private def box27686_19_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram375_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041))).map Grid.toRows)
private def box27686_19_gram376_run0 : Option (Grid 12) := box27686_19_gram376_run0Rows.map Grid.ofRows
private theorem box27686_19_gram376_run0_eq : (box27686_19_gram375_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041)) = box27686_19_gram376_run0 := by decide +kernel

private theorem box27686_19_gram376_run : box27686_19_gram375_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041) = box27686_19_gram376_run0 :=
  box27686_19_gram376_run0_eq

def box27686_19_gram376 : Tree 12 := .close 7 0xa094a08480a3a983a471a371a041
private theorem box27686_19_gram376_checked : box27686_19_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram376_run (by decide +kernel)

private def box27686_19_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram375_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a273ba81b781b3a9b198b794917497a3b193a98398735273917381735371a341a490a940917497a387a390a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_19_gram377_run0 : Option (Grid 12) := box27686_19_gram377_run0Rows.map Grid.ofRows
private theorem box27686_19_gram377_run0_eq : (box27686_19_gram375_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a273ba81b781b3a9b198b794917497a3b193a98398735273917381735371a341a490a940917497a387a390a3a98375a1a471a371a041)) = box27686_19_gram377_run0 := by decide +kernel

private theorem box27686_19_gram377_run : box27686_19_gram375_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a273ba81b781b3a9b198b794917497a3b193a98398735273917381735371a341a490a940917497a387a390a3a98375a1a471a371a041) = box27686_19_gram377_run0 :=
  box27686_19_gram377_run0_eq

def box27686_19_gram377 : Tree 12 := .close 31 0x52b6b265b2a3b573a273ba81b781b3a9b198b794917497a3b193a98398735273917381735371a341a490a940917497a387a390a3a98375a1a471a371a041
private theorem box27686_19_gram377_checked : box27686_19_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram377_run (by decide +kernel)

def box27686_19_gram375 : Tree 12 := .split 23 0xb398879384939873984084938073809198718471843140313270a940974087a3a0739143a471a371437197417031 1 10 (127148088925996) box27686_19_gram376 box27686_19_gram377
private theorem box27686_19_gram375_checked : box27686_19_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram375_run box27686_19_gram375_left_eq box27686_19_gram375_right_eq box27686_19_gram376_checked box27686_19_gram377_checked

private def box27686_19_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram374_right.bind (run row27686Orientation.signs 23 0x8793a9409840974084938073847153719741a041983184314031327087a375a39143a072a471a371537143717031))).map Grid.toRows)
private def box27686_19_gram378_run0 : Option (Grid 12) := box27686_19_gram378_run0Rows.map Grid.ofRows
private theorem box27686_19_gram378_run0_eq : (box27686_19_gram374_right.bind (run row27686Orientation.signs 23 0x8793a9409840974084938073847153719741a041983184314031327087a375a39143a072a471a371537143717031)) = box27686_19_gram378_run0 := by decide +kernel

private theorem box27686_19_gram378_run : box27686_19_gram374_right.bind (run row27686Orientation.signs 23 0x8793a9409840974084938073847153719741a041983184314031327087a375a39143a072a471a371537143717031) = box27686_19_gram378_run0 :=
  box27686_19_gram378_run0_eq

private def box27686_19_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram378_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram378_left : Option (Grid 12) := box27686_19_gram378_leftRows.map Grid.ofRows
private theorem box27686_19_gram378_left_eq : splitChild? row27686Orientation.signs box27686_19_gram378_run0 0 0 1 10 (127148088925996) false = box27686_19_gram378_left := by decide +kernel

private def box27686_19_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram378_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram378_right : Option (Grid 12) := box27686_19_gram378_rightRows.map Grid.ofRows
private theorem box27686_19_gram378_right_eq : splitChild? row27686Orientation.signs box27686_19_gram378_run0 0 0 1 10 (127148088925996) true = box27686_19_gram378_right := by decide +kernel

private def box27686_19_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram378_left.bind (run row27686Orientation.signs 32 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a094917498a390a3b193a9839783a2735273817360525371a341a041a490a9409840b39884a7a09487a390a380a38493a983987352738073507387a175a1a471a371a041))).map Grid.toRows)
private def box27686_19_gram379_run0 : Option (Grid 12) := box27686_19_gram379_run0Rows.map Grid.ofRows
private theorem box27686_19_gram379_run0_eq : (box27686_19_gram378_left.bind (run row27686Orientation.signs 32 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a094917498a390a3b193a9839783a2735273817360525371a341a041a490a9409840b39884a7a09487a390a380a38493a983987352738073507387a175a1a471a371a041)) = box27686_19_gram379_run0 := by decide +kernel

private def box27686_19_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram379_run0.bind (run row27686Orientation.signs 19 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a0949174))).map Grid.toRows)
private def box27686_19_gram379_run32 : Option (Grid 12) := box27686_19_gram379_run32Rows.map Grid.ofRows
private theorem box27686_19_gram379_run32_eq : (box27686_19_gram379_run0.bind (run row27686Orientation.signs 19 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a0949174)) = box27686_19_gram379_run32 := by decide +kernel

private theorem box27686_19_gram379_run : box27686_19_gram378_left.bind (run row27686Orientation.signs 51 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a094917498a390a3b193a9839783a2735273817360525371a341a041a490a9409840b39884a7a09487a390a380a38493a983987352738073507387a175a1a471a371a041) = box27686_19_gram379_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a094917498a390a3b193a9839783a2735273817360525371a341a041a490a9409840b39884a7a09487a390a380a38493a983987352738073507387a175a1a471a371a041 box27686_19_gram379_run0_eq (box27686_19_gram379_run32_eq)

def box27686_19_gram379 : Tree 12 := .close 51 0x76b3b763b753b54376929672635254a1b781b48192a032a0632063b8b398b198b794a094917498a390a3b193a9839783a2735273817360525371a341a041a490a9409840b39884a7a09487a390a380a38493a983987352738073507387a175a1a471a371a041
private theorem box27686_19_gram379_checked : box27686_19_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram379_run (by decide +kernel)

private def box27686_19_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram378_right.bind (run row27686Orientation.signs 23 0xb7836320b398b79497a387a3879398735273605254715371a341a041974087a390a3a9835273507375a1a471a371))).map Grid.toRows)
private def box27686_19_gram380_run0 : Option (Grid 12) := box27686_19_gram380_run0Rows.map Grid.ofRows
private theorem box27686_19_gram380_run0_eq : (box27686_19_gram378_right.bind (run row27686Orientation.signs 23 0xb7836320b398b79497a387a3879398735273605254715371a341a041974087a390a3a9835273507375a1a471a371)) = box27686_19_gram380_run0 := by decide +kernel

private theorem box27686_19_gram380_run : box27686_19_gram378_right.bind (run row27686Orientation.signs 23 0xb7836320b398b79497a387a3879398735273605254715371a341a041974087a390a3a9835273507375a1a471a371) = box27686_19_gram380_run0 :=
  box27686_19_gram380_run0_eq

private def box27686_19_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram380_run0 0 0 3 7 (-12565196178403) false).map Grid.toRows)
private def box27686_19_gram380_left : Option (Grid 12) := box27686_19_gram380_leftRows.map Grid.ofRows
private theorem box27686_19_gram380_left_eq : splitChild? row27686Orientation.signs box27686_19_gram380_run0 0 0 3 7 (-12565196178403) false = box27686_19_gram380_left := by decide +kernel

private def box27686_19_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram380_run0 0 0 3 7 (-12565196178403) true).map Grid.toRows)
private def box27686_19_gram380_right : Option (Grid 12) := box27686_19_gram380_rightRows.map Grid.ofRows
private theorem box27686_19_gram380_right_eq : splitChild? row27686Orientation.signs box27686_19_gram380_run0 0 0 3 7 (-12565196178403) true = box27686_19_gram380_right := by decide +kernel

private def box27686_19_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram380_left.bind (run row27686Orientation.signs 32 0xba73b753b352b732b532758185b995b8b598b398b265b794879397839873b573957385735273b792857192a03270a9409740b398b265b79497a387a392a38793a9839873b573a2735273a371537170313270))).map Grid.toRows)
private def box27686_19_gram381_run0 : Option (Grid 12) := box27686_19_gram381_run0Rows.map Grid.ofRows
private theorem box27686_19_gram381_run0_eq : (box27686_19_gram380_left.bind (run row27686Orientation.signs 32 0xba73b753b352b732b532758185b995b8b598b398b265b794879397839873b573957385735273b792857192a03270a9409740b398b265b79497a387a392a38793a9839873b573a2735273a371537170313270)) = box27686_19_gram381_run0 := by decide +kernel

private def box27686_19_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram381_run0.bind (run row27686Orientation.signs 9 0xba73b753b352b732b532758185b995b8b598))).map Grid.toRows)
private def box27686_19_gram381_run32 : Option (Grid 12) := box27686_19_gram381_run32Rows.map Grid.ofRows
private theorem box27686_19_gram381_run32_eq : (box27686_19_gram381_run0.bind (run row27686Orientation.signs 9 0xba73b753b352b732b532758185b995b8b598)) = box27686_19_gram381_run32 := by decide +kernel

private theorem box27686_19_gram381_run : box27686_19_gram380_left.bind (run row27686Orientation.signs 41 0xba73b753b352b732b532758185b995b8b598b398b265b794879397839873b573957385735273b792857192a03270a9409740b398b265b79497a387a392a38793a9839873b573a2735273a371537170313270) = box27686_19_gram381_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xba73b753b352b732b532758185b995b8b598b398b265b794879397839873b573957385735273b792857192a03270a9409740b398b265b79497a387a392a38793a9839873b573a2735273a371537170313270 box27686_19_gram381_run0_eq (box27686_19_gram381_run32_eq)

def box27686_19_gram381 : Tree 12 := .close 41 0xba73b753b352b732b532758185b995b8b598b398b265b794879397839873b573957385735273b792857192a03270a9409740b398b265b79497a387a392a38793a9839873b573a2735273a371537170313270
private theorem box27686_19_gram381_checked : box27686_19_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram380_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram381_run (by decide +kernel)

private def box27686_19_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram380_right.bind (run row27686Orientation.signs 32 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692635295718571862192a03270a9409740b39861a5b265b794917497a387a392a38793a9839873b573a2738273527381732173a073a6536352a371537170313270))).map Grid.toRows)
private def box27686_19_gram382_run0 : Option (Grid 12) := box27686_19_gram382_run0Rows.map Grid.ofRows
private theorem box27686_19_gram382_run0_eq : (box27686_19_gram380_right.bind (run row27686Orientation.signs 32 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692635295718571862192a03270a9409740b39861a5b265b794917497a387a392a38793a9839873b573a2738273527381732173a073a6536352a371537170313270)) = box27686_19_gram382_run0 := by decide +kernel

private def box27686_19_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram382_run0.bind (run row27686Orientation.signs 31 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692))).map Grid.toRows)
private def box27686_19_gram382_run32 : Option (Grid 12) := box27686_19_gram382_run32Rows.map Grid.ofRows
private theorem box27686_19_gram382_run32_eq : (box27686_19_gram382_run0.bind (run row27686Orientation.signs 31 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692)) = box27686_19_gram382_run32 := by decide +kernel

private theorem box27686_19_gram382_run : box27686_19_gram380_right.bind (run row27686Orientation.signs 63 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692635295718571862192a03270a9409740b39861a5b265b794917497a387a392a38793a9839873b573a2738273527381732173a073a6536352a371537170313270) = box27686_19_gram382_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692635295718571862192a03270a9409740b39861a5b265b794917497a387a392a38793a9839873b573a2738273527381732173a073a6536352a371537170313270 box27686_19_gram382_run0_eq (box27686_19_gram382_run32_eq)

def box27686_19_gram382 : Tree 12 := .close 63 0x9265957475b3b7a39673b7637692ba82b3526352ba32b7327632967163b996b895b8b598b398b26592a397839873b57395738573a27382735273b7927692635295718571862192a03270a9409740b39861a5b265b794917497a387a392a38793a9839873b573a2738273527381732173a073a6536352a371537170313270
private theorem box27686_19_gram382_checked : box27686_19_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram380_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram382_run (by decide +kernel)

def box27686_19_gram380 : Tree 12 := .split 23 0xb7836320b398b79497a387a3879398735273605254715371a341a041974087a390a3a9835273507375a1a471a371 3 7 (-12565196178403) box27686_19_gram381 box27686_19_gram382
private theorem box27686_19_gram380_checked : box27686_19_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram380_run box27686_19_gram380_left_eq box27686_19_gram380_right_eq box27686_19_gram381_checked box27686_19_gram382_checked

def box27686_19_gram378 : Tree 12 := .split 23 0x8793a9409840974084938073847153719741a041983184314031327087a375a39143a072a471a371537143717031 1 10 (127148088925996) box27686_19_gram379 box27686_19_gram380
private theorem box27686_19_gram378_checked : box27686_19_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram378_run box27686_19_gram378_left_eq box27686_19_gram378_right_eq box27686_19_gram379_checked box27686_19_gram380_checked

def box27686_19_gram374 : Tree 12 := .split 0 0x0 1 7 (-104195473702613) box27686_19_gram375 box27686_19_gram378
private theorem box27686_19_gram374_checked : box27686_19_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram366_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram374_run box27686_19_gram374_left_eq box27686_19_gram374_right_eq box27686_19_gram375_checked box27686_19_gram378_checked

def box27686_19_gram366 : Tree 12 := .split 0 0x0 3 7 (-18512424242896) box27686_19_gram367 box27686_19_gram374
theorem box27686_19_gram366_checked : box27686_19_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram365_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram366_run box27686_19_gram366_left_eq box27686_19_gram366_right_eq box27686_19_gram367_checked box27686_19_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
