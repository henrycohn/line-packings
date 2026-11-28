module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30308_0_start : Option (Grid 12) := box30308_0_startRows.map Grid.ofRows
private theorem box30308_0_start_eq : (some (angleStart row30308Pattern row30308Cuts (203787883138514, 204157319045446))) = box30308_0_start := by decide +kernel

private def box30308_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_start.bind (run row30308Orientation.signs 4 0xb19491a487536572))).map Grid.toRows)
private def box30308_0_gram0_run0 : Option (Grid 12) := box30308_0_gram0_run0Rows.map Grid.ofRows
private theorem box30308_0_gram0_run0_eq : (box30308_0_start.bind (run row30308Orientation.signs 4 0xb19491a487536572)) = box30308_0_gram0_run0 := by decide +kernel

private theorem box30308_0_gram0_run : box30308_0_start.bind (run row30308Orientation.signs 4 0xb19491a487536572) = box30308_0_gram0_run0 :=
  box30308_0_gram0_run0_eq

private def box30308_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram0_run0 0 0 7 11 (108883598559678) false).map Grid.toRows)
private def box30308_0_gram0_left : Option (Grid 12) := box30308_0_gram0_leftRows.map Grid.ofRows
private theorem box30308_0_gram0_left_eq : splitChild? row30308Orientation.signs box30308_0_gram0_run0 0 0 7 11 (108883598559678) false = box30308_0_gram0_left := by decide +kernel

private def box30308_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram0_run0 0 0 7 11 (108883598559678) true).map Grid.toRows)
private def box30308_0_gram0_right : Option (Grid 12) := box30308_0_gram0_rightRows.map Grid.ofRows
private theorem box30308_0_gram0_right_eq : splitChild? row30308Orientation.signs box30308_0_gram0_run0 0 0 7 11 (108883598559678) true = box30308_0_gram0_right := by decide +kernel

private def box30308_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_0_gram1_run0 : Option (Grid 12) := box30308_0_gram1_run0Rows.map Grid.ofRows
private theorem box30308_0_gram1_run0_eq : (box30308_0_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_0_gram1_run0 := by decide +kernel

private theorem box30308_0_gram1_run : box30308_0_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_0_gram1_run0 :=
  box30308_0_gram1_run0_eq

private def box30308_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram1_run0 0 0 10 11 (111320701832466) false).map Grid.toRows)
private def box30308_0_gram1_left : Option (Grid 12) := box30308_0_gram1_leftRows.map Grid.ofRows
private theorem box30308_0_gram1_left_eq : splitChild? row30308Orientation.signs box30308_0_gram1_run0 0 0 10 11 (111320701832466) false = box30308_0_gram1_left := by decide +kernel

private def box30308_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram1_run0 0 0 10 11 (111320701832466) true).map Grid.toRows)
private def box30308_0_gram1_right : Option (Grid 12) := box30308_0_gram1_rightRows.map Grid.ofRows
private theorem box30308_0_gram1_right_eq : splitChild? row30308Orientation.signs box30308_0_gram1_run0 0 0 10 11 (111320701832466) true = box30308_0_gram1_right := by decide +kernel

private def box30308_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram1_left.bind (run row30308Orientation.signs 32 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473427374b2b472425121ba74b863a864a7a2b4a37454834253874374b2425143ba21bab1a9a4b874b864b8a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8))).map Grid.toRows)
private def box30308_0_gram2_run0 : Option (Grid 12) := box30308_0_gram2_run0Rows.map Grid.ofRows
private theorem box30308_0_gram2_run0_eq : (box30308_0_gram1_left.bind (run row30308Orientation.signs 32 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473427374b2b472425121ba74b863a864a7a2b4a37454834253874374b2425143ba21bab1a9a4b874b864b8a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8)) = box30308_0_gram2_run0 := by decide +kernel

private def box30308_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram2_run0.bind (run row30308Orientation.signs 19 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473))).map Grid.toRows)
private def box30308_0_gram2_run32 : Option (Grid 12) := box30308_0_gram2_run32Rows.map Grid.ofRows
private theorem box30308_0_gram2_run32_eq : (box30308_0_gram2_run0.bind (run row30308Orientation.signs 19 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473)) = box30308_0_gram2_run32 := by decide +kernel

private theorem box30308_0_gram2_run : box30308_0_gram1_left.bind (run row30308Orientation.signs 51 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473427374b2b472425121ba74b863a864a7a2b4a37454834253874374b2425143ba21bab1a9a4b874b864b8a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8) = box30308_0_gram2_run32 :=
  run_from_eq row30308Orientation.signs 32 19 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473427374b2b472425121ba74b863a864a7a2b4a37454834253874374b2425143ba21bab1a9a4b874b864b8a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8 box30308_0_gram2_run0_eq (box30308_0_gram2_run32_eq)

def box30308_0_gram2 : Tree 12 := .close 51 0xb4324251321043ba31ba21baa4b842b7a2b64376b276a2b472b4b1a4ba94b794a374b2745473427374b2b472425121ba74b863a864a7a2b4a37454834253874374b2425143ba21bab1a9a4b874b864b8a3b4b1a4b194548386ba43ba43b9b4a9a3b8b4a8b1a8
private theorem box30308_0_gram2_checked : box30308_0_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30308_0_gram2_run (by decide +kernel)

private def box30308_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box30308_0_gram3_run0 : Option (Grid 12) := box30308_0_gram3_run0Rows.map Grid.ofRows
private theorem box30308_0_gram3_run0_eq : (box30308_0_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6)) = box30308_0_gram3_run0 := by decide +kernel

private theorem box30308_0_gram3_run : box30308_0_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6) = box30308_0_gram3_run0 :=
  box30308_0_gram3_run0_eq

private def box30308_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram3_run0 0 0 7 11 (61246738316794) false).map Grid.toRows)
private def box30308_0_gram3_left : Option (Grid 12) := box30308_0_gram3_leftRows.map Grid.ofRows
private theorem box30308_0_gram3_left_eq : splitChild? row30308Orientation.signs box30308_0_gram3_run0 0 0 7 11 (61246738316794) false = box30308_0_gram3_left := by decide +kernel

private def box30308_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram3_run0 0 0 7 11 (61246738316794) true).map Grid.toRows)
private def box30308_0_gram3_right : Option (Grid 12) := box30308_0_gram3_rightRows.map Grid.ofRows
private theorem box30308_0_gram3_right_eq : splitChild? row30308Orientation.signs box30308_0_gram3_run0 0 0 7 11 (61246738316794) true = box30308_0_gram3_right := by decide +kernel

private def box30308_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram3_left.bind (run row30308Orientation.signs 10 0x31a9a3913270312021a9927696b793b732b7b276))).map Grid.toRows)
private def box30308_0_gram4_run0 : Option (Grid 12) := box30308_0_gram4_run0Rows.map Grid.ofRows
private theorem box30308_0_gram4_run0_eq : (box30308_0_gram3_left.bind (run row30308Orientation.signs 10 0x31a9a3913270312021a9927696b793b732b7b276)) = box30308_0_gram4_run0 := by decide +kernel

private theorem box30308_0_gram4_run : box30308_0_gram3_left.bind (run row30308Orientation.signs 10 0x31a9a3913270312021a9927696b793b732b7b276) = box30308_0_gram4_run0 :=
  box30308_0_gram4_run0_eq

private def box30308_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram4_run0 0 0 10 11 (157739010438956) false).map Grid.toRows)
private def box30308_0_gram4_left : Option (Grid 12) := box30308_0_gram4_leftRows.map Grid.ofRows
private theorem box30308_0_gram4_left_eq : splitChild? row30308Orientation.signs box30308_0_gram4_run0 0 0 10 11 (157739010438956) false = box30308_0_gram4_left := by decide +kernel

private def box30308_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_0_gram4_run0 0 0 10 11 (157739010438956) true).map Grid.toRows)
private def box30308_0_gram4_right : Option (Grid 12) := box30308_0_gram4_rightRows.map Grid.ofRows
private theorem box30308_0_gram4_right_eq : splitChild? row30308Orientation.signs box30308_0_gram4_run0 0 0 10 11 (157739010438956) true = box30308_0_gram4_right := by decide +kernel

private def box30308_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram4_left.bind (run row30308Orientation.signs 10 0x321021b3b17371b231b2213032b7b1a5b3a8b5a6))).map Grid.toRows)
private def box30308_0_gram5_run0 : Option (Grid 12) := box30308_0_gram5_run0Rows.map Grid.ofRows
private theorem box30308_0_gram5_run0_eq : (box30308_0_gram4_left.bind (run row30308Orientation.signs 10 0x321021b3b17371b231b2213032b7b1a5b3a8b5a6)) = box30308_0_gram5_run0 := by decide +kernel

private theorem box30308_0_gram5_run : box30308_0_gram4_left.bind (run row30308Orientation.signs 10 0x321021b3b17371b231b2213032b7b1a5b3a8b5a6) = box30308_0_gram5_run0 :=
  box30308_0_gram5_run0_eq

def box30308_0_gram5 : Tree 12 := .close 10 0x321021b3b17371b231b2213032b7b1a5b3a8b5a6
private theorem box30308_0_gram5_checked : box30308_0_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30308_0_gram5_run (by decide +kernel)

private def box30308_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram4_right.bind (run row30308Orientation.signs 8 0x31b221303120b1a931a921a9a3b7a2b6))).map Grid.toRows)
private def box30308_0_gram6_run0 : Option (Grid 12) := box30308_0_gram6_run0Rows.map Grid.ofRows
private theorem box30308_0_gram6_run0_eq : (box30308_0_gram4_right.bind (run row30308Orientation.signs 8 0x31b221303120b1a931a921a9a3b7a2b6)) = box30308_0_gram6_run0 := by decide +kernel

private theorem box30308_0_gram6_run : box30308_0_gram4_right.bind (run row30308Orientation.signs 8 0x31b221303120b1a931a921a9a3b7a2b6) = box30308_0_gram6_run0 :=
  box30308_0_gram6_run0_eq

def box30308_0_gram6 : Tree 12 := .close 8 0x31b221303120b1a931a921a9a3b7a2b6
private theorem box30308_0_gram6_checked : box30308_0_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30308_0_gram6_run (by decide +kernel)

def box30308_0_gram4 : Tree 12 := .split 10 0x31a9a3913270312021a9927696b793b732b7b276 10 11 (157739010438956) box30308_0_gram5 box30308_0_gram6
private theorem box30308_0_gram4_checked : box30308_0_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30308_0_gram4_run box30308_0_gram4_left_eq box30308_0_gram4_right_eq box30308_0_gram5_checked box30308_0_gram6_checked

private def box30308_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram3_right.bind (run row30308Orientation.signs 22 0xa1626152a291213061a931a921a993b76197927632b5719595b3b593b5739573b3a896b7a3b793b7b5a7ba76))).map Grid.toRows)
private def box30308_0_gram7_run0 : Option (Grid 12) := box30308_0_gram7_run0Rows.map Grid.ofRows
private theorem box30308_0_gram7_run0_eq : (box30308_0_gram3_right.bind (run row30308Orientation.signs 22 0xa1626152a291213061a931a921a993b76197927632b5719595b3b593b5739573b3a896b7a3b793b7b5a7ba76)) = box30308_0_gram7_run0 := by decide +kernel

private theorem box30308_0_gram7_run : box30308_0_gram3_right.bind (run row30308Orientation.signs 22 0xa1626152a291213061a931a921a993b76197927632b5719595b3b593b5739573b3a896b7a3b793b7b5a7ba76) = box30308_0_gram7_run0 :=
  box30308_0_gram7_run0_eq

def box30308_0_gram7 : Tree 12 := .close 22 0xa1626152a291213061a931a921a993b76197927632b5719595b3b593b5739573b3a896b7a3b793b7b5a7ba76
private theorem box30308_0_gram7_checked : box30308_0_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box30308_0_gram7_run (by decide +kernel)

def box30308_0_gram3 : Tree 12 := .split 1 0xa2b6 7 11 (61246738316794) box30308_0_gram4 box30308_0_gram7
private theorem box30308_0_gram3_checked : box30308_0_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_0_gram3_run box30308_0_gram3_left_eq box30308_0_gram3_right_eq box30308_0_gram4_checked box30308_0_gram7_checked

def box30308_0_gram1 : Tree 12 := .split 1 0xb276 10 11 (111320701832466) box30308_0_gram2 box30308_0_gram3
private theorem box30308_0_gram1_checked : box30308_0_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_0_gram1_run box30308_0_gram1_left_eq box30308_0_gram1_right_eq box30308_0_gram2_checked box30308_0_gram3_checked

private def box30308_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_0_gram0_right.bind (run row30308Orientation.signs 3 0xb397b783b397))).map Grid.toRows)
private def box30308_0_gram8_run0 : Option (Grid 12) := box30308_0_gram8_run0Rows.map Grid.ofRows
private theorem box30308_0_gram8_run0_eq : (box30308_0_gram0_right.bind (run row30308Orientation.signs 3 0xb397b783b397)) = box30308_0_gram8_run0 := by decide +kernel

private theorem box30308_0_gram8_run : box30308_0_gram0_right.bind (run row30308Orientation.signs 3 0xb397b783b397) = box30308_0_gram8_run0 :=
  box30308_0_gram8_run0_eq

def box30308_0_gram8 : Tree 12 := .close 3 0xb397b783b397
private theorem box30308_0_gram8_checked : box30308_0_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_0_gram8_run (by decide +kernel)

def box30308_0_gram0 : Tree 12 := .split 4 0xb19491a487536572 7 11 (108883598559678) box30308_0_gram1 box30308_0_gram8
private theorem box30308_0_gram0_checked : box30308_0_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_0_start = true :=
  Tree.checkToFrom_split_eq box30308_0_gram0_run box30308_0_gram0_left_eq box30308_0_gram0_right_eq box30308_0_gram1_checked box30308_0_gram8_checked

def box30308_0 : CoherenceTree 12 := .box box30308_0_gram0

theorem box30308_0_checked : box30308_0.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30308_0_gram0)
    box30308_0_start_eq box30308_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
