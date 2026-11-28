module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box28252_3_start : Option (Grid 12) := box28252_3_startRows.map Grid.ofRows
private theorem box28252_3_start_eq : (some (angleStart row28252Pattern row28252Cuts (207112806300908, 207482242207841))) = box28252_3_start := by decide +kernel

private def box28252_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_3_start.bind (run row28252Orientation.signs 30 0xa1b5b7a5ba84a384a2747653a480428075637653a09182902180a09895b6a6b5b7849784718486b365b36193b483b183814390438043953182302130))).map Grid.toRows)
private def box28252_3_gram0_run0 : Option (Grid 12) := box28252_3_gram0_run0Rows.map Grid.ofRows
private theorem box28252_3_gram0_run0_eq : (box28252_3_start.bind (run row28252Orientation.signs 30 0xa1b5b7a5ba84a384a2747653a480428075637653a09182902180a09895b6a6b5b7849784718486b365b36193b483b183814390438043953182302130)) = box28252_3_gram0_run0 := by decide +kernel

private theorem box28252_3_gram0_run : box28252_3_start.bind (run row28252Orientation.signs 30 0xa1b5b7a5ba84a384a2747653a480428075637653a09182902180a09895b6a6b5b7849784718486b365b36193b483b183814390438043953182302130) = box28252_3_gram0_run0 :=
  box28252_3_gram0_run0_eq

private def box28252_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_3_gram0_run0 0 0 0 5 (165497237280354) false).map Grid.toRows)
private def box28252_3_gram0_left : Option (Grid 12) := box28252_3_gram0_leftRows.map Grid.ofRows
private theorem box28252_3_gram0_left_eq : splitChild? row28252Orientation.signs box28252_3_gram0_run0 0 0 0 5 (165497237280354) false = box28252_3_gram0_left := by decide +kernel

private def box28252_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_3_gram0_run0 0 0 0 5 (165497237280354) true).map Grid.toRows)
private def box28252_3_gram0_right : Option (Grid 12) := box28252_3_gram0_rightRows.map Grid.ofRows
private theorem box28252_3_gram0_right_eq : splitChild? row28252Orientation.signs box28252_3_gram0_run0 0 0 0 5 (165497237280354) true = box28252_3_gram0_right := by decide +kernel

private theorem box28252_3_gram1_run : box28252_3_gram0_left.bind (run row28252Orientation.signs 0 0x0) = box28252_3_gram0_left :=
  run_from_zero row28252Orientation.signs 0 box28252_3_gram0_left

private def box28252_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_3_gram0_left 0 0 6 10 (-1404830233873) false).map Grid.toRows)
private def box28252_3_gram1_left : Option (Grid 12) := box28252_3_gram1_leftRows.map Grid.ofRows
private theorem box28252_3_gram1_left_eq : splitChild? row28252Orientation.signs box28252_3_gram0_left 0 0 6 10 (-1404830233873) false = box28252_3_gram1_left := by decide +kernel

private def box28252_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_3_gram0_left 0 0 6 10 (-1404830233873) true).map Grid.toRows)
private def box28252_3_gram1_right : Option (Grid 12) := box28252_3_gram1_rightRows.map Grid.ofRows
private theorem box28252_3_gram1_right_eq : splitChild? row28252Orientation.signs box28252_3_gram0_left 0 0 6 10 (-1404830233873) true = box28252_3_gram1_right := by decide +kernel

private def box28252_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_3_gram1_left.bind (run row28252Orientation.signs 5 0x52616198864364a961a9))).map Grid.toRows)
private def box28252_3_gram2_run0 : Option (Grid 12) := box28252_3_gram2_run0Rows.map Grid.ofRows
private theorem box28252_3_gram2_run0_eq : (box28252_3_gram1_left.bind (run row28252Orientation.signs 5 0x52616198864364a961a9)) = box28252_3_gram2_run0 := by decide +kernel

private theorem box28252_3_gram2_run : box28252_3_gram1_left.bind (run row28252Orientation.signs 5 0x52616198864364a961a9) = box28252_3_gram2_run0 :=
  box28252_3_gram2_run0_eq

private def box28252_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_3_gram2_run0 0 0 2 5 (-49868089522867) false).map Grid.toRows)
private def box28252_3_gram2_left : Option (Grid 12) := box28252_3_gram2_leftRows.map Grid.ofRows
private theorem box28252_3_gram2_left_eq : splitChild? row28252Orientation.signs box28252_3_gram2_run0 0 0 2 5 (-49868089522867) false = box28252_3_gram2_left := by decide +kernel

private def box28252_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_3_gram2_run0 0 0 2 5 (-49868089522867) true).map Grid.toRows)
private def box28252_3_gram2_right : Option (Grid 12) := box28252_3_gram2_rightRows.map Grid.ofRows
private theorem box28252_3_gram2_right_eq : splitChild? row28252Orientation.signs box28252_3_gram2_run0 0 0 2 5 (-49868089522867) true = box28252_3_gram2_right := by decide +kernel

private def box28252_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_3_gram2_left.bind (run row28252Orientation.signs 26 0x81a7a1b5718487a1ba818741714070a8b198a1b5b973a091ba81b7a8a1b5a174ba818741b1987194b97397407140706260535021))).map Grid.toRows)
private def box28252_3_gram3_run0 : Option (Grid 12) := box28252_3_gram3_run0Rows.map Grid.ofRows
private theorem box28252_3_gram3_run0_eq : (box28252_3_gram2_left.bind (run row28252Orientation.signs 26 0x81a7a1b5718487a1ba818741714070a8b198a1b5b973a091ba81b7a8a1b5a174ba818741b1987194b97397407140706260535021)) = box28252_3_gram3_run0 := by decide +kernel

private theorem box28252_3_gram3_run : box28252_3_gram2_left.bind (run row28252Orientation.signs 26 0x81a7a1b5718487a1ba818741714070a8b198a1b5b973a091ba81b7a8a1b5a174ba818741b1987194b97397407140706260535021) = box28252_3_gram3_run0 :=
  box28252_3_gram3_run0_eq

def box28252_3_gram3 : Tree 12 := .close 26 0x81a7a1b5718487a1ba818741714070a8b198a1b5b973a091ba81b7a8a1b5a174ba818741b1987194b97397407140706260535021
private theorem box28252_3_gram3_checked : box28252_3_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box28252_3_gram3_run (by decide +kernel)

private def box28252_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_3_gram2_right.bind (run row28252Orientation.signs 19 0x321021a53265a165a274a174a672716261527642649152616521a28042802180823032656152))).map Grid.toRows)
private def box28252_3_gram4_run0 : Option (Grid 12) := box28252_3_gram4_run0Rows.map Grid.ofRows
private theorem box28252_3_gram4_run0_eq : (box28252_3_gram2_right.bind (run row28252Orientation.signs 19 0x321021a53265a165a274a174a672716261527642649152616521a28042802180823032656152)) = box28252_3_gram4_run0 := by decide +kernel

private theorem box28252_3_gram4_run : box28252_3_gram2_right.bind (run row28252Orientation.signs 19 0x321021a53265a165a274a174a672716261527642649152616521a28042802180823032656152) = box28252_3_gram4_run0 :=
  box28252_3_gram4_run0_eq

def box28252_3_gram4 : Tree 12 := .close 19 0x321021a53265a165a274a174a672716261527642649152616521a28042802180823032656152
private theorem box28252_3_gram4_checked : box28252_3_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_3_gram4_run (by decide +kernel)

def box28252_3_gram2 : Tree 12 := .split 5 0x52616198864364a961a9 2 5 (-49868089522867) box28252_3_gram3 box28252_3_gram4
private theorem box28252_3_gram2_checked : box28252_3_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_3_gram2_run box28252_3_gram2_left_eq box28252_3_gram2_right_eq box28252_3_gram3_checked box28252_3_gram4_checked

private def box28252_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_3_gram1_right.bind (run row28252Orientation.signs 26 0x8074706287a1605161a9a1b57184a6b387a1a981a6518741a38061a9b198a1b571a4ba63a081b980b0a8b198a1b5b9a5a365ba63))).map Grid.toRows)
private def box28252_3_gram5_run0 : Option (Grid 12) := box28252_3_gram5_run0Rows.map Grid.ofRows
private theorem box28252_3_gram5_run0_eq : (box28252_3_gram1_right.bind (run row28252Orientation.signs 26 0x8074706287a1605161a9a1b57184a6b387a1a981a6518741a38061a9b198a1b571a4ba63a081b980b0a8b198a1b5b9a5a365ba63)) = box28252_3_gram5_run0 := by decide +kernel

private theorem box28252_3_gram5_run : box28252_3_gram1_right.bind (run row28252Orientation.signs 26 0x8074706287a1605161a9a1b57184a6b387a1a981a6518741a38061a9b198a1b571a4ba63a081b980b0a8b198a1b5b9a5a365ba63) = box28252_3_gram5_run0 :=
  box28252_3_gram5_run0_eq

def box28252_3_gram5 : Tree 12 := .close 26 0x8074706287a1605161a9a1b57184a6b387a1a981a6518741a38061a9b198a1b571a4ba63a081b980b0a8b198a1b5b9a5a365ba63
private theorem box28252_3_gram5_checked : box28252_3_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_3_gram5_run (by decide +kernel)

def box28252_3_gram1 : Tree 12 := .split 0 0x0 6 10 (-1404830233873) box28252_3_gram2 box28252_3_gram5
private theorem box28252_3_gram1_checked : box28252_3_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_3_gram1_run box28252_3_gram1_left_eq box28252_3_gram1_right_eq box28252_3_gram2_checked box28252_3_gram5_checked

private def box28252_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_3_gram0_right.bind (run row28252Orientation.signs 2 0xa9509510))).map Grid.toRows)
private def box28252_3_gram6_run0 : Option (Grid 12) := box28252_3_gram6_run0Rows.map Grid.ofRows
private theorem box28252_3_gram6_run0_eq : (box28252_3_gram0_right.bind (run row28252Orientation.signs 2 0xa9509510)) = box28252_3_gram6_run0 := by decide +kernel

private theorem box28252_3_gram6_run : box28252_3_gram0_right.bind (run row28252Orientation.signs 2 0xa9509510) = box28252_3_gram6_run0 :=
  box28252_3_gram6_run0_eq

def box28252_3_gram6 : Tree 12 := .close 2 0xa9509510
private theorem box28252_3_gram6_checked : box28252_3_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_3_gram6_run (by decide +kernel)

def box28252_3_gram0 : Tree 12 := .split 30 0xa1b5b7a5ba84a384a2747653a480428075637653a09182902180a09895b6a6b5b7849784718486b365b36193b483b183814390438043953182302130 0 5 (165497237280354) box28252_3_gram1 box28252_3_gram6
private theorem box28252_3_gram0_checked : box28252_3_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_3_start = true :=
  Tree.checkToFrom_split_eq box28252_3_gram0_run box28252_3_gram0_left_eq box28252_3_gram0_right_eq box28252_3_gram1_checked box28252_3_gram6_checked

def box28252_3 : CoherenceTree 12 := .box box28252_3_gram0

theorem box28252_3_checked : box28252_3.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box28252_3_gram0)
    box28252_3_start_eq box28252_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
