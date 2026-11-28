module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27061_2_start : Option (Grid 12) := box27061_2_startRows.map Grid.ofRows
private theorem box27061_2_start_eq : (some (angleStart row27061Pattern row27061Cuts (204526754952379, 204896190859312))) = box27061_2_start := by decide +kernel

private def box27061_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_start.bind (run row27061Orientation.signs 14 0x5041216092403210a897b165869465a35463a04390438491a0419041))).map Grid.toRows)
private def box27061_2_gram0_run0 : Option (Grid 12) := box27061_2_gram0_run0Rows.map Grid.ofRows
private theorem box27061_2_gram0_run0_eq : (box27061_2_start.bind (run row27061Orientation.signs 14 0x5041216092403210a897b165869465a35463a04390438491a0419041)) = box27061_2_gram0_run0 := by decide +kernel

private theorem box27061_2_gram0_run : box27061_2_start.bind (run row27061Orientation.signs 14 0x5041216092403210a897b165869465a35463a04390438491a0419041) = box27061_2_gram0_run0 :=
  box27061_2_gram0_run0_eq

private def box27061_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram0_run0 0 0 4 11 (-110324860391599) false).map Grid.toRows)
private def box27061_2_gram0_left : Option (Grid 12) := box27061_2_gram0_leftRows.map Grid.ofRows
private theorem box27061_2_gram0_left_eq : splitChild? row27061Orientation.signs box27061_2_gram0_run0 0 0 4 11 (-110324860391599) false = box27061_2_gram0_left := by decide +kernel

private def box27061_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram0_run0 0 0 4 11 (-110324860391599) true).map Grid.toRows)
private def box27061_2_gram0_right : Option (Grid 12) := box27061_2_gram0_rightRows.map Grid.ofRows
private theorem box27061_2_gram0_right_eq : splitChild? row27061Orientation.signs box27061_2_gram0_run0 0 0 4 11 (-110324860391599) true = box27061_2_gram0_right := by decide +kernel

private def box27061_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram0_left.bind (run row27061Orientation.signs 24 0xa287a8b3ba43b89182919261a290213092b632b696b4b894b394b4a38493b1439043b261b3a9b1a993b6b3a4b394ba64))).map Grid.toRows)
private def box27061_2_gram1_run0 : Option (Grid 12) := box27061_2_gram1_run0Rows.map Grid.ofRows
private theorem box27061_2_gram1_run0_eq : (box27061_2_gram0_left.bind (run row27061Orientation.signs 24 0xa287a8b3ba43b89182919261a290213092b632b696b4b894b394b4a38493b1439043b261b3a9b1a993b6b3a4b394ba64)) = box27061_2_gram1_run0 := by decide +kernel

private theorem box27061_2_gram1_run : box27061_2_gram0_left.bind (run row27061Orientation.signs 24 0xa287a8b3ba43b89182919261a290213092b632b696b4b894b394b4a38493b1439043b261b3a9b1a993b6b3a4b394ba64) = box27061_2_gram1_run0 :=
  box27061_2_gram1_run0_eq

def box27061_2_gram1 : Tree 12 := .close 24 0xa287a8b3ba43b89182919261a290213092b632b696b4b894b394b4a38493b1439043b261b3a9b1a993b6b3a4b394ba64
private theorem box27061_2_gram1_checked : box27061_2_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_2_gram1_run (by decide +kernel)

private theorem box27061_2_gram2_run : box27061_2_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_2_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_2_gram0_right

private def box27061_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram0_right 0 0 1 11 (74963556848372) false).map Grid.toRows)
private def box27061_2_gram2_left : Option (Grid 12) := box27061_2_gram2_leftRows.map Grid.ofRows
private theorem box27061_2_gram2_left_eq : splitChild? row27061Orientation.signs box27061_2_gram0_right 0 0 1 11 (74963556848372) false = box27061_2_gram2_left := by decide +kernel

private def box27061_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram0_right 0 0 1 11 (74963556848372) true).map Grid.toRows)
private def box27061_2_gram2_right : Option (Grid 12) := box27061_2_gram2_rightRows.map Grid.ofRows
private theorem box27061_2_gram2_right_eq : splitChild? row27061Orientation.signs box27061_2_gram0_right 0 0 1 11 (74963556848372) true = box27061_2_gram2_right := by decide +kernel

private def box27061_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram2_left.bind (run row27061Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27061_2_gram3_run0 : Option (Grid 12) := box27061_2_gram3_run0Rows.map Grid.ofRows
private theorem box27061_2_gram3_run0_eq : (box27061_2_gram2_left.bind (run row27061Orientation.signs 1 0x96b1)) = box27061_2_gram3_run0 := by decide +kernel

private theorem box27061_2_gram3_run : box27061_2_gram2_left.bind (run row27061Orientation.signs 1 0x96b1) = box27061_2_gram3_run0 :=
  box27061_2_gram3_run0_eq

def box27061_2_gram3 : Tree 12 := .close 1 0x96b1
private theorem box27061_2_gram3_checked : box27061_2_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_2_gram3_run (by decide +kernel)

private def box27061_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram2_right.bind (run row27061Orientation.signs 2 0xb261b051))).map Grid.toRows)
private def box27061_2_gram4_run0 : Option (Grid 12) := box27061_2_gram4_run0Rows.map Grid.ofRows
private theorem box27061_2_gram4_run0_eq : (box27061_2_gram2_right.bind (run row27061Orientation.signs 2 0xb261b051)) = box27061_2_gram4_run0 := by decide +kernel

private theorem box27061_2_gram4_run : box27061_2_gram2_right.bind (run row27061Orientation.signs 2 0xb261b051) = box27061_2_gram4_run0 :=
  box27061_2_gram4_run0_eq

private def box27061_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram4_run0 0 0 4 11 (-63039195157743) false).map Grid.toRows)
private def box27061_2_gram4_left : Option (Grid 12) := box27061_2_gram4_leftRows.map Grid.ofRows
private theorem box27061_2_gram4_left_eq : splitChild? row27061Orientation.signs box27061_2_gram4_run0 0 0 4 11 (-63039195157743) false = box27061_2_gram4_left := by decide +kernel

private def box27061_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram4_run0 0 0 4 11 (-63039195157743) true).map Grid.toRows)
private def box27061_2_gram4_right : Option (Grid 12) := box27061_2_gram4_rightRows.map Grid.ofRows
private theorem box27061_2_gram4_right_eq : splitChild? row27061Orientation.signs box27061_2_gram4_run0 0 0 4 11 (-63039195157743) true = box27061_2_gram4_right := by decide +kernel

private def box27061_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394))).map Grid.toRows)
private def box27061_2_gram5_run0 : Option (Grid 12) := box27061_2_gram5_run0Rows.map Grid.ofRows
private theorem box27061_2_gram5_run0_eq : (box27061_2_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394)) = box27061_2_gram5_run0 := by decide +kernel

private theorem box27061_2_gram5_run : box27061_2_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394) = box27061_2_gram5_run0 :=
  box27061_2_gram5_run0_eq

private def box27061_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram5_run0 0 0 1 11 (103789419539715) false).map Grid.toRows)
private def box27061_2_gram5_left : Option (Grid 12) := box27061_2_gram5_leftRows.map Grid.ofRows
private theorem box27061_2_gram5_left_eq : splitChild? row27061Orientation.signs box27061_2_gram5_run0 0 0 1 11 (103789419539715) false = box27061_2_gram5_left := by decide +kernel

private def box27061_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_2_gram5_run0 0 0 1 11 (103789419539715) true).map Grid.toRows)
private def box27061_2_gram5_right : Option (Grid 12) := box27061_2_gram5_rightRows.map Grid.ofRows
private theorem box27061_2_gram5_right_eq : splitChild? row27061Orientation.signs box27061_2_gram5_run0 0 0 1 11 (103789419539715) true = box27061_2_gram5_right := by decide +kernel

private def box27061_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram5_left.bind (run row27061Orientation.signs 16 0xa287a8b3b89182919261a2902130b8a992b632b690a46394a964ba5396b1b361))).map Grid.toRows)
private def box27061_2_gram6_run0 : Option (Grid 12) := box27061_2_gram6_run0Rows.map Grid.ofRows
private theorem box27061_2_gram6_run0_eq : (box27061_2_gram5_left.bind (run row27061Orientation.signs 16 0xa287a8b3b89182919261a2902130b8a992b632b690a46394a964ba5396b1b361)) = box27061_2_gram6_run0 := by decide +kernel

private theorem box27061_2_gram6_run : box27061_2_gram5_left.bind (run row27061Orientation.signs 16 0xa287a8b3b89182919261a2902130b8a992b632b690a46394a964ba5396b1b361) = box27061_2_gram6_run0 :=
  box27061_2_gram6_run0_eq

def box27061_2_gram6 : Tree 12 := .close 16 0xa287a8b3b89182919261a2902130b8a992b632b690a46394a964ba5396b1b361
private theorem box27061_2_gram6_checked : box27061_2_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_2_gram6_run (by decide +kernel)

private def box27061_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram5_right.bind (run row27061Orientation.signs 32 0x6231632132a0a230213061203210a287326552a3a06265b1826152616031a290216061203210a287b1659281826160312160612090a465b3a89186918291a041603192b6a1b561b5b261))).map Grid.toRows)
private def box27061_2_gram7_run0 : Option (Grid 12) := box27061_2_gram7_run0Rows.map Grid.ofRows
private theorem box27061_2_gram7_run0_eq : (box27061_2_gram5_right.bind (run row27061Orientation.signs 32 0x6231632132a0a230213061203210a287326552a3a06265b1826152616031a290216061203210a287b1659281826160312160612090a465b3a89186918291a041603192b6a1b561b5b261)) = box27061_2_gram7_run0 := by decide +kernel

private def box27061_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram7_run0.bind (run row27061Orientation.signs 5 0x6231632132a0a2302130))).map Grid.toRows)
private def box27061_2_gram7_run32 : Option (Grid 12) := box27061_2_gram7_run32Rows.map Grid.ofRows
private theorem box27061_2_gram7_run32_eq : (box27061_2_gram7_run0.bind (run row27061Orientation.signs 5 0x6231632132a0a2302130)) = box27061_2_gram7_run32 := by decide +kernel

private theorem box27061_2_gram7_run : box27061_2_gram5_right.bind (run row27061Orientation.signs 37 0x6231632132a0a230213061203210a287326552a3a06265b1826152616031a290216061203210a287b1659281826160312160612090a465b3a89186918291a041603192b6a1b561b5b261) = box27061_2_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 5 0x6231632132a0a230213061203210a287326552a3a06265b1826152616031a290216061203210a287b1659281826160312160612090a465b3a89186918291a041603192b6a1b561b5b261 box27061_2_gram7_run0_eq (box27061_2_gram7_run32_eq)

def box27061_2_gram7 : Tree 12 := .close 37 0x6231632132a0a230213061203210a287326552a3a06265b1826152616031a290216061203210a287b1659281826160312160612090a465b3a89186918291a041603192b6a1b561b5b261
private theorem box27061_2_gram7_checked : box27061_2_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_2_gram7_run (by decide +kernel)

def box27061_2_gram5 : Tree 12 := .split 3 0x96b4b3a4b394 1 11 (103789419539715) box27061_2_gram6 box27061_2_gram7
private theorem box27061_2_gram5_checked : box27061_2_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_2_gram5_run box27061_2_gram5_left_eq box27061_2_gram5_right_eq box27061_2_gram6_checked box27061_2_gram7_checked

private def box27061_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_2_gram4_right.bind (run row27061Orientation.signs 25 0x921092b6218696b490b461a490a4a9648691b261b03182a7b496b196a6b496b4b3a4a86381638691a29092b6b49696b4b364))).map Grid.toRows)
private def box27061_2_gram8_run0 : Option (Grid 12) := box27061_2_gram8_run0Rows.map Grid.ofRows
private theorem box27061_2_gram8_run0_eq : (box27061_2_gram4_right.bind (run row27061Orientation.signs 25 0x921092b6218696b490b461a490a4a9648691b261b03182a7b496b196a6b496b4b3a4a86381638691a29092b6b49696b4b364)) = box27061_2_gram8_run0 := by decide +kernel

private theorem box27061_2_gram8_run : box27061_2_gram4_right.bind (run row27061Orientation.signs 25 0x921092b6218696b490b461a490a4a9648691b261b03182a7b496b196a6b496b4b3a4a86381638691a29092b6b49696b4b364) = box27061_2_gram8_run0 :=
  box27061_2_gram8_run0_eq

def box27061_2_gram8 : Tree 12 := .close 25 0x921092b6218696b490b461a490a4a9648691b261b03182a7b496b196a6b496b4b3a4a86381638691a29092b6b49696b4b364
private theorem box27061_2_gram8_checked : box27061_2_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_2_gram8_run (by decide +kernel)

def box27061_2_gram4 : Tree 12 := .split 2 0xb261b051 4 11 (-63039195157743) box27061_2_gram5 box27061_2_gram8
private theorem box27061_2_gram4_checked : box27061_2_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_2_gram4_run box27061_2_gram4_left_eq box27061_2_gram4_right_eq box27061_2_gram5_checked box27061_2_gram8_checked

def box27061_2_gram2 : Tree 12 := .split 0 0x0 1 11 (74963556848372) box27061_2_gram3 box27061_2_gram4
private theorem box27061_2_gram2_checked : box27061_2_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_2_gram2_run box27061_2_gram2_left_eq box27061_2_gram2_right_eq box27061_2_gram3_checked box27061_2_gram4_checked

def box27061_2_gram0 : Tree 12 := .split 14 0x5041216092403210a897b165869465a35463a04390438491a0419041 4 11 (-110324860391599) box27061_2_gram1 box27061_2_gram2
private theorem box27061_2_gram0_checked : box27061_2_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_2_start = true :=
  Tree.checkToFrom_split_eq box27061_2_gram0_run box27061_2_gram0_left_eq box27061_2_gram0_right_eq box27061_2_gram1_checked box27061_2_gram2_checked

def box27061_2 : CoherenceTree 12 := .box box27061_2_gram0

theorem box27061_2_checked : box27061_2.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27061_2_gram0)
    box27061_2_start_eq box27061_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
