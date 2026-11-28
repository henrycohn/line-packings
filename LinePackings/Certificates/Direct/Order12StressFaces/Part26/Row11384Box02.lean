module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11384_2_start : Option (Grid 12) := box11384_2_startRows.map Grid.ofRows
private theorem box11384_2_start_eq : (some (angleStart row11384Pattern row11384Cuts (204526754952379, 204896190859312))) = box11384_2_start := by decide +kernel

private def box11384_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_start.bind (run row11384Orientation.signs 13 0xa37253b8b3984398a2634253984353b8b3984398984343813270))).map Grid.toRows)
private def box11384_2_gram0_run0 : Option (Grid 12) := box11384_2_gram0_run0Rows.map Grid.ofRows
private theorem box11384_2_gram0_run0_eq : (box11384_2_start.bind (run row11384Orientation.signs 13 0xa37253b8b3984398a2634253984353b8b3984398984343813270)) = box11384_2_gram0_run0 := by decide +kernel

private theorem box11384_2_gram0_run : box11384_2_start.bind (run row11384Orientation.signs 13 0xa37253b8b3984398a2634253984353b8b3984398984343813270) = box11384_2_gram0_run0 :=
  box11384_2_gram0_run0_eq

private def box11384_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_2_gram0_run0 0 0 0 5 (110324860391599) false).map Grid.toRows)
private def box11384_2_gram0_left : Option (Grid 12) := box11384_2_gram0_leftRows.map Grid.ofRows
private theorem box11384_2_gram0_left_eq : splitChild? row11384Orientation.signs box11384_2_gram0_run0 0 0 0 5 (110324860391599) false = box11384_2_gram0_left := by decide +kernel

private def box11384_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_2_gram0_run0 0 0 0 5 (110324860391599) true).map Grid.toRows)
private def box11384_2_gram0_right : Option (Grid 12) := box11384_2_gram0_rightRows.map Grid.ofRows
private theorem box11384_2_gram0_right_eq : splitChild? row11384Orientation.signs box11384_2_gram0_run0 0 0 0 5 (110324860391599) true = box11384_2_gram0_right := by decide +kernel

private def box11384_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram0_left.bind (run row11384Orientation.signs 8 0x4031213064b843983276984381437632))).map Grid.toRows)
private def box11384_2_gram1_run0 : Option (Grid 12) := box11384_2_gram1_run0Rows.map Grid.ofRows
private theorem box11384_2_gram1_run0_eq : (box11384_2_gram0_left.bind (run row11384Orientation.signs 8 0x4031213064b843983276984381437632)) = box11384_2_gram1_run0 := by decide +kernel

private theorem box11384_2_gram1_run : box11384_2_gram0_left.bind (run row11384Orientation.signs 8 0x4031213064b843983276984381437632) = box11384_2_gram1_run0 :=
  box11384_2_gram1_run0_eq

private def box11384_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_2_gram1_run0 0 0 3 5 (-122570493108017) false).map Grid.toRows)
private def box11384_2_gram1_left : Option (Grid 12) := box11384_2_gram1_leftRows.map Grid.ofRows
private theorem box11384_2_gram1_left_eq : splitChild? row11384Orientation.signs box11384_2_gram1_run0 0 0 3 5 (-122570493108017) false = box11384_2_gram1_left := by decide +kernel

private def box11384_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_2_gram1_run0 0 0 3 5 (-122570493108017) true).map Grid.toRows)
private def box11384_2_gram1_right : Option (Grid 12) := box11384_2_gram1_rightRows.map Grid.ofRows
private theorem box11384_2_gram1_right_eq : splitChild? row11384Orientation.signs box11384_2_gram1_run0 0 0 3 5 (-122570493108017) true = box11384_2_gram1_right := by decide +kernel

private def box11384_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram1_left.bind (run row11384Orientation.signs 32 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a9327632643232414031213043204210b49892a7a376a276b384b4639843b643924376326432324140312130432064b8b498b398984364526532324140312130432032109254425321539543))).map Grid.toRows)
private def box11384_2_gram2_run0 : Option (Grid 12) := box11384_2_gram2_run0Rows.map Grid.ofRows
private theorem box11384_2_gram2_run0_eq : (box11384_2_gram1_left.bind (run row11384Orientation.signs 32 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a9327632643232414031213043204210b49892a7a376a276b384b4639843b643924376326432324140312130432064b8b498b398984364526532324140312130432032109254425321539543)) = box11384_2_gram2_run0 := by decide +kernel

private def box11384_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram2_run0.bind (run row11384Orientation.signs 25 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a93276326432324140312130))).map Grid.toRows)
private def box11384_2_gram2_run32 : Option (Grid 12) := box11384_2_gram2_run32Rows.map Grid.ofRows
private theorem box11384_2_gram2_run32_eq : (box11384_2_gram2_run0.bind (run row11384Orientation.signs 25 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a93276326432324140312130)) = box11384_2_gram2_run32 := by decide +kernel

private theorem box11384_2_gram2_run : box11384_2_gram1_left.bind (run row11384Orientation.signs 57 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a9327632643232414031213043204210b49892a7a376a276b384b4639843b643924376326432324140312130432064b8b498b398984364526532324140312130432032109254425321539543) = box11384_2_gram2_run32 :=
  run_from_eq row11384Orientation.signs 32 25 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a9327632643232414031213043204210b49892a7a376a276b384b4639843b643924376326432324140312130432064b8b498b398984364526532324140312130432032109254425321539543 box11384_2_gram2_run0_eq (box11384_2_gram2_run32_eq)

def box11384_2_gram2 : Tree 12 := .close 57 0x963232412130432096ba429392639243a9323241403121304320421096ba92a7a276b6439243a9327632643232414031213043204210b49892a7a376a276b384b4639843b643924376326432324140312130432064b8b498b398984364526532324140312130432032109254425321539543
private theorem box11384_2_gram2_checked : box11384_2_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_2_gram2_run (by decide +kernel)

private def box11384_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram1_right.bind (run row11384Orientation.signs 23 0xb031b172213096bab2a63276b2a565b3b193a263a953b6539687a376a276b7857685b385a37565b3958365738753))).map Grid.toRows)
private def box11384_2_gram3_run0 : Option (Grid 12) := box11384_2_gram3_run0Rows.map Grid.ofRows
private theorem box11384_2_gram3_run0_eq : (box11384_2_gram1_right.bind (run row11384Orientation.signs 23 0xb031b172213096bab2a63276b2a565b3b193a263a953b6539687a376a276b7857685b385a37565b3958365738753)) = box11384_2_gram3_run0 := by decide +kernel

private theorem box11384_2_gram3_run : box11384_2_gram1_right.bind (run row11384Orientation.signs 23 0xb031b172213096bab2a63276b2a565b3b193a263a953b6539687a376a276b7857685b385a37565b3958365738753) = box11384_2_gram3_run0 :=
  box11384_2_gram3_run0_eq

private def box11384_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_2_gram3_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11384_2_gram3_left : Option (Grid 12) := box11384_2_gram3_leftRows.map Grid.ofRows
private theorem box11384_2_gram3_left_eq : splitChild? row11384Orientation.signs box11384_2_gram3_run0 0 0 0 5 (63039195157742) false = box11384_2_gram3_left := by decide +kernel

private def box11384_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_2_gram3_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11384_2_gram3_right : Option (Grid 12) := box11384_2_gram3_rightRows.map Grid.ofRows
private theorem box11384_2_gram3_right_eq : splitChild? row11384Orientation.signs box11384_2_gram3_run0 0 0 0 5 (63039195157742) true = box11384_2_gram3_right := by decide +kernel

private def box11384_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram3_left.bind (run row11384Orientation.signs 32 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b23121305310321096ba61b8b3984398b18691869875b3655194956391638163a9536532613221305320321061b8a3768163b1727632613221303210615221505120))).map Grid.toRows)
private def box11384_2_gram4_run0 : Option (Grid 12) := box11384_2_gram4_run0Rows.map Grid.ofRows
private theorem box11384_2_gram4_run0_eq : (box11384_2_gram3_left.bind (run row11384Orientation.signs 32 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b23121305310321096ba61b8b3984398b18691869875b3655194956391638163a9536532613221305320321061b8a3768163b1727632613221303210615221505120)) = box11384_2_gram4_run0 := by decide +kernel

private def box11384_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram4_run0.bind (run row11384Orientation.signs 23 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b231))).map Grid.toRows)
private def box11384_2_gram4_run32 : Option (Grid 12) := box11384_2_gram4_run32Rows.map Grid.ofRows
private theorem box11384_2_gram4_run32_eq : (box11384_2_gram4_run0.bind (run row11384Orientation.signs 23 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b231)) = box11384_2_gram4_run32 := by decide +kernel

private theorem box11384_2_gram4_run : box11384_2_gram3_left.bind (run row11384Orientation.signs 55 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b23121305310321096ba61b8b3984398b18691869875b3655194956391638163a9536532613221305320321061b8a3768163b1727632613221303210615221505120) = box11384_2_gram4_run32 :=
  run_from_eq row11384Orientation.signs 32 23 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b23121305310321096ba61b8b3984398b18691869875b3655194956391638163a9536532613221305320321061b8a3768163b1727632613221303210615221505120 box11384_2_gram4_run0_eq (box11384_2_gram4_run32_eq)

def box11384_2_gram4 : Tree 12 := .close 55 0x6532326163212130321065ba61b8a597819621b59875519491839563b263a9538753b6539653814361526532b23121305310321096ba61b8b3984398b18691869875b3655194956391638163a9536532613221305320321061b8a3768163b1727632613221303210615221505120
private theorem box11384_2_gram4_checked : box11384_2_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11384_2_gram4_run (by decide +kernel)

private def box11384_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram3_right.bind (run row11384Orientation.signs 23 0x631061b88196b18691869843964391438143436160316480645061b88163b65364526571613060b8b08560524250))).map Grid.toRows)
private def box11384_2_gram5_run0 : Option (Grid 12) := box11384_2_gram5_run0Rows.map Grid.ofRows
private theorem box11384_2_gram5_run0_eq : (box11384_2_gram3_right.bind (run row11384Orientation.signs 23 0x631061b88196b18691869843964391438143436160316480645061b88163b65364526571613060b8b08560524250)) = box11384_2_gram5_run0 := by decide +kernel

private theorem box11384_2_gram5_run : box11384_2_gram3_right.bind (run row11384Orientation.signs 23 0x631061b88196b18691869843964391438143436160316480645061b88163b65364526571613060b8b08560524250) = box11384_2_gram5_run0 :=
  box11384_2_gram5_run0_eq

def box11384_2_gram5 : Tree 12 := .close 23 0x631061b88196b18691869843964391438143436160316480645061b88163b65364526571613060b8b08560524250
private theorem box11384_2_gram5_checked : box11384_2_gram5.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11384_2_gram5_run (by decide +kernel)

def box11384_2_gram3 : Tree 12 := .split 23 0xb031b172213096bab2a63276b2a565b3b193a263a953b6539687a376a276b7857685b385a37565b3958365738753 0 5 (63039195157742) box11384_2_gram4 box11384_2_gram5
private theorem box11384_2_gram3_checked : box11384_2_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11384_2_gram3_run box11384_2_gram3_left_eq box11384_2_gram3_right_eq box11384_2_gram4_checked box11384_2_gram5_checked

def box11384_2_gram1 : Tree 12 := .split 8 0x4031213064b843983276984381437632 3 5 (-122570493108017) box11384_2_gram2 box11384_2_gram3
private theorem box11384_2_gram1_checked : box11384_2_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_2_gram1_run box11384_2_gram1_left_eq box11384_2_gram1_right_eq box11384_2_gram2_checked box11384_2_gram3_checked

private def box11384_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_2_gram0_right.bind (run row11384Orientation.signs 13 0x631061b8b1848163b653814360526571613065b3605265805310))).map Grid.toRows)
private def box11384_2_gram6_run0 : Option (Grid 12) := box11384_2_gram6_run0Rows.map Grid.ofRows
private theorem box11384_2_gram6_run0_eq : (box11384_2_gram0_right.bind (run row11384Orientation.signs 13 0x631061b8b1848163b653814360526571613065b3605265805310)) = box11384_2_gram6_run0 := by decide +kernel

private theorem box11384_2_gram6_run : box11384_2_gram0_right.bind (run row11384Orientation.signs 13 0x631061b8b1848163b653814360526571613065b3605265805310) = box11384_2_gram6_run0 :=
  box11384_2_gram6_run0_eq

def box11384_2_gram6 : Tree 12 := .close 13 0x631061b8b1848163b653814360526571613065b3605265805310
private theorem box11384_2_gram6_checked : box11384_2_gram6.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_2_gram6_run (by decide +kernel)

def box11384_2_gram0 : Tree 12 := .split 13 0xa37253b8b3984398a2634253984353b8b3984398984343813270 0 5 (110324860391599) box11384_2_gram1 box11384_2_gram6
private theorem box11384_2_gram0_checked : box11384_2_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_2_start = true :=
  Tree.checkToFrom_split_eq box11384_2_gram0_run box11384_2_gram0_left_eq box11384_2_gram0_right_eq box11384_2_gram1_checked box11384_2_gram6_checked

def box11384_2 : CoherenceTree 12 := .box box11384_2_gram0

theorem box11384_2_checked : box11384_2.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11384_2_gram0)
    box11384_2_start_eq box11384_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
