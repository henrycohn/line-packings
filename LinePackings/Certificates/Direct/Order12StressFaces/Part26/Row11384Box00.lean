module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11384_0_start : Option (Grid 12) := box11384_0_startRows.map Grid.ofRows
private theorem box11384_0_start_eq : (some (angleStart row11384Pattern row11384Cuts (203787883138514, 204157319045446))) = box11384_0_start := by decide +kernel

private def box11384_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_start.bind (run row11384Orientation.signs 11 0x403153b8b3986183425398438143438153b8b3988143))).map Grid.toRows)
private def box11384_0_gram0_run0 : Option (Grid 12) := box11384_0_gram0_run0Rows.map Grid.ofRows
private theorem box11384_0_gram0_run0_eq : (box11384_0_start.bind (run row11384Orientation.signs 11 0x403153b8b3986183425398438143438153b8b3988143)) = box11384_0_gram0_run0 := by decide +kernel

private theorem box11384_0_gram0_run : box11384_0_start.bind (run row11384Orientation.signs 11 0x403153b8b3986183425398438143438153b8b3988143) = box11384_0_gram0_run0 :=
  box11384_0_gram0_run0_eq

private def box11384_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
private def box11384_0_gram0_left : Option (Grid 12) := box11384_0_gram0_leftRows.map Grid.ofRows
private theorem box11384_0_gram0_left_eq : splitChild? row11384Orientation.signs box11384_0_gram0_run0 0 0 0 5 (108883598559678) false = box11384_0_gram0_left := by decide +kernel

private def box11384_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
private def box11384_0_gram0_right : Option (Grid 12) := box11384_0_gram0_rightRows.map Grid.ofRows
private theorem box11384_0_gram0_right_eq : splitChild? row11384Orientation.signs box11384_0_gram0_run0 0 0 0 5 (108883598559678) true = box11384_0_gram0_right := by decide +kernel

private theorem box11384_0_gram1_run : box11384_0_gram0_left.bind (run row11384Orientation.signs 0 0x0) = box11384_0_gram0_left :=
  run_from_zero row11384Orientation.signs 0 box11384_0_gram0_left

private def box11384_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_0_gram0_left 0 0 3 5 (-122225740198659) false).map Grid.toRows)
private def box11384_0_gram1_left : Option (Grid 12) := box11384_0_gram1_leftRows.map Grid.ofRows
private theorem box11384_0_gram1_left_eq : splitChild? row11384Orientation.signs box11384_0_gram0_left 0 0 3 5 (-122225740198659) false = box11384_0_gram1_left := by decide +kernel

private def box11384_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_0_gram0_left 0 0 3 5 (-122225740198659) true).map Grid.toRows)
private def box11384_0_gram1_right : Option (Grid 12) := box11384_0_gram1_rightRows.map Grid.ofRows
private theorem box11384_0_gram1_right_eq : splitChild? row11384Orientation.signs box11384_0_gram0_left 0 0 3 5 (-122225740198659) true = box11384_0_gram1_right := by decide +kernel

private def box11384_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram1_left.bind (run row11384Orientation.signs 32 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a932763264323241403121304320421064b8b498a29798439243a932324140312130432092a7a376a276924364527632653232414031213043203241403121304320a9b53275925442539543))).map Grid.toRows)
private def box11384_0_gram2_run0 : Option (Grid 12) := box11384_0_gram2_run0Rows.map Grid.ofRows
private theorem box11384_0_gram2_run0_eq : (box11384_0_gram1_left.bind (run row11384Orientation.signs 32 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a932763264323241403121304320421064b8b498a29798439243a932324140312130432092a7a376a276924364527632653232414031213043203241403121304320a9b53275925442539543)) = box11384_0_gram2_run0 := by decide +kernel

private def box11384_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram2_run0.bind (run row11384Orientation.signs 32 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a93276326432324140312130))).map Grid.toRows)
private def box11384_0_gram2_run32 : Option (Grid 12) := box11384_0_gram2_run32Rows.map Grid.ofRows
private theorem box11384_0_gram2_run32_eq : (box11384_0_gram2_run0.bind (run row11384Orientation.signs 32 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a93276326432324140312130)) = box11384_0_gram2_run32 := by decide +kernel

private def box11384_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram2_run32.bind (run row11384Orientation.signs 9 0x938498649364649396326432324121304320))).map Grid.toRows)
private def box11384_0_gram2_run64 : Option (Grid 12) := box11384_0_gram2_run64Rows.map Grid.ofRows
private theorem box11384_0_gram2_run64_eq : (box11384_0_gram2_run32.bind (run row11384Orientation.signs 9 0x938498649364649396326432324121304320)) = box11384_0_gram2_run64 := by decide +kernel

private theorem box11384_0_gram2_run : box11384_0_gram1_left.bind (run row11384Orientation.signs 73 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a932763264323241403121304320421064b8b498a29798439243a932324140312130432092a7a376a276924364527632653232414031213043203241403121304320a9b53275925442539543) = box11384_0_gram2_run64 :=
  run_from_eq row11384Orientation.signs 32 41 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a932763264323241403121304320421064b8b498a29798439243a932324140312130432092a7a376a276924364527632653232414031213043203241403121304320a9b53275925442539543 box11384_0_gram2_run0_eq (run_from_eq row11384Orientation.signs 32 9 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a93276326432324140312130 box11384_0_gram2_run32_eq (box11384_0_gram2_run64_eq))

def box11384_0_gram2 : Tree 12 := .close 73 0x938498649364649396326432324121304320421096ba92a74293b6439243b392a93264323241213043204210b498b39892a7b2a6a376a276b2a564b3b4639843b6439243a372a932763264323241403121304320421064b8b498a29798439243a932324140312130432092a7a376a276924364527632653232414031213043203241403121304320a9b53275925442539543
private theorem box11384_0_gram2_checked : box11384_0_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_0_gram2_run (by decide +kernel)

private def box11384_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram1_right.bind (run row11384Orientation.signs 24 0xb172b1939163613096baa95360322130b2a6a376a2763276b2a5768565b3a263b6539687b785b385a375958365738753))).map Grid.toRows)
private def box11384_0_gram3_run0 : Option (Grid 12) := box11384_0_gram3_run0Rows.map Grid.ofRows
private theorem box11384_0_gram3_run0_eq : (box11384_0_gram1_right.bind (run row11384Orientation.signs 24 0xb172b1939163613096baa95360322130b2a6a376a2763276b2a5768565b3a263b6539687b785b385a375958365738753)) = box11384_0_gram3_run0 := by decide +kernel

private theorem box11384_0_gram3_run : box11384_0_gram1_right.bind (run row11384Orientation.signs 24 0xb172b1939163613096baa95360322130b2a6a376a2763276b2a5768565b3a263b6539687b785b385a375958365738753) = box11384_0_gram3_run0 :=
  box11384_0_gram3_run0_eq

private def box11384_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_0_gram3_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11384_0_gram3_left : Option (Grid 12) := box11384_0_gram3_leftRows.map Grid.ofRows
private theorem box11384_0_gram3_left_eq : splitChild? row11384Orientation.signs box11384_0_gram3_run0 0 0 0 5 (61246738316794) false = box11384_0_gram3_left := by decide +kernel

private def box11384_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_0_gram3_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11384_0_gram3_right : Option (Grid 12) := box11384_0_gram3_rightRows.map Grid.ofRows
private theorem box11384_0_gram3_right_eq : splitChild? row11384Orientation.signs box11384_0_gram3_run0 0 0 0 5 (61246738316794) true = box11384_0_gram3_right := by decide +kernel

private def box11384_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram3_left.bind (run row11384Orientation.signs 32 0x6532326163212130321065ba61b88196b18691869875915495638753b653965361526532213053205120321096ba61b88163a953b17261322130532032106152215051305120))).map Grid.toRows)
private def box11384_0_gram4_run0 : Option (Grid 12) := box11384_0_gram4_run0Rows.map Grid.ofRows
private theorem box11384_0_gram4_run0_eq : (box11384_0_gram3_left.bind (run row11384Orientation.signs 32 0x6532326163212130321065ba61b88196b18691869875915495638753b653965361526532213053205120321096ba61b88163a953b17261322130532032106152215051305120)) = box11384_0_gram4_run0 := by decide +kernel

private def box11384_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram4_run0.bind (run row11384Orientation.signs 3 0x653232616321))).map Grid.toRows)
private def box11384_0_gram4_run32 : Option (Grid 12) := box11384_0_gram4_run32Rows.map Grid.ofRows
private theorem box11384_0_gram4_run32_eq : (box11384_0_gram4_run0.bind (run row11384Orientation.signs 3 0x653232616321)) = box11384_0_gram4_run32 := by decide +kernel

private theorem box11384_0_gram4_run : box11384_0_gram3_left.bind (run row11384Orientation.signs 35 0x6532326163212130321065ba61b88196b18691869875915495638753b653965361526532213053205120321096ba61b88163a953b17261322130532032106152215051305120) = box11384_0_gram4_run32 :=
  run_from_eq row11384Orientation.signs 32 3 0x6532326163212130321065ba61b88196b18691869875915495638753b653965361526532213053205120321096ba61b88163a953b17261322130532032106152215051305120 box11384_0_gram4_run0_eq (box11384_0_gram4_run32_eq)

def box11384_0_gram4 : Tree 12 := .close 35 0x6532326163212130321065ba61b88196b18691869875915495638753b653965361526532213053205120321096ba61b88163a953b17261322130532032106152215051305120
private theorem box11384_0_gram4_checked : box11384_0_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11384_0_gram4_run (by decide +kernel)

private def box11384_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram3_right.bind (run row11384Orientation.signs 32 0x631061b88196b1869843964391438143b172436164806450613021306520b653965364526031403132606130652064b861b8b498984381434381603161b88163613060524250))).map Grid.toRows)
private def box11384_0_gram5_run0 : Option (Grid 12) := box11384_0_gram5_run0Rows.map Grid.ofRows
private theorem box11384_0_gram5_run0_eq : (box11384_0_gram3_right.bind (run row11384Orientation.signs 32 0x631061b88196b1869843964391438143b172436164806450613021306520b653965364526031403132606130652064b861b8b498984381434381603161b88163613060524250)) = box11384_0_gram5_run0 := by decide +kernel

private def box11384_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram5_run0.bind (run row11384Orientation.signs 3 0x631061b88196))).map Grid.toRows)
private def box11384_0_gram5_run32 : Option (Grid 12) := box11384_0_gram5_run32Rows.map Grid.ofRows
private theorem box11384_0_gram5_run32_eq : (box11384_0_gram5_run0.bind (run row11384Orientation.signs 3 0x631061b88196)) = box11384_0_gram5_run32 := by decide +kernel

private theorem box11384_0_gram5_run : box11384_0_gram3_right.bind (run row11384Orientation.signs 35 0x631061b88196b1869843964391438143b172436164806450613021306520b653965364526031403132606130652064b861b8b498984381434381603161b88163613060524250) = box11384_0_gram5_run32 :=
  run_from_eq row11384Orientation.signs 32 3 0x631061b88196b1869843964391438143b172436164806450613021306520b653965364526031403132606130652064b861b8b498984381434381603161b88163613060524250 box11384_0_gram5_run0_eq (box11384_0_gram5_run32_eq)

def box11384_0_gram5 : Tree 12 := .close 35 0x631061b88196b1869843964391438143b172436164806450613021306520b653965364526031403132606130652064b861b8b498984381434381603161b88163613060524250
private theorem box11384_0_gram5_checked : box11384_0_gram5.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11384_0_gram5_run (by decide +kernel)

def box11384_0_gram3 : Tree 12 := .split 24 0xb172b1939163613096baa95360322130b2a6a376a2763276b2a5768565b3a263b6539687b785b385a375958365738753 0 5 (61246738316794) box11384_0_gram4 box11384_0_gram5
private theorem box11384_0_gram3_checked : box11384_0_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11384_0_gram3_run box11384_0_gram3_left_eq box11384_0_gram3_right_eq box11384_0_gram4_checked box11384_0_gram5_checked

def box11384_0_gram1 : Tree 12 := .split 0 0x0 3 5 (-122225740198659) box11384_0_gram2 box11384_0_gram3
private theorem box11384_0_gram1_checked : box11384_0_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_0_gram1_run box11384_0_gram1_left_eq box11384_0_gram1_right_eq box11384_0_gram2_checked box11384_0_gram3_checked

private def box11384_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_0_gram0_right.bind (run row11384Orientation.signs 12 0x631061b8b1848163b65360526571613065b3605265805310))).map Grid.toRows)
private def box11384_0_gram6_run0 : Option (Grid 12) := box11384_0_gram6_run0Rows.map Grid.ofRows
private theorem box11384_0_gram6_run0_eq : (box11384_0_gram0_right.bind (run row11384Orientation.signs 12 0x631061b8b1848163b65360526571613065b3605265805310)) = box11384_0_gram6_run0 := by decide +kernel

private theorem box11384_0_gram6_run : box11384_0_gram0_right.bind (run row11384Orientation.signs 12 0x631061b8b1848163b65360526571613065b3605265805310) = box11384_0_gram6_run0 :=
  box11384_0_gram6_run0_eq

def box11384_0_gram6 : Tree 12 := .close 12 0x631061b8b1848163b65360526571613065b3605265805310
private theorem box11384_0_gram6_checked : box11384_0_gram6.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_0_gram6_run (by decide +kernel)

def box11384_0_gram0 : Tree 12 := .split 11 0x403153b8b3986183425398438143438153b8b3988143 0 5 (108883598559678) box11384_0_gram1 box11384_0_gram6
private theorem box11384_0_gram0_checked : box11384_0_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_0_start = true :=
  Tree.checkToFrom_split_eq box11384_0_gram0_run box11384_0_gram0_left_eq box11384_0_gram0_right_eq box11384_0_gram1_checked box11384_0_gram6_checked

def box11384_0 : CoherenceTree 12 := .box box11384_0_gram0

theorem box11384_0_checked : box11384_0.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11384_0_gram0)
    box11384_0_start_eq box11384_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
