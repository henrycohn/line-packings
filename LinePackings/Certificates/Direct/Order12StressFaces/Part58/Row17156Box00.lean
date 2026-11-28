module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box17156_0_start : Option (Grid 12) := box17156_0_startRows.map Grid.ofRows
private theorem box17156_0_start_eq : (some (angleStart row17156Pattern row17156Cuts (203787883138514, 204157319045446))) = box17156_0_start := by decide +kernel

private def box17156_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_start.bind (run row17156Orientation.signs 4 0xa276a64251422140))).map Grid.toRows)
private def box17156_0_gram0_run0 : Option (Grid 12) := box17156_0_gram0_run0Rows.map Grid.ofRows
private theorem box17156_0_gram0_run0_eq : (box17156_0_start.bind (run row17156Orientation.signs 4 0xa276a64251422140)) = box17156_0_gram0_run0 := by decide +kernel

private theorem box17156_0_gram0_run : box17156_0_start.bind (run row17156Orientation.signs 4 0xa276a64251422140) = box17156_0_gram0_run0 :=
  box17156_0_gram0_run0_eq

private def box17156_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram0_run0 0 0 1 6 (-111320701832466) false).map Grid.toRows)
private def box17156_0_gram0_left : Option (Grid 12) := box17156_0_gram0_leftRows.map Grid.ofRows
private theorem box17156_0_gram0_left_eq : splitChild? row17156Orientation.signs box17156_0_gram0_run0 0 0 1 6 (-111320701832466) false = box17156_0_gram0_left := by decide +kernel

private def box17156_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram0_run0 0 0 1 6 (-111320701832466) true).map Grid.toRows)
private def box17156_0_gram0_right : Option (Grid 12) := box17156_0_gram0_rightRows.map Grid.ofRows
private theorem box17156_0_gram0_right_eq : splitChild? row17156Orientation.signs box17156_0_gram0_run0 0 0 1 6 (-111320701832466) true = box17156_0_gram0_right := by decide +kernel

private def box17156_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642))).map Grid.toRows)
private def box17156_0_gram1_run0 : Option (Grid 12) := box17156_0_gram1_run0Rows.map Grid.ofRows
private theorem box17156_0_gram1_run0_eq : (box17156_0_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642)) = box17156_0_gram1_run0 := by decide +kernel

private theorem box17156_0_gram1_run : box17156_0_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642) = box17156_0_gram1_run0 :=
  box17156_0_gram1_run0_eq

private def box17156_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram1_run0 0 0 1 2 (76511093463573) false).map Grid.toRows)
private def box17156_0_gram1_left : Option (Grid 12) := box17156_0_gram1_leftRows.map Grid.ofRows
private theorem box17156_0_gram1_left_eq : splitChild? row17156Orientation.signs box17156_0_gram1_run0 0 0 1 2 (76511093463573) false = box17156_0_gram1_left := by decide +kernel

private def box17156_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram1_run0 0 0 1 2 (76511093463573) true).map Grid.toRows)
private def box17156_0_gram1_right : Option (Grid 12) := box17156_0_gram1_rightRows.map Grid.ofRows
private theorem box17156_0_gram1_right_eq : splitChild? row17156Orientation.signs box17156_0_gram1_run0 0 0 1 2 (76511093463573) true = box17156_0_gram1_right := by decide +kernel

private theorem box17156_0_gram2_run : box17156_0_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_0_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_0_gram1_left

private def box17156_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram1_left 0 0 1 6 (-157739010438956) false).map Grid.toRows)
private def box17156_0_gram2_left : Option (Grid 12) := box17156_0_gram2_leftRows.map Grid.ofRows
private theorem box17156_0_gram2_left_eq : splitChild? row17156Orientation.signs box17156_0_gram1_left 0 0 1 6 (-157739010438956) false = box17156_0_gram2_left := by decide +kernel

private def box17156_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram1_left 0 0 1 6 (-157739010438956) true).map Grid.toRows)
private def box17156_0_gram2_right : Option (Grid 12) := box17156_0_gram2_rightRows.map Grid.ofRows
private theorem box17156_0_gram2_right_eq : splitChild? row17156Orientation.signs box17156_0_gram1_left 0 0 1 6 (-157739010438956) true = box17156_0_gram2_right := by decide +kernel

private theorem box17156_0_gram3_run : box17156_0_gram2_left.bind (run row17156Orientation.signs 0 0x0) = box17156_0_gram2_left :=
  run_from_zero row17156Orientation.signs 0 box17156_0_gram2_left

private def box17156_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram2_left 0 0 1 2 (45060485768741) false).map Grid.toRows)
private def box17156_0_gram3_left : Option (Grid 12) := box17156_0_gram3_leftRows.map Grid.ofRows
private theorem box17156_0_gram3_left_eq : splitChild? row17156Orientation.signs box17156_0_gram2_left 0 0 1 2 (45060485768741) false = box17156_0_gram3_left := by decide +kernel

private def box17156_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram2_left 0 0 1 2 (45060485768741) true).map Grid.toRows)
private def box17156_0_gram3_right : Option (Grid 12) := box17156_0_gram3_rightRows.map Grid.ofRows
private theorem box17156_0_gram3_right_eq : splitChild? row17156Orientation.signs box17156_0_gram2_left 0 0 1 2 (45060485768741) true = box17156_0_gram3_right := by decide +kernel

private def box17156_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram3_left.bind (run row17156Orientation.signs 6 0x749694607162403143213210))).map Grid.toRows)
private def box17156_0_gram4_run0 : Option (Grid 12) := box17156_0_gram4_run0Rows.map Grid.ofRows
private theorem box17156_0_gram4_run0_eq : (box17156_0_gram3_left.bind (run row17156Orientation.signs 6 0x749694607162403143213210)) = box17156_0_gram4_run0 := by decide +kernel

private theorem box17156_0_gram4_run : box17156_0_gram3_left.bind (run row17156Orientation.signs 6 0x749694607162403143213210) = box17156_0_gram4_run0 :=
  box17156_0_gram4_run0_eq

private def box17156_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram4_run0 0 0 1 6 (-180948164742201) false).map Grid.toRows)
private def box17156_0_gram4_left : Option (Grid 12) := box17156_0_gram4_leftRows.map Grid.ofRows
private theorem box17156_0_gram4_left_eq : splitChild? row17156Orientation.signs box17156_0_gram4_run0 0 0 1 6 (-180948164742201) false = box17156_0_gram4_left := by decide +kernel

private def box17156_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram4_run0 0 0 1 6 (-180948164742201) true).map Grid.toRows)
private def box17156_0_gram4_right : Option (Grid 12) := box17156_0_gram4_rightRows.map Grid.ofRows
private theorem box17156_0_gram4_right_eq : splitChild? row17156Orientation.signs box17156_0_gram4_run0 0 0 1 6 (-180948164742201) true = box17156_0_gram4_right := by decide +kernel

private def box17156_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram4_left.bind (run row17156Orientation.signs 21 0x8721821082a7809787a17164a142a2717421716474909460716270626031403143212160631060316341))).map Grid.toRows)
private def box17156_0_gram5_run0 : Option (Grid 12) := box17156_0_gram5_run0Rows.map Grid.ofRows
private theorem box17156_0_gram5_run0_eq : (box17156_0_gram4_left.bind (run row17156Orientation.signs 21 0x8721821082a7809787a17164a142a2717421716474909460716270626031403143212160631060316341)) = box17156_0_gram5_run0 := by decide +kernel

private theorem box17156_0_gram5_run : box17156_0_gram4_left.bind (run row17156Orientation.signs 21 0x8721821082a7809787a17164a142a2717421716474909460716270626031403143212160631060316341) = box17156_0_gram5_run0 :=
  box17156_0_gram5_run0_eq

def box17156_0_gram5 : Tree 12 := .close 21 0x8721821082a7809787a17164a142a2717421716474909460716270626031403143212160631060316341
private theorem box17156_0_gram5_checked : box17156_0_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_0_gram5_run (by decide +kernel)

private def box17156_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram4_right.bind (run row17156Orientation.signs 1 0x7164))).map Grid.toRows)
private def box17156_0_gram6_run0 : Option (Grid 12) := box17156_0_gram6_run0Rows.map Grid.ofRows
private theorem box17156_0_gram6_run0_eq : (box17156_0_gram4_right.bind (run row17156Orientation.signs 1 0x7164)) = box17156_0_gram6_run0 := by decide +kernel

private theorem box17156_0_gram6_run : box17156_0_gram4_right.bind (run row17156Orientation.signs 1 0x7164) = box17156_0_gram6_run0 :=
  box17156_0_gram6_run0_eq

private def box17156_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram6_run0 0 0 1 2 (29335181921325) false).map Grid.toRows)
private def box17156_0_gram6_left : Option (Grid 12) := box17156_0_gram6_leftRows.map Grid.ofRows
private theorem box17156_0_gram6_left_eq : splitChild? row17156Orientation.signs box17156_0_gram6_run0 0 0 1 2 (29335181921325) false = box17156_0_gram6_left := by decide +kernel

private def box17156_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram6_run0 0 0 1 2 (29335181921325) true).map Grid.toRows)
private def box17156_0_gram6_right : Option (Grid 12) := box17156_0_gram6_rightRows.map Grid.ofRows
private theorem box17156_0_gram6_right_eq : splitChild? row17156Orientation.signs box17156_0_gram6_run0 0 0 1 2 (29335181921325) true = box17156_0_gram6_right := by decide +kernel

private def box17156_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram6_left.bind (run row17156Orientation.signs 29 0x215454b35493518282a1a27154215321b3a882a75197918751877164ba4387a1a3217496a142a27194607162a142a27140314321402182103210))).map Grid.toRows)
private def box17156_0_gram7_run0 : Option (Grid 12) := box17156_0_gram7_run0Rows.map Grid.ofRows
private theorem box17156_0_gram7_run0_eq : (box17156_0_gram6_left.bind (run row17156Orientation.signs 29 0x215454b35493518282a1a27154215321b3a882a75197918751877164ba4387a1a3217496a142a27194607162a142a27140314321402182103210)) = box17156_0_gram7_run0 := by decide +kernel

private theorem box17156_0_gram7_run : box17156_0_gram6_left.bind (run row17156Orientation.signs 29 0x215454b35493518282a1a27154215321b3a882a75197918751877164ba4387a1a3217496a142a27194607162a142a27140314321402182103210) = box17156_0_gram7_run0 :=
  box17156_0_gram7_run0_eq

def box17156_0_gram7 : Tree 12 := .close 29 0x215454b35493518282a1a27154215321b3a882a75197918751877164ba4387a1a3217496a142a27194607162a142a27140314321402182103210
private theorem box17156_0_gram7_checked : box17156_0_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box17156_0_gram7_run (by decide +kernel)

private def box17156_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram6_right.bind (run row17156Orientation.signs 28 0xb152b142b251519791875187b1a67164b243b143a67287a1a2717421b3a87164ba43a1427432a271a321732173a87162a271a32143213210))).map Grid.toRows)
private def box17156_0_gram8_run0 : Option (Grid 12) := box17156_0_gram8_run0Rows.map Grid.ofRows
private theorem box17156_0_gram8_run0_eq : (box17156_0_gram6_right.bind (run row17156Orientation.signs 28 0xb152b142b251519791875187b1a67164b243b143a67287a1a2717421b3a87164ba43a1427432a271a321732173a87162a271a32143213210)) = box17156_0_gram8_run0 := by decide +kernel

private theorem box17156_0_gram8_run : box17156_0_gram6_right.bind (run row17156Orientation.signs 28 0xb152b142b251519791875187b1a67164b243b143a67287a1a2717421b3a87164ba43a1427432a271a321732173a87162a271a32143213210) = box17156_0_gram8_run0 :=
  box17156_0_gram8_run0_eq

def box17156_0_gram8 : Tree 12 := .close 28 0xb152b142b251519791875187b1a67164b243b143a67287a1a2717421b3a87164ba43a1427432a271a321732173a87162a271a32143213210
private theorem box17156_0_gram8_checked : box17156_0_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram8_run (by decide +kernel)

def box17156_0_gram6 : Tree 12 := .split 1 0x7164 1 2 (29335181921325) box17156_0_gram7 box17156_0_gram8
private theorem box17156_0_gram6_checked : box17156_0_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_0_gram6_run box17156_0_gram6_left_eq box17156_0_gram6_right_eq box17156_0_gram7_checked box17156_0_gram8_checked

def box17156_0_gram4 : Tree 12 := .split 6 0x749694607162403143213210 1 6 (-180948164742201) box17156_0_gram5 box17156_0_gram6
private theorem box17156_0_gram4_checked : box17156_0_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_0_gram4_run box17156_0_gram4_left_eq box17156_0_gram4_right_eq box17156_0_gram5_checked box17156_0_gram6_checked

private def box17156_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram3_right.bind (run row17156Orientation.signs 28 0xa1877186879571859875869381939152863282a19871857182a7519791875187924387a19871a27194607162634260316321432140213210))).map Grid.toRows)
private def box17156_0_gram9_run0 : Option (Grid 12) := box17156_0_gram9_run0Rows.map Grid.ofRows
private theorem box17156_0_gram9_run0_eq : (box17156_0_gram3_right.bind (run row17156Orientation.signs 28 0xa1877186879571859875869381939152863282a19871857182a7519791875187924387a19871a27194607162634260316321432140213210)) = box17156_0_gram9_run0 := by decide +kernel

private theorem box17156_0_gram9_run : box17156_0_gram3_right.bind (run row17156Orientation.signs 28 0xa1877186879571859875869381939152863282a19871857182a7519791875187924387a19871a27194607162634260316321432140213210) = box17156_0_gram9_run0 :=
  box17156_0_gram9_run0_eq

def box17156_0_gram9 : Tree 12 := .close 28 0xa1877186879571859875869381939152863282a19871857182a7519791875187924387a19871a27194607162634260316321432140213210
private theorem box17156_0_gram9_checked : box17156_0_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram9_run (by decide +kernel)

def box17156_0_gram3 : Tree 12 := .split 0 0x0 1 2 (45060485768741) box17156_0_gram4 box17156_0_gram9
private theorem box17156_0_gram3_checked : box17156_0_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_0_gram3_run box17156_0_gram3_left_eq box17156_0_gram3_right_eq box17156_0_gram4_checked box17156_0_gram9_checked

private theorem box17156_0_gram10_run : box17156_0_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_0_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_0_gram2_right

private def box17156_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram2_right 0 0 1 2 (45060485768741) false).map Grid.toRows)
private def box17156_0_gram10_left : Option (Grid 12) := box17156_0_gram10_leftRows.map Grid.ofRows
private theorem box17156_0_gram10_left_eq : splitChild? row17156Orientation.signs box17156_0_gram2_right 0 0 1 2 (45060485768741) false = box17156_0_gram10_left := by decide +kernel

private def box17156_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram2_right 0 0 1 2 (45060485768741) true).map Grid.toRows)
private def box17156_0_gram10_right : Option (Grid 12) := box17156_0_gram10_rightRows.map Grid.ofRows
private theorem box17156_0_gram10_right_eq : splitChild? row17156Orientation.signs box17156_0_gram2_right 0 0 1 2 (45060485768741) true = box17156_0_gram10_right := by decide +kernel

private def box17156_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram10_left.bind (run row17156Orientation.signs 7 0x7164749694604031432171203210))).map Grid.toRows)
private def box17156_0_gram11_run0 : Option (Grid 12) := box17156_0_gram11_run0Rows.map Grid.ofRows
private theorem box17156_0_gram11_run0_eq : (box17156_0_gram10_left.bind (run row17156Orientation.signs 7 0x7164749694604031432171203210)) = box17156_0_gram11_run0 := by decide +kernel

private theorem box17156_0_gram11_run : box17156_0_gram10_left.bind (run row17156Orientation.signs 7 0x7164749694604031432171203210) = box17156_0_gram11_run0 :=
  box17156_0_gram11_run0_eq

private def box17156_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram11_run0 0 0 1 6 (-134529856135711) false).map Grid.toRows)
private def box17156_0_gram11_left : Option (Grid 12) := box17156_0_gram11_leftRows.map Grid.ofRows
private theorem box17156_0_gram11_left_eq : splitChild? row17156Orientation.signs box17156_0_gram11_run0 0 0 1 6 (-134529856135711) false = box17156_0_gram11_left := by decide +kernel

private def box17156_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram11_run0 0 0 1 6 (-134529856135711) true).map Grid.toRows)
private def box17156_0_gram11_right : Option (Grid 12) := box17156_0_gram11_rightRows.map Grid.ofRows
private theorem box17156_0_gram11_right_eq : splitChild? row17156Orientation.signs box17156_0_gram11_run0 0 0 1 6 (-134529856135711) true = box17156_0_gram11_right := by decide +kernel

private def box17156_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram11_left.bind (run row17156Orientation.signs 2 0x71647162))).map Grid.toRows)
private def box17156_0_gram12_run0 : Option (Grid 12) := box17156_0_gram12_run0Rows.map Grid.ofRows
private theorem box17156_0_gram12_run0_eq : (box17156_0_gram11_left.bind (run row17156Orientation.signs 2 0x71647162)) = box17156_0_gram12_run0 := by decide +kernel

private theorem box17156_0_gram12_run : box17156_0_gram11_left.bind (run row17156Orientation.signs 2 0x71647162) = box17156_0_gram12_run0 :=
  box17156_0_gram12_run0_eq

private def box17156_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram12_run0 0 0 1 2 (29335181921325) false).map Grid.toRows)
private def box17156_0_gram12_left : Option (Grid 12) := box17156_0_gram12_leftRows.map Grid.ofRows
private theorem box17156_0_gram12_left_eq : splitChild? row17156Orientation.signs box17156_0_gram12_run0 0 0 1 2 (29335181921325) false = box17156_0_gram12_left := by decide +kernel

private def box17156_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram12_run0 0 0 1 2 (29335181921325) true).map Grid.toRows)
private def box17156_0_gram12_right : Option (Grid 12) := box17156_0_gram12_rightRows.map Grid.ofRows
private theorem box17156_0_gram12_right_eq : splitChild? row17156Orientation.signs box17156_0_gram12_run0 0 0 1 2 (29335181921325) true = box17156_0_gram12_right := by decide +kernel

private def box17156_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram12_left.bind (run row17156Orientation.signs 10 0xa672a281a27182a7a14287a1a671a27171628210))).map Grid.toRows)
private def box17156_0_gram13_run0 : Option (Grid 12) := box17156_0_gram13_run0Rows.map Grid.ofRows
private theorem box17156_0_gram13_run0_eq : (box17156_0_gram12_left.bind (run row17156Orientation.signs 10 0xa672a281a27182a7a14287a1a671a27171628210)) = box17156_0_gram13_run0 := by decide +kernel

private theorem box17156_0_gram13_run : box17156_0_gram12_left.bind (run row17156Orientation.signs 10 0xa672a281a27182a7a14287a1a671a27171628210) = box17156_0_gram13_run0 :=
  box17156_0_gram13_run0_eq

def box17156_0_gram13 : Tree 12 := .close 10 0xa672a281a27182a7a14287a1a671a27171628210
private theorem box17156_0_gram13_checked : box17156_0_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box17156_0_gram13_run (by decide +kernel)

private def box17156_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram12_right.bind (run row17156Orientation.signs 28 0x82b5b28382a18571a2717120b3a8709471648273ba43b2437362a342a14287a1a27174219460736471647162513263417421432140213210))).map Grid.toRows)
private def box17156_0_gram14_run0 : Option (Grid 12) := box17156_0_gram14_run0Rows.map Grid.ofRows
private theorem box17156_0_gram14_run0_eq : (box17156_0_gram12_right.bind (run row17156Orientation.signs 28 0x82b5b28382a18571a2717120b3a8709471648273ba43b2437362a342a14287a1a27174219460736471647162513263417421432140213210)) = box17156_0_gram14_run0 := by decide +kernel

private theorem box17156_0_gram14_run : box17156_0_gram12_right.bind (run row17156Orientation.signs 28 0x82b5b28382a18571a2717120b3a8709471648273ba43b2437362a342a14287a1a27174219460736471647162513263417421432140213210) = box17156_0_gram14_run0 :=
  box17156_0_gram14_run0_eq

def box17156_0_gram14 : Tree 12 := .close 28 0x82b5b28382a18571a2717120b3a8709471648273ba43b2437362a342a14287a1a27174219460736471647162513263417421432140213210
private theorem box17156_0_gram14_checked : box17156_0_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram14_run (by decide +kernel)

def box17156_0_gram12 : Tree 12 := .split 2 0x71647162 1 2 (29335181921325) box17156_0_gram13 box17156_0_gram14
private theorem box17156_0_gram12_checked : box17156_0_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box17156_0_gram12_run box17156_0_gram12_left_eq box17156_0_gram12_right_eq box17156_0_gram13_checked box17156_0_gram14_checked

private def box17156_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram11_right.bind (run row17156Orientation.signs 32 0x82b5b295b2a482a484938273b9639463637298718571a27192713271ba61713073206310b3a873649163ba439143a6727062a342513287a1a271326163416031432170217162326163416310))).map Grid.toRows)
private def box17156_0_gram15_run0 : Option (Grid 12) := box17156_0_gram15_run0Rows.map Grid.ofRows
private theorem box17156_0_gram15_run0_eq : (box17156_0_gram11_right.bind (run row17156Orientation.signs 32 0x82b5b295b2a482a484938273b9639463637298718571a27192713271ba61713073206310b3a873649163ba439143a6727062a342513287a1a271326163416031432170217162326163416310)) = box17156_0_gram15_run0 := by decide +kernel

private def box17156_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram15_run0.bind (run row17156Orientation.signs 6 0x82b5b295b2a482a484938273))).map Grid.toRows)
private def box17156_0_gram15_run32 : Option (Grid 12) := box17156_0_gram15_run32Rows.map Grid.ofRows
private theorem box17156_0_gram15_run32_eq : (box17156_0_gram15_run0.bind (run row17156Orientation.signs 6 0x82b5b295b2a482a484938273)) = box17156_0_gram15_run32 := by decide +kernel

private theorem box17156_0_gram15_run : box17156_0_gram11_right.bind (run row17156Orientation.signs 38 0x82b5b295b2a482a484938273b9639463637298718571a27192713271ba61713073206310b3a873649163ba439143a6727062a342513287a1a271326163416031432170217162326163416310) = box17156_0_gram15_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0x82b5b295b2a482a484938273b9639463637298718571a27192713271ba61713073206310b3a873649163ba439143a6727062a342513287a1a271326163416031432170217162326163416310 box17156_0_gram15_run0_eq (box17156_0_gram15_run32_eq)

def box17156_0_gram15 : Tree 12 := .close 38 0x82b5b295b2a482a484938273b9639463637298718571a27192713271ba61713073206310b3a873649163ba439143a6727062a342513287a1a271326163416031432170217162326163416310
private theorem box17156_0_gram15_checked : box17156_0_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram15_run (by decide +kernel)

def box17156_0_gram11 : Tree 12 := .split 7 0x7164749694604031432171203210 1 6 (-134529856135711) box17156_0_gram12 box17156_0_gram15
private theorem box17156_0_gram11_checked : box17156_0_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box17156_0_gram11_run box17156_0_gram11_left_eq box17156_0_gram11_right_eq box17156_0_gram12_checked box17156_0_gram15_checked

private def box17156_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram10_right.bind (run row17156Orientation.signs 32 0xa152a271a251a521a5b871a8859751979187879598758193ba439152a34298718571519791875187716487a1a27174217120709471649243749094605142432140213210))).map Grid.toRows)
private def box17156_0_gram16_run0 : Option (Grid 12) := box17156_0_gram16_run0Rows.map Grid.ofRows
private theorem box17156_0_gram16_run0_eq : (box17156_0_gram10_right.bind (run row17156Orientation.signs 32 0xa152a271a251a521a5b871a8859751979187879598758193ba439152a34298718571519791875187716487a1a27174217120709471649243749094605142432140213210)) = box17156_0_gram16_run0 := by decide +kernel

private def box17156_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram16_run0.bind (run row17156Orientation.signs 2 0xa152a271))).map Grid.toRows)
private def box17156_0_gram16_run32 : Option (Grid 12) := box17156_0_gram16_run32Rows.map Grid.ofRows
private theorem box17156_0_gram16_run32_eq : (box17156_0_gram16_run0.bind (run row17156Orientation.signs 2 0xa152a271)) = box17156_0_gram16_run32 := by decide +kernel

private theorem box17156_0_gram16_run : box17156_0_gram10_right.bind (run row17156Orientation.signs 34 0xa152a271a251a521a5b871a8859751979187879598758193ba439152a34298718571519791875187716487a1a27174217120709471649243749094605142432140213210) = box17156_0_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0xa152a271a251a521a5b871a8859751979187879598758193ba439152a34298718571519791875187716487a1a27174217120709471649243749094605142432140213210 box17156_0_gram16_run0_eq (box17156_0_gram16_run32_eq)

def box17156_0_gram16 : Tree 12 := .close 34 0xa152a271a251a521a5b871a8859751979187879598758193ba439152a34298718571519791875187716487a1a27174217120709471649243749094605142432140213210
private theorem box17156_0_gram16_checked : box17156_0_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram16_run (by decide +kernel)

def box17156_0_gram10 : Tree 12 := .split 0 0x0 1 2 (45060485768741) box17156_0_gram11 box17156_0_gram16
private theorem box17156_0_gram10_checked : box17156_0_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_0_gram10_run box17156_0_gram10_left_eq box17156_0_gram10_right_eq box17156_0_gram11_checked box17156_0_gram16_checked

def box17156_0_gram2 : Tree 12 := .split 0 0x0 1 6 (-157739010438956) box17156_0_gram3 box17156_0_gram10
private theorem box17156_0_gram2_checked : box17156_0_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_0_gram2_run box17156_0_gram2_left_eq box17156_0_gram2_right_eq box17156_0_gram3_checked box17156_0_gram10_checked

private def box17156_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram1_right.bind (run row17156Orientation.signs 25 0x87959785987587a19871857171205197918771647064614287a1213074207120321071647064749094604021213061203210))).map Grid.toRows)
private def box17156_0_gram17_run0 : Option (Grid 12) := box17156_0_gram17_run0Rows.map Grid.ofRows
private theorem box17156_0_gram17_run0_eq : (box17156_0_gram1_right.bind (run row17156Orientation.signs 25 0x87959785987587a19871857171205197918771647064614287a1213074207120321071647064749094604021213061203210)) = box17156_0_gram17_run0 := by decide +kernel

private theorem box17156_0_gram17_run : box17156_0_gram1_right.bind (run row17156Orientation.signs 25 0x87959785987587a19871857171205197918771647064614287a1213074207120321071647064749094604021213061203210) = box17156_0_gram17_run0 :=
  box17156_0_gram17_run0_eq

def box17156_0_gram17 : Tree 12 := .close 25 0x87959785987587a19871857171205197918771647064614287a1213074207120321071647064749094604021213061203210
private theorem box17156_0_gram17_checked : box17156_0_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram17_run (by decide +kernel)

def box17156_0_gram1 : Tree 12 := .split 2 0xa276a642 1 2 (76511093463573) box17156_0_gram2 box17156_0_gram17
private theorem box17156_0_gram1_checked : box17156_0_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_0_gram1_run box17156_0_gram1_left_eq box17156_0_gram1_right_eq box17156_0_gram2_checked box17156_0_gram17_checked

private def box17156_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram0_right.bind (run row17156Orientation.signs 32 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a672a276b164a641))).map Grid.toRows)
private def box17156_0_gram18_run0 : Option (Grid 12) := box17156_0_gram18_run0Rows.map Grid.ofRows
private theorem box17156_0_gram18_run0_eq : (box17156_0_gram0_right.bind (run row17156Orientation.signs 32 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a672a276b164a641)) = box17156_0_gram18_run0 := by decide +kernel

private def box17156_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram18_run0.bind (run row17156Orientation.signs 4 0xa27661a4a672a641))).map Grid.toRows)
private def box17156_0_gram18_run32 : Option (Grid 12) := box17156_0_gram18_run32Rows.map Grid.ofRows
private theorem box17156_0_gram18_run32_eq : (box17156_0_gram18_run0.bind (run row17156Orientation.signs 4 0xa27661a4a672a641)) = box17156_0_gram18_run32 := by decide +kernel

private theorem box17156_0_gram18_run : box17156_0_gram0_right.bind (run row17156Orientation.signs 36 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a672a276b164a641) = box17156_0_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a672a276b164a641 box17156_0_gram18_run0_eq (box17156_0_gram18_run32_eq)

private def box17156_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram18_run32 0 0 1 2 (76557402536023) false).map Grid.toRows)
private def box17156_0_gram18_left : Option (Grid 12) := box17156_0_gram18_leftRows.map Grid.ofRows
private theorem box17156_0_gram18_left_eq : splitChild? row17156Orientation.signs box17156_0_gram18_run32 0 0 1 2 (76557402536023) false = box17156_0_gram18_left := by decide +kernel

private def box17156_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_0_gram18_run32 0 0 1 2 (76557402536023) true).map Grid.toRows)
private def box17156_0_gram18_right : Option (Grid 12) := box17156_0_gram18_rightRows.map Grid.ofRows
private theorem box17156_0_gram18_right_eq : splitChild? row17156Orientation.signs box17156_0_gram18_run32 0 0 1 2 (76557402536023) true = box17156_0_gram18_right := by decide +kernel

private def box17156_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram18_left.bind (run row17156Orientation.signs 32 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031a3214321946032406310a2766143a6724361a64163414031432132406310a2766143a6724361a6416341403143216310a27661a4a67243a14361a32163103210))).map Grid.toRows)
private def box17156_0_gram19_run0 : Option (Grid 12) := box17156_0_gram19_run0Rows.map Grid.ofRows
private theorem box17156_0_gram19_run0_eq : (box17156_0_gram18_left.bind (run row17156Orientation.signs 32 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031a3214321946032406310a2766143a6724361a64163414031432132406310a2766143a6724361a6416341403143216310a27661a4a67243a14361a32163103210)) = box17156_0_gram19_run0 := by decide +kernel

private def box17156_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram19_run0.bind (run row17156Orientation.signs 32 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031))).map Grid.toRows)
private def box17156_0_gram19_run32 : Option (Grid 12) := box17156_0_gram19_run32Rows.map Grid.ofRows
private theorem box17156_0_gram19_run32_eq : (box17156_0_gram19_run0.bind (run row17156Orientation.signs 32 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031)) = box17156_0_gram19_run32 := by decide +kernel

private def box17156_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram19_run32.bind (run row17156Orientation.signs 10 0x6130631063b9b396b975b7a4b952ba6192416031))).map Grid.toRows)
private def box17156_0_gram19_run64 : Option (Grid 12) := box17156_0_gram19_run64Rows.map Grid.ofRows
private theorem box17156_0_gram19_run64_eq : (box17156_0_gram19_run32.bind (run row17156Orientation.signs 10 0x6130631063b9b396b975b7a4b952ba6192416031)) = box17156_0_gram19_run64 := by decide +kernel

private theorem box17156_0_gram19_run : box17156_0_gram18_left.bind (run row17156Orientation.signs 74 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031a3214321946032406310a2766143a6724361a64163414031432132406310a2766143a6724361a6416341403143216310a27661a4a67243a14361a32163103210) = box17156_0_gram19_run64 :=
  run_from_eq row17156Orientation.signs 32 42 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031a3214321946032406310a2766143a6724361a64163414031432132406310a2766143a6724361a6416341403143216310a27661a4a67243a14361a32163103210 box17156_0_gram19_run0_eq (run_from_eq row17156Orientation.signs 32 10 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031 box17156_0_gram19_run32_eq (box17156_0_gram19_run64_eq))

def box17156_0_gram19 : Tree 12 := .close 74 0x6130631063b9b396b975b7a4b952ba6192416031749094609160613092b5b295b2a4b96391639143ba614361a641634160314031432194609240324061306310b3a8a2766143a672ba614361a641634160314031a3214321946032406310a2766143a6724361a64163414031432132406310a2766143a6724361a6416341403143216310a27661a4a67243a14361a32163103210
private theorem box17156_0_gram19_checked : box17156_0_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box17156_0_gram19_run (by decide +kernel)

private def box17156_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram18_right.bind (run row17156Orientation.signs 32 0x5197918751877186817661a4869387a186a187919871a67163418721432121307120631032107164706491638632613282a163418231432140217490946021303210a276a6724021213063103210))).map Grid.toRows)
private def box17156_0_gram20_run0 : Option (Grid 12) := box17156_0_gram20_run0Rows.map Grid.ofRows
private theorem box17156_0_gram20_run0_eq : (box17156_0_gram18_right.bind (run row17156Orientation.signs 32 0x5197918751877186817661a4869387a186a187919871a67163418721432121307120631032107164706491638632613282a163418231432140217490946021303210a276a6724021213063103210)) = box17156_0_gram20_run0 := by decide +kernel

private def box17156_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_0_gram20_run0.bind (run row17156Orientation.signs 7 0x5197918751877186817661a48693))).map Grid.toRows)
private def box17156_0_gram20_run32 : Option (Grid 12) := box17156_0_gram20_run32Rows.map Grid.ofRows
private theorem box17156_0_gram20_run32_eq : (box17156_0_gram20_run0.bind (run row17156Orientation.signs 7 0x5197918751877186817661a48693)) = box17156_0_gram20_run32 := by decide +kernel

private theorem box17156_0_gram20_run : box17156_0_gram18_right.bind (run row17156Orientation.signs 39 0x5197918751877186817661a4869387a186a187919871a67163418721432121307120631032107164706491638632613282a163418231432140217490946021303210a276a6724021213063103210) = box17156_0_gram20_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x5197918751877186817661a4869387a186a187919871a67163418721432121307120631032107164706491638632613282a163418231432140217490946021303210a276a6724021213063103210 box17156_0_gram20_run0_eq (box17156_0_gram20_run32_eq)

def box17156_0_gram20 : Tree 12 := .close 39 0x5197918751877186817661a4869387a186a187919871a67163418721432121307120631032107164706491638632613282a163418231432140217490946021303210a276a6724021213063103210
private theorem box17156_0_gram20_checked : box17156_0_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box17156_0_gram20_run (by decide +kernel)

def box17156_0_gram18 : Tree 12 := .split 36 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a672a276b164a641 1 2 (76557402536023) box17156_0_gram19 box17156_0_gram20
private theorem box17156_0_gram18_checked : box17156_0_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_0_gram18_run box17156_0_gram18_left_eq box17156_0_gram18_right_eq box17156_0_gram19_checked box17156_0_gram20_checked

def box17156_0_gram0 : Tree 12 := .split 4 0xa276a64251422140 1 6 (-111320701832466) box17156_0_gram1 box17156_0_gram18
private theorem box17156_0_gram0_checked : box17156_0_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_0_start = true :=
  Tree.checkToFrom_split_eq box17156_0_gram0_run box17156_0_gram0_left_eq box17156_0_gram0_right_eq box17156_0_gram1_checked box17156_0_gram18_checked

def box17156_0 : CoherenceTree 12 := .box box17156_0_gram0

theorem box17156_0_checked : box17156_0.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box17156_0_gram0)
    box17156_0_start_eq box17156_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
