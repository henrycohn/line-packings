module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12415_5_start : Option (Grid 12) := box12415_5_startRows.map Grid.ofRows
private theorem box12415_5_start_eq : (some (angleStart row12415Pattern row12415Cuts (205635062673177, 206004498580110))) = box12415_5_start := by decide +kernel

private def box12415_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_start.bind (run row12415Orientation.signs 22 0x96bab4a9ba94b4a9ba94ba64b4a9ba94ba64814340312130b4a93270ba6443817081b4a961a4814363724381))).map Grid.toRows)
private def box12415_5_gram0_run0 : Option (Grid 12) := box12415_5_gram0_run0Rows.map Grid.ofRows
private theorem box12415_5_gram0_run0_eq : (box12415_5_start.bind (run row12415Orientation.signs 22 0x96bab4a9ba94b4a9ba94ba64b4a9ba94ba64814340312130b4a93270ba6443817081b4a961a4814363724381)) = box12415_5_gram0_run0 := by decide +kernel

private theorem box12415_5_gram0_run : box12415_5_start.bind (run row12415Orientation.signs 22 0x96bab4a9ba94b4a9ba94ba64b4a9ba94ba64814340312130b4a93270ba6443817081b4a961a4814363724381) = box12415_5_gram0_run0 :=
  box12415_5_gram0_run0_eq

private def box12415_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram0_run0 0 0 3 5 (-112494026408898) false).map Grid.toRows)
private def box12415_5_gram0_left : Option (Grid 12) := box12415_5_gram0_leftRows.map Grid.ofRows
private theorem box12415_5_gram0_left_eq : splitChild? row12415Orientation.signs box12415_5_gram0_run0 0 0 3 5 (-112494026408898) false = box12415_5_gram0_left := by decide +kernel

private def box12415_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram0_run0 0 0 3 5 (-112494026408898) true).map Grid.toRows)
private def box12415_5_gram0_right : Option (Grid 12) := box12415_5_gram0_rightRows.map Grid.ofRows
private theorem box12415_5_gram0_right_eq : splitChild? row12415Orientation.signs box12415_5_gram0_run0 0 0 3 5 (-112494026408898) true = box12415_5_gram0_right := by decide +kernel

private def box12415_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram0_left.bind (run row12415Orientation.signs 32 0x86b4b4a9ba94ba6486434320b4a963b4ba94b384ba643241403121304320b4a9ba94ba643241403121304320b4a9ba94ba6432414031213043203210b4a9ba94ba6442532153))).map Grid.toRows)
private def box12415_5_gram1_run0 : Option (Grid 12) := box12415_5_gram1_run0Rows.map Grid.ofRows
private theorem box12415_5_gram1_run0_eq : (box12415_5_gram0_left.bind (run row12415Orientation.signs 32 0x86b4b4a9ba94ba6486434320b4a963b4ba94b384ba643241403121304320b4a9ba94ba643241403121304320b4a9ba94ba6432414031213043203210b4a9ba94ba6442532153)) = box12415_5_gram1_run0 := by decide +kernel

private def box12415_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram1_run0.bind (run row12415Orientation.signs 3 0x86b4b4a9ba94))).map Grid.toRows)
private def box12415_5_gram1_run32 : Option (Grid 12) := box12415_5_gram1_run32Rows.map Grid.ofRows
private theorem box12415_5_gram1_run32_eq : (box12415_5_gram1_run0.bind (run row12415Orientation.signs 3 0x86b4b4a9ba94)) = box12415_5_gram1_run32 := by decide +kernel

private theorem box12415_5_gram1_run : box12415_5_gram0_left.bind (run row12415Orientation.signs 35 0x86b4b4a9ba94ba6486434320b4a963b4ba94b384ba643241403121304320b4a9ba94ba643241403121304320b4a9ba94ba6432414031213043203210b4a9ba94ba6442532153) = box12415_5_gram1_run32 :=
  run_from_eq row12415Orientation.signs 32 3 0x86b4b4a9ba94ba6486434320b4a963b4ba94b384ba643241403121304320b4a9ba94ba643241403121304320b4a9ba94ba6432414031213043203210b4a9ba94ba6442532153 box12415_5_gram1_run0_eq (box12415_5_gram1_run32_eq)

private def box12415_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram1_run32 0 0 1 5 (67827129940648) false).map Grid.toRows)
private def box12415_5_gram1_left : Option (Grid 12) := box12415_5_gram1_leftRows.map Grid.ofRows
private theorem box12415_5_gram1_left_eq : splitChild? row12415Orientation.signs box12415_5_gram1_run32 0 0 1 5 (67827129940648) false = box12415_5_gram1_left := by decide +kernel

private def box12415_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram1_run32 0 0 1 5 (67827129940648) true).map Grid.toRows)
private def box12415_5_gram1_right : Option (Grid 12) := box12415_5_gram1_rightRows.map Grid.ofRows
private theorem box12415_5_gram1_right_eq : splitChild? row12415Orientation.signs box12415_5_gram1_run32 0 0 1 5 (67827129940648) true = box12415_5_gram1_right := by decide +kernel

private def box12415_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram1_left.bind (run row12415Orientation.signs 2 0xa154a571))).map Grid.toRows)
private def box12415_5_gram2_run0 : Option (Grid 12) := box12415_5_gram2_run0Rows.map Grid.ofRows
private theorem box12415_5_gram2_run0_eq : (box12415_5_gram1_left.bind (run row12415Orientation.signs 2 0xa154a571)) = box12415_5_gram2_run0 := by decide +kernel

private theorem box12415_5_gram2_run : box12415_5_gram1_left.bind (run row12415Orientation.signs 2 0xa154a571) = box12415_5_gram2_run0 :=
  box12415_5_gram2_run0_eq

def box12415_5_gram2 : Tree 12 := .close 2 0xa154a571
private theorem box12415_5_gram2_checked : box12415_5_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box12415_5_gram2_run (by decide +kernel)

private def box12415_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram1_right.bind (run row12415Orientation.signs 10 0x87638753637276a1532121306120321060842153))).map Grid.toRows)
private def box12415_5_gram3_run0 : Option (Grid 12) := box12415_5_gram3_run0Rows.map Grid.ofRows
private theorem box12415_5_gram3_run0_eq : (box12415_5_gram1_right.bind (run row12415Orientation.signs 10 0x87638753637276a1532121306120321060842153)) = box12415_5_gram3_run0 := by decide +kernel

private theorem box12415_5_gram3_run : box12415_5_gram1_right.bind (run row12415Orientation.signs 10 0x87638753637276a1532121306120321060842153) = box12415_5_gram3_run0 :=
  box12415_5_gram3_run0_eq

def box12415_5_gram3 : Tree 12 := .close 10 0x87638753637276a1532121306120321060842153
private theorem box12415_5_gram3_checked : box12415_5_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12415_5_gram3_run (by decide +kernel)

def box12415_5_gram1 : Tree 12 := .split 35 0x86b4b4a9ba94ba6486434320b4a963b4ba94b384ba643241403121304320b4a9ba94ba643241403121304320b4a9ba94ba6432414031213043203210b4a9ba94ba6442532153 1 5 (67827129940648) box12415_5_gram2 box12415_5_gram3
private theorem box12415_5_gram1_checked : box12415_5_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12415_5_gram1_run box12415_5_gram1_left_eq box12415_5_gram1_right_eq box12415_5_gram2_checked box12415_5_gram3_checked

private def box12415_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9ba94b4a998b486b4ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64a062b4a9ba94b4a9ba94ba6486b9b4a9987598b4ba94ba648753))).map Grid.toRows)
private def box12415_5_gram4_run0 : Option (Grid 12) := box12415_5_gram4_run0Rows.map Grid.ofRows
private theorem box12415_5_gram4_run0_eq : (box12415_5_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9ba94b4a998b486b4ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64a062b4a9ba94b4a9ba94ba6486b9b4a9987598b4ba94ba648753)) = box12415_5_gram4_run0 := by decide +kernel

private theorem box12415_5_gram4_run : box12415_5_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9ba94b4a998b486b4ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64a062b4a9ba94b4a9ba94ba6486b9b4a9987598b4ba94ba648753) = box12415_5_gram4_run0 :=
  box12415_5_gram4_run0_eq

private def box12415_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram4_run0 0 0 1 5 (114756288986714) false).map Grid.toRows)
private def box12415_5_gram4_left : Option (Grid 12) := box12415_5_gram4_leftRows.map Grid.ofRows
private theorem box12415_5_gram4_left_eq : splitChild? row12415Orientation.signs box12415_5_gram4_run0 0 0 1 5 (114756288986714) false = box12415_5_gram4_left := by decide +kernel

private def box12415_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram4_run0 0 0 1 5 (114756288986714) true).map Grid.toRows)
private def box12415_5_gram4_right : Option (Grid 12) := box12415_5_gram4_rightRows.map Grid.ofRows
private theorem box12415_5_gram4_right_eq : splitChild? row12415Orientation.signs box12415_5_gram4_run0 0 0 1 5 (114756288986714) true = box12415_5_gram4_right := by decide +kernel

private def box12415_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram4_left.bind (run row12415Orientation.signs 4 0xa87586b46084a541))).map Grid.toRows)
private def box12415_5_gram5_run0 : Option (Grid 12) := box12415_5_gram5_run0Rows.map Grid.ofRows
private theorem box12415_5_gram5_run0_eq : (box12415_5_gram4_left.bind (run row12415Orientation.signs 4 0xa87586b46084a541)) = box12415_5_gram5_run0 := by decide +kernel

private theorem box12415_5_gram5_run : box12415_5_gram4_left.bind (run row12415Orientation.signs 4 0xa87586b46084a541) = box12415_5_gram5_run0 :=
  box12415_5_gram5_run0_eq

private def box12415_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram5_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box12415_5_gram5_left : Option (Grid 12) := box12415_5_gram5_leftRows.map Grid.ofRows
private theorem box12415_5_gram5_left_eq : splitChild? row12415Orientation.signs box12415_5_gram5_run0 0 0 3 5 (-65738790323292) false = box12415_5_gram5_left := by decide +kernel

private def box12415_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram5_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box12415_5_gram5_right : Option (Grid 12) := box12415_5_gram5_rightRows.map Grid.ofRows
private theorem box12415_5_gram5_right_eq : splitChild? row12415Orientation.signs box12415_5_gram5_run0 0 0 3 5 (-65738790323292) true = box12415_5_gram5_right := by decide +kernel

private def box12415_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram5_left.bind (run row12415Orientation.signs 1 0x4253))).map Grid.toRows)
private def box12415_5_gram6_run0 : Option (Grid 12) := box12415_5_gram6_run0Rows.map Grid.ofRows
private theorem box12415_5_gram6_run0_eq : (box12415_5_gram5_left.bind (run row12415Orientation.signs 1 0x4253)) = box12415_5_gram6_run0 := by decide +kernel

private theorem box12415_5_gram6_run : box12415_5_gram5_left.bind (run row12415Orientation.signs 1 0x4253) = box12415_5_gram6_run0 :=
  box12415_5_gram6_run0_eq

private def box12415_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram6_run0 0 0 1 5 (69132184190016) false).map Grid.toRows)
private def box12415_5_gram6_left : Option (Grid 12) := box12415_5_gram6_leftRows.map Grid.ofRows
private theorem box12415_5_gram6_left_eq : splitChild? row12415Orientation.signs box12415_5_gram6_run0 0 0 1 5 (69132184190016) false = box12415_5_gram6_left := by decide +kernel

private def box12415_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram6_run0 0 0 1 5 (69132184190016) true).map Grid.toRows)
private def box12415_5_gram6_right : Option (Grid 12) := box12415_5_gram6_rightRows.map Grid.ofRows
private theorem box12415_5_gram6_right_eq : splitChild? row12415Orientation.signs box12415_5_gram6_run0 0 0 1 5 (69132184190016) true = box12415_5_gram6_right := by decide +kernel

private def box12415_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram6_left.bind (run row12415Orientation.signs 13 0x873171a5879581959875817595a491a451a4a1549154a571a541))).map Grid.toRows)
private def box12415_5_gram7_run0 : Option (Grid 12) := box12415_5_gram7_run0Rows.map Grid.ofRows
private theorem box12415_5_gram7_run0_eq : (box12415_5_gram6_left.bind (run row12415Orientation.signs 13 0x873171a5879581959875817595a491a451a4a1549154a571a541)) = box12415_5_gram7_run0 := by decide +kernel

private theorem box12415_5_gram7_run : box12415_5_gram6_left.bind (run row12415Orientation.signs 13 0x873171a5879581959875817595a491a451a4a1549154a571a541) = box12415_5_gram7_run0 :=
  box12415_5_gram7_run0_eq

def box12415_5_gram7 : Tree 12 := .close 13 0x873171a5879581959875817595a491a451a4a1549154a571a541
private theorem box12415_5_gram7_checked : box12415_5_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_5_gram7_run (by decide +kernel)

private def box12415_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram6_right.bind (run row12415Orientation.signs 1 0x4251))).map Grid.toRows)
private def box12415_5_gram8_run0 : Option (Grid 12) := box12415_5_gram8_run0Rows.map Grid.ofRows
private theorem box12415_5_gram8_run0_eq : (box12415_5_gram6_right.bind (run row12415Orientation.signs 1 0x4251)) = box12415_5_gram8_run0 := by decide +kernel

private theorem box12415_5_gram8_run : box12415_5_gram6_right.bind (run row12415Orientation.signs 1 0x4251) = box12415_5_gram8_run0 :=
  box12415_5_gram8_run0_eq

private def box12415_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram8_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box12415_5_gram8_left : Option (Grid 12) := box12415_5_gram8_leftRows.map Grid.ofRows
private theorem box12415_5_gram8_left_eq : splitChild? row12415Orientation.signs box12415_5_gram8_run0 0 0 3 5 (-89116408366095) false = box12415_5_gram8_left := by decide +kernel

private def box12415_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram8_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box12415_5_gram8_right : Option (Grid 12) := box12415_5_gram8_rightRows.map Grid.ofRows
private theorem box12415_5_gram8_right_eq : splitChild? row12415Orientation.signs box12415_5_gram8_run0 0 0 3 5 (-89116408366095) true = box12415_5_gram8_right := by decide +kernel

private def box12415_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram8_left.bind (run row12415Orientation.signs 32 0x312021a7a2b6b28671867285826586b4ba848273814376a1a87165214321213061203210a8b9b4a961a88176728598b486b4ba846584814376a17681a8718271a86142514321213061203210a8b984b9a875987587532153))).map Grid.toRows)
private def box12415_5_gram9_run0 : Option (Grid 12) := box12415_5_gram9_run0Rows.map Grid.ofRows
private theorem box12415_5_gram9_run0_eq : (box12415_5_gram8_left.bind (run row12415Orientation.signs 32 0x312021a7a2b6b28671867285826586b4ba848273814376a1a87165214321213061203210a8b9b4a961a88176728598b486b4ba846584814376a17681a8718271a86142514321213061203210a8b984b9a875987587532153)) = box12415_5_gram9_run0 := by decide +kernel

private def box12415_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram9_run0.bind (run row12415Orientation.signs 12 0x312021a7a2b6b28671867285826586b4ba848273814376a1))).map Grid.toRows)
private def box12415_5_gram9_run32 : Option (Grid 12) := box12415_5_gram9_run32Rows.map Grid.ofRows
private theorem box12415_5_gram9_run32_eq : (box12415_5_gram9_run0.bind (run row12415Orientation.signs 12 0x312021a7a2b6b28671867285826586b4ba848273814376a1)) = box12415_5_gram9_run32 := by decide +kernel

private theorem box12415_5_gram9_run : box12415_5_gram8_left.bind (run row12415Orientation.signs 44 0x312021a7a2b6b28671867285826586b4ba848273814376a1a87165214321213061203210a8b9b4a961a88176728598b486b4ba846584814376a17681a8718271a86142514321213061203210a8b984b9a875987587532153) = box12415_5_gram9_run32 :=
  run_from_eq row12415Orientation.signs 32 12 0x312021a7a2b6b28671867285826586b4ba848273814376a1a87165214321213061203210a8b9b4a961a88176728598b486b4ba846584814376a17681a8718271a86142514321213061203210a8b984b9a875987587532153 box12415_5_gram9_run0_eq (box12415_5_gram9_run32_eq)

def box12415_5_gram9 : Tree 12 := .close 44 0x312021a7a2b6b28671867285826586b4ba848273814376a1a87165214321213061203210a8b9b4a961a88176728598b486b4ba846584814376a17681a8718271a86142514321213061203210a8b984b9a875987587532153
private theorem box12415_5_gram9_checked : box12415_5_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_5_gram9_run (by decide +kernel)

private def box12415_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram8_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_5_gram10_run0 : Option (Grid 12) := box12415_5_gram10_run0Rows.map Grid.ofRows
private theorem box12415_5_gram10_run0_eq : (box12415_5_gram8_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_5_gram10_run0 := by decide +kernel

private theorem box12415_5_gram10_run : box12415_5_gram8_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_5_gram10_run0 :=
  box12415_5_gram10_run0_eq

private def box12415_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram10_run0 0 0 1 5 (91944236588365) false).map Grid.toRows)
private def box12415_5_gram10_left : Option (Grid 12) := box12415_5_gram10_leftRows.map Grid.ofRows
private theorem box12415_5_gram10_left_eq : splitChild? row12415Orientation.signs box12415_5_gram10_run0 0 0 1 5 (91944236588365) false = box12415_5_gram10_left := by decide +kernel

private def box12415_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram10_run0 0 0 1 5 (91944236588365) true).map Grid.toRows)
private def box12415_5_gram10_right : Option (Grid 12) := box12415_5_gram10_rightRows.map Grid.ofRows
private theorem box12415_5_gram10_right_eq : splitChild? row12415Orientation.signs box12415_5_gram10_run0 0 0 1 5 (91944236588365) true = box12415_5_gram10_right := by decide +kernel

private def box12415_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram10_left.bind (run row12415Orientation.signs 32 0xa086a095a87586b4a0845062605265a1a5719051a5419031803161806150a8b984b961a8a875987586b495a491a4ba8465846084a154718381538143a57140314310a8b984b9a8759875817595a4915461547153a5714051a5415031))).map Grid.toRows)
private def box12415_5_gram11_run0 : Option (Grid 12) := box12415_5_gram11_run0Rows.map Grid.ofRows
private theorem box12415_5_gram11_run0_eq : (box12415_5_gram10_left.bind (run row12415Orientation.signs 32 0xa086a095a87586b4a0845062605265a1a5719051a5419031803161806150a8b984b961a8a875987586b495a491a4ba8465846084a154718381538143a57140314310a8b984b9a8759875817595a4915461547153a5714051a5415031)) = box12415_5_gram11_run0 := by decide +kernel

private def box12415_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram11_run0.bind (run row12415Orientation.signs 14 0xa086a095a87586b4a0845062605265a1a5719051a541903180316180))).map Grid.toRows)
private def box12415_5_gram11_run32 : Option (Grid 12) := box12415_5_gram11_run32Rows.map Grid.ofRows
private theorem box12415_5_gram11_run32_eq : (box12415_5_gram11_run0.bind (run row12415Orientation.signs 14 0xa086a095a87586b4a0845062605265a1a5719051a541903180316180)) = box12415_5_gram11_run32 := by decide +kernel

private theorem box12415_5_gram11_run : box12415_5_gram10_left.bind (run row12415Orientation.signs 46 0xa086a095a87586b4a0845062605265a1a5719051a5419031803161806150a8b984b961a8a875987586b495a491a4ba8465846084a154718381538143a57140314310a8b984b9a8759875817595a4915461547153a5714051a5415031) = box12415_5_gram11_run32 :=
  run_from_eq row12415Orientation.signs 32 14 0xa086a095a87586b4a0845062605265a1a5719051a5419031803161806150a8b984b961a8a875987586b495a491a4ba8465846084a154718381538143a57140314310a8b984b9a8759875817595a4915461547153a5714051a5415031 box12415_5_gram11_run0_eq (box12415_5_gram11_run32_eq)

def box12415_5_gram11 : Tree 12 := .close 46 0xa086a095a87586b4a0845062605265a1a5719051a5419031803161806150a8b984b961a8a875987586b495a491a4ba8465846084a154718381538143a57140314310a8b984b9a8759875817595a4915461547153a5714051a5415031
private theorem box12415_5_gram11_checked : box12415_5_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12415_5_gram11_run (by decide +kernel)

private def box12415_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram10_right.bind (run row12415Orientation.signs 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251))).map Grid.toRows)
private def box12415_5_gram12_run0 : Option (Grid 12) := box12415_5_gram12_run0Rows.map Grid.ofRows
private theorem box12415_5_gram12_run0_eq : (box12415_5_gram10_right.bind (run row12415Orientation.signs 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251)) = box12415_5_gram12_run0 := by decide +kernel

private theorem box12415_5_gram12_run : box12415_5_gram10_right.bind (run row12415Orientation.signs 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251) = box12415_5_gram12_run0 :=
  box12415_5_gram12_run0_eq

def box12415_5_gram12 : Tree 12 := .close 29 0x605260424251654140314321502121306120321042b62154b2432130321042b6b384b2434251432121303210b384425143212130321021534251
private theorem box12415_5_gram12_checked : box12415_5_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12415_5_gram12_run (by decide +kernel)

def box12415_5_gram10 : Tree 12 := .split 1 0x8753 1 5 (91944236588365) box12415_5_gram11 box12415_5_gram12
private theorem box12415_5_gram10_checked : box12415_5_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_5_gram10_run box12415_5_gram10_left_eq box12415_5_gram10_right_eq box12415_5_gram11_checked box12415_5_gram12_checked

def box12415_5_gram8 : Tree 12 := .split 1 0x4251 3 5 (-89116408366095) box12415_5_gram9 box12415_5_gram10
private theorem box12415_5_gram8_checked : box12415_5_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_5_gram8_run box12415_5_gram8_left_eq box12415_5_gram8_right_eq box12415_5_gram9_checked box12415_5_gram10_checked

def box12415_5_gram6 : Tree 12 := .split 1 0x4253 1 5 (69132184190016) box12415_5_gram7 box12415_5_gram8
private theorem box12415_5_gram6_checked : box12415_5_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box12415_5_gram6_run box12415_5_gram6_left_eq box12415_5_gram6_right_eq box12415_5_gram7_checked box12415_5_gram8_checked

private def box12415_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram5_right.bind (run row12415Orientation.signs 22 0x5387875353878753538787535387875353878753538787535387875353878753538787535387875353878753))).map Grid.toRows)
private def box12415_5_gram13_run0 : Option (Grid 12) := box12415_5_gram13_run0Rows.map Grid.ofRows
private theorem box12415_5_gram13_run0_eq : (box12415_5_gram5_right.bind (run row12415Orientation.signs 22 0x5387875353878753538787535387875353878753538787535387875353878753538787535387875353878753)) = box12415_5_gram13_run0 := by decide +kernel

private theorem box12415_5_gram13_run : box12415_5_gram5_right.bind (run row12415Orientation.signs 22 0x5387875353878753538787535387875353878753538787535387875353878753538787535387875353878753) = box12415_5_gram13_run0 :=
  box12415_5_gram13_run0_eq

private def box12415_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram13_run0 0 0 1 5 (70882265258521) false).map Grid.toRows)
private def box12415_5_gram13_left : Option (Grid 12) := box12415_5_gram13_leftRows.map Grid.ofRows
private theorem box12415_5_gram13_left_eq : splitChild? row12415Orientation.signs box12415_5_gram13_run0 0 0 1 5 (70882265258521) false = box12415_5_gram13_left := by decide +kernel

private def box12415_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram13_run0 0 0 1 5 (70882265258521) true).map Grid.toRows)
private def box12415_5_gram13_right : Option (Grid 12) := box12415_5_gram13_rightRows.map Grid.ofRows
private theorem box12415_5_gram13_right_eq : splitChild? row12415Orientation.signs box12415_5_gram13_run0 0 0 1 5 (70882265258521) true = box12415_5_gram13_right := by decide +kernel

private def box12415_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram13_left.bind (run row12415Orientation.signs 8 0x4031431043a5a375a5714051a5415031))).map Grid.toRows)
private def box12415_5_gram14_run0 : Option (Grid 12) := box12415_5_gram14_run0Rows.map Grid.ofRows
private theorem box12415_5_gram14_run0_eq : (box12415_5_gram13_left.bind (run row12415Orientation.signs 8 0x4031431043a5a375a5714051a5415031)) = box12415_5_gram14_run0 := by decide +kernel

private theorem box12415_5_gram14_run : box12415_5_gram13_left.bind (run row12415Orientation.signs 8 0x4031431043a5a375a5714051a5415031) = box12415_5_gram14_run0 :=
  box12415_5_gram14_run0_eq

def box12415_5_gram14 : Tree 12 := .close 8 0x4031431043a5a375a5714051a5415031
private theorem box12415_5_gram14_checked : box12415_5_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12415_5_gram14_run (by decide +kernel)

private def box12415_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram13_right.bind (run row12415Orientation.signs 32 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154875381537153b4a95387ba94ba8487537081a871a57140313270b4a953878175ba84a154875381537153705343817081a871a571503153878175875381537153))).map Grid.toRows)
private def box12415_5_gram15_run0 : Option (Grid 12) := box12415_5_gram15_run0Rows.map Grid.ofRows
private theorem box12415_5_gram15_run0_eq : (box12415_5_gram13_right.bind (run row12415Orientation.signs 32 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154875381537153b4a95387ba94ba8487537081a871a57140313270b4a953878175ba84a154875381537153705343817081a871a571503153878175875381537153)) = box12415_5_gram15_run0 := by decide +kernel

private def box12415_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram15_run0.bind (run row12415Orientation.signs 32 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154))).map Grid.toRows)
private def box12415_5_gram15_run32 : Option (Grid 12) := box12415_5_gram15_run32Rows.map Grid.ofRows
private theorem box12415_5_gram15_run32_eq : (box12415_5_gram15_run0.bind (run row12415Orientation.signs 32 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154)) = box12415_5_gram15_run32 := by decide +kernel

private def box12415_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram15_run32.bind (run row12415Orientation.signs 32 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a871827140312130))).map Grid.toRows)
private def box12415_5_gram15_run64 : Option (Grid 12) := box12415_5_gram15_run64Rows.map Grid.ofRows
private theorem box12415_5_gram15_run64_eq : (box12415_5_gram15_run32.bind (run row12415Orientation.signs 32 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a871827140312130)) = box12415_5_gram15_run64 := by decide +kernel

private def box12415_5_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram15_run64.bind (run row12415Orientation.signs 27 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b286))).map Grid.toRows)
private def box12415_5_gram15_run96 : Option (Grid 12) := box12415_5_gram15_run96Rows.map Grid.ofRows
private theorem box12415_5_gram15_run96_eq : (box12415_5_gram15_run64.bind (run row12415Orientation.signs 27 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b286)) = box12415_5_gram15_run96 := by decide +kernel

private theorem box12415_5_gram15_run : box12415_5_gram13_right.bind (run row12415Orientation.signs 123 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154875381537153b4a95387ba94ba8487537081a871a57140313270b4a953878175ba84a154875381537153705343817081a871a571503153878175875381537153) = box12415_5_gram15_run96 :=
  run_from_eq row12415Orientation.signs 32 91 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154875381537153b4a95387ba94ba8487537081a871a57140313270b4a953878175ba84a154875381537153705343817081a871a571503153878175875381537153 box12415_5_gram15_run0_eq (run_from_eq row12415Orientation.signs 32 59 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154 box12415_5_gram15_run32_eq (run_from_eq row12415Orientation.signs 32 27 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a871827140312130 box12415_5_gram15_run64_eq (box12415_5_gram15_run96_eq)))

def box12415_5_gram15 : Tree 12 := .close 123 0xa1626152a271a261652121306120321061a86587a8b486b4ba942154814376a1a871762161802130612043103210b4a961a842b6b28640868175a8b486b4ba94ba84215471538143a871a27182714031213043103210b4a9538742b6b286408686b4ba94ba842154875371538143a8718271403121304310b4a9538742b6b28640868175a8b486b4ba94ba84a154875381537153a871a57182714031327021304310a8b9b4a953874086817598b486b4ba94ba84a154875381537153b4a95387ba94ba8487537081a871a57140313270b4a953878175ba84a154875381537153705343817081a871a571503153878175875381537153
private theorem box12415_5_gram15_checked : box12415_5_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12415_5_gram15_run (by decide +kernel)

def box12415_5_gram13 : Tree 12 := .split 22 0x5387875353878753538787535387875353878753538787535387875353878753538787535387875353878753 1 5 (70882265258521) box12415_5_gram14 box12415_5_gram15
private theorem box12415_5_gram13_checked : box12415_5_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12415_5_gram13_run box12415_5_gram13_left_eq box12415_5_gram13_right_eq box12415_5_gram14_checked box12415_5_gram15_checked

def box12415_5_gram5 : Tree 12 := .split 4 0xa87586b46084a541 3 5 (-65738790323292) box12415_5_gram6 box12415_5_gram13
private theorem box12415_5_gram5_checked : box12415_5_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12415_5_gram5_run box12415_5_gram5_left_eq box12415_5_gram5_right_eq box12415_5_gram6_checked box12415_5_gram13_checked

private def box12415_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram4_right.bind (run row12415Orientation.signs 5 0x32102130321021756084))).map Grid.toRows)
private def box12415_5_gram16_run0 : Option (Grid 12) := box12415_5_gram16_run0Rows.map Grid.ofRows
private theorem box12415_5_gram16_run0_eq : (box12415_5_gram4_right.bind (run row12415Orientation.signs 5 0x32102130321021756084)) = box12415_5_gram16_run0 := by decide +kernel

private theorem box12415_5_gram16_run : box12415_5_gram4_right.bind (run row12415Orientation.signs 5 0x32102130321021756084) = box12415_5_gram16_run0 :=
  box12415_5_gram16_run0_eq

private def box12415_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram16_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box12415_5_gram16_left : Option (Grid 12) := box12415_5_gram16_leftRows.map Grid.ofRows
private theorem box12415_5_gram16_left_eq : splitChild? row12415Orientation.signs box12415_5_gram16_run0 0 0 3 5 (-65738790323292) false = box12415_5_gram16_left := by decide +kernel

private def box12415_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_5_gram16_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box12415_5_gram16_right : Option (Grid 12) := box12415_5_gram16_rightRows.map Grid.ofRows
private theorem box12415_5_gram16_right_eq : splitChild? row12415Orientation.signs box12415_5_gram16_run0 0 0 3 5 (-65738790323292) true = box12415_5_gram16_right := by decide +kernel

private def box12415_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram16_left.bind (run row12415Orientation.signs 16 0x6052604242614251654140314321602150214021213061203210425321535132))).map Grid.toRows)
private def box12415_5_gram17_run0 : Option (Grid 12) := box12415_5_gram17_run0Rows.map Grid.ofRows
private theorem box12415_5_gram17_run0_eq : (box12415_5_gram16_left.bind (run row12415Orientation.signs 16 0x6052604242614251654140314321602150214021213061203210425321535132)) = box12415_5_gram17_run0 := by decide +kernel

private theorem box12415_5_gram17_run : box12415_5_gram16_left.bind (run row12415Orientation.signs 16 0x6052604242614251654140314321602150214021213061203210425321535132) = box12415_5_gram17_run0 :=
  box12415_5_gram17_run0_eq

def box12415_5_gram17 : Tree 12 := .close 16 0x6052604242614251654140314321602150214021213061203210425321535132
private theorem box12415_5_gram17_checked : box12415_5_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_5_gram17_run (by decide +kernel)

private def box12415_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_5_gram16_right.bind (run row12415Orientation.signs 17 0x615251326571654176212130612032106184215481535132538742b6b28682738753))).map Grid.toRows)
private def box12415_5_gram18_run0 : Option (Grid 12) := box12415_5_gram18_run0Rows.map Grid.ofRows
private theorem box12415_5_gram18_run0_eq : (box12415_5_gram16_right.bind (run row12415Orientation.signs 17 0x615251326571654176212130612032106184215481535132538742b6b28682738753)) = box12415_5_gram18_run0 := by decide +kernel

private theorem box12415_5_gram18_run : box12415_5_gram16_right.bind (run row12415Orientation.signs 17 0x615251326571654176212130612032106184215481535132538742b6b28682738753) = box12415_5_gram18_run0 :=
  box12415_5_gram18_run0_eq

def box12415_5_gram18 : Tree 12 := .close 17 0x615251326571654176212130612032106184215481535132538742b6b28682738753
private theorem box12415_5_gram18_checked : box12415_5_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box12415_5_gram18_run (by decide +kernel)

def box12415_5_gram16 : Tree 12 := .split 5 0x32102130321021756084 3 5 (-65738790323292) box12415_5_gram17 box12415_5_gram18
private theorem box12415_5_gram16_checked : box12415_5_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_5_gram16_run box12415_5_gram16_left_eq box12415_5_gram16_right_eq box12415_5_gram17_checked box12415_5_gram18_checked

def box12415_5_gram4 : Tree 12 := .split 32 0xb4a9ba94b4a998b486b4ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64a062b4a9ba94b4a9ba94ba6486b9b4a9987598b4ba94ba648753 1 5 (114756288986714) box12415_5_gram5 box12415_5_gram16
private theorem box12415_5_gram4_checked : box12415_5_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_5_gram4_run box12415_5_gram4_left_eq box12415_5_gram4_right_eq box12415_5_gram5_checked box12415_5_gram16_checked

def box12415_5_gram0 : Tree 12 := .split 22 0x96bab4a9ba94b4a9ba94ba64b4a9ba94ba64814340312130b4a93270ba6443817081b4a961a4814363724381 3 5 (-112494026408898) box12415_5_gram1 box12415_5_gram4
private theorem box12415_5_gram0_checked : box12415_5_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_5_start = true :=
  Tree.checkToFrom_split_eq box12415_5_gram0_run box12415_5_gram0_left_eq box12415_5_gram0_right_eq box12415_5_gram1_checked box12415_5_gram4_checked

def box12415_5 : CoherenceTree 12 := .box box12415_5_gram0

theorem box12415_5_checked : box12415_5.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12415_5_gram0)
    box12415_5_start_eq box12415_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
