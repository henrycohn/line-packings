module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_14_gram49_run : box30597_14_gram48_left.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram48_left :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram48_left

private def box30597_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram48_left 0 0 1 2 (139786699120541) false).map Grid.toRows)
private def box30597_14_gram49_left : Option (Grid 12) := box30597_14_gram49_leftRows.map Grid.ofRows
private theorem box30597_14_gram49_left_eq : splitChild? row30597Orientation.signs box30597_14_gram48_left 0 0 1 2 (139786699120541) false = box30597_14_gram49_left := by decide +kernel

private def box30597_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram48_left 0 0 1 2 (139786699120541) true).map Grid.toRows)
private def box30597_14_gram49_right : Option (Grid 12) := box30597_14_gram49_rightRows.map Grid.ofRows
private theorem box30597_14_gram49_right_eq : splitChild? row30597Orientation.signs box30597_14_gram48_left 0 0 1 2 (139786699120541) true = box30597_14_gram49_right := by decide +kernel

private def box30597_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram49_left.bind (run row30597Orientation.signs 3 0x645254717152))).map Grid.toRows)
private def box30597_14_gram50_run0 : Option (Grid 12) := box30597_14_gram50_run0Rows.map Grid.ofRows
private theorem box30597_14_gram50_run0_eq : (box30597_14_gram49_left.bind (run row30597Orientation.signs 3 0x645254717152)) = box30597_14_gram50_run0 := by decide +kernel

private theorem box30597_14_gram50_run : box30597_14_gram49_left.bind (run row30597Orientation.signs 3 0x645254717152) = box30597_14_gram50_run0 :=
  box30597_14_gram50_run0_eq

private def box30597_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram50_run0 0 0 1 10 (161886910143489) false).map Grid.toRows)
private def box30597_14_gram50_left : Option (Grid 12) := box30597_14_gram50_leftRows.map Grid.ofRows
private theorem box30597_14_gram50_left_eq : splitChild? row30597Orientation.signs box30597_14_gram50_run0 0 0 1 10 (161886910143489) false = box30597_14_gram50_left := by decide +kernel

private def box30597_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram50_run0 0 0 1 10 (161886910143489) true).map Grid.toRows)
private def box30597_14_gram50_right : Option (Grid 12) := box30597_14_gram50_rightRows.map Grid.ofRows
private theorem box30597_14_gram50_right_eq : splitChild? row30597Orientation.signs box30597_14_gram50_run0 0 0 1 10 (161886910143489) true = box30597_14_gram50_right := by decide +kernel

private theorem box30597_14_gram51_run : box30597_14_gram50_left.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram50_left :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram50_left

private def box30597_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram50_left 0 0 1 2 (126001360331785) false).map Grid.toRows)
private def box30597_14_gram51_left : Option (Grid 12) := box30597_14_gram51_leftRows.map Grid.ofRows
private theorem box30597_14_gram51_left_eq : splitChild? row30597Orientation.signs box30597_14_gram50_left 0 0 1 2 (126001360331785) false = box30597_14_gram51_left := by decide +kernel

private def box30597_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram50_left 0 0 1 2 (126001360331785) true).map Grid.toRows)
private def box30597_14_gram51_right : Option (Grid 12) := box30597_14_gram51_rightRows.map Grid.ofRows
private theorem box30597_14_gram51_right_eq : splitChild? row30597Orientation.signs box30597_14_gram50_left 0 0 1 2 (126001360331785) true = box30597_14_gram51_right := by decide +kernel

private def box30597_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram51_left.bind (run row30597Orientation.signs 23 0x97647354b1a2b261a42153203120407664754275b1a2547163703270a475a7627152615270526052a251a6215021))).map Grid.toRows)
private def box30597_14_gram52_run0 : Option (Grid 12) := box30597_14_gram52_run0Rows.map Grid.ofRows
private theorem box30597_14_gram52_run0_eq : (box30597_14_gram51_left.bind (run row30597Orientation.signs 23 0x97647354b1a2b261a42153203120407664754275b1a2547163703270a475a7627152615270526052a251a6215021)) = box30597_14_gram52_run0 := by decide +kernel

private theorem box30597_14_gram52_run : box30597_14_gram51_left.bind (run row30597Orientation.signs 23 0x97647354b1a2b261a42153203120407664754275b1a2547163703270a475a7627152615270526052a251a6215021) = box30597_14_gram52_run0 :=
  box30597_14_gram52_run0_eq

private def box30597_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram52_run0 0 0 1 10 (153979824876986) false).map Grid.toRows)
private def box30597_14_gram52_left : Option (Grid 12) := box30597_14_gram52_leftRows.map Grid.ofRows
private theorem box30597_14_gram52_left_eq : splitChild? row30597Orientation.signs box30597_14_gram52_run0 0 0 1 10 (153979824876986) false = box30597_14_gram52_left := by decide +kernel

private def box30597_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram52_run0 0 0 1 10 (153979824876986) true).map Grid.toRows)
private def box30597_14_gram52_right : Option (Grid 12) := box30597_14_gram52_rightRows.map Grid.ofRows
private theorem box30597_14_gram52_right_eq : splitChild? row30597Orientation.signs box30597_14_gram52_run0 0 0 1 10 (153979824876986) true = box30597_14_gram52_right := by decide +kernel

private def box30597_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram52_left.bind (run row30597Orientation.signs 25 0x10747052504140b9904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421))).map Grid.toRows)
private def box30597_14_gram53_run0 : Option (Grid 12) := box30597_14_gram53_run0Rows.map Grid.ofRows
private theorem box30597_14_gram53_run0_eq : (box30597_14_gram52_left.bind (run row30597Orientation.signs 25 0x10747052504140b9904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421)) = box30597_14_gram53_run0 := by decide +kernel

private theorem box30597_14_gram53_run : box30597_14_gram52_left.bind (run row30597Orientation.signs 25 0x10747052504140b9904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421) = box30597_14_gram53_run0 :=
  box30597_14_gram53_run0_eq

def box30597_14_gram53 : Tree 12 := .close 25 0x10747052504140b9904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421
private theorem box30597_14_gram53_checked : box30597_14_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram53_run (by decide +kernel)

private def box30597_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram52_right.bind (run row30597Orientation.signs 32 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9b093b4a2b1a263b1b361b261b061903163213160635091b7b1a263b1b761b261b32153707354b1a2b261537061a5a6757354b1a2b261a751a451a251a6215370))).map Grid.toRows)
private def box30597_14_gram54_run0 : Option (Grid 12) := box30597_14_gram54_run0Rows.map Grid.ofRows
private theorem box30597_14_gram54_run0_eq : (box30597_14_gram52_right.bind (run row30597Orientation.signs 32 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9b093b4a2b1a263b1b361b261b061903163213160635091b7b1a263b1b761b261b32153707354b1a2b261537061a5a6757354b1a2b261a751a451a251a6215370)) = box30597_14_gram54_run0 := by decide +kernel

private def box30597_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram54_run0.bind (run row30597Orientation.signs 17 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9))).map Grid.toRows)
private def box30597_14_gram54_run32 : Option (Grid 12) := box30597_14_gram54_run32Rows.map Grid.ofRows
private theorem box30597_14_gram54_run32_eq : (box30597_14_gram54_run0.bind (run row30597Orientation.signs 17 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9)) = box30597_14_gram54_run32 := by decide +kernel

private theorem box30597_14_gram54_run : box30597_14_gram52_right.bind (run row30597Orientation.signs 49 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9b093b4a2b1a263b1b361b261b061903163213160635091b7b1a263b1b761b261b32153707354b1a2b261537061a5a6757354b1a2b261a751a451a251a6215370) = box30597_14_gram54_run32 :=
  run_from_eq row30597Orientation.signs 32 17 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9b093b4a2b1a263b1b361b261b061903163213160635091b7b1a263b1b761b261b32153707354b1a2b261537061a5a6757354b1a2b261a751a451a251a6215370 box30597_14_gram54_run0_eq (box30597_14_gram54_run32_eq)

def box30597_14_gram54 : Tree 12 := .close 49 0x4120421040b990b797b4b093b4a2b761b361b261b061b43190316321b160316043b9b093b4a2b1a263b1b361b261b061903163213160635091b7b1a263b1b761b261b32153707354b1a2b261537061a5a6757354b1a2b261a751a451a251a6215370
private theorem box30597_14_gram54_checked : box30597_14_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram54_run (by decide +kernel)

def box30597_14_gram52 : Tree 12 := .split 23 0x97647354b1a2b261a42153203120407664754275b1a2547163703270a475a7627152615270526052a251a6215021 1 10 (153979824876986) box30597_14_gram53 box30597_14_gram54
private theorem box30597_14_gram52_checked : box30597_14_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram52_run box30597_14_gram52_left_eq box30597_14_gram52_right_eq box30597_14_gram53_checked box30597_14_gram54_checked

private def box30597_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram51_right.bind (run row30597Orientation.signs 32 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3709764735453703120647573545471a75153703270732053207152615270526052a05150213210))).map Grid.toRows)
private def box30597_14_gram55_run0 : Option (Grid 12) := box30597_14_gram55_run0Rows.map Grid.ofRows
private theorem box30597_14_gram55_run0_eq : (box30597_14_gram51_right.bind (run row30597Orientation.signs 32 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3709764735453703120647573545471a75153703270732053207152615270526052a05150213210)) = box30597_14_gram55_run0 := by decide +kernel

private def box30597_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram55_run0.bind (run row30597Orientation.signs 6 0x73a8a37073a8a37073a8a370))).map Grid.toRows)
private def box30597_14_gram55_run32 : Option (Grid 12) := box30597_14_gram55_run32Rows.map Grid.ofRows
private theorem box30597_14_gram55_run32_eq : (box30597_14_gram55_run0.bind (run row30597Orientation.signs 6 0x73a8a37073a8a37073a8a370)) = box30597_14_gram55_run32 := by decide +kernel

private theorem box30597_14_gram55_run : box30597_14_gram51_right.bind (run row30597Orientation.signs 38 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3709764735453703120647573545471a75153703270732053207152615270526052a05150213210) = box30597_14_gram55_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3709764735453703120647573545471a75153703270732053207152615270526052a05150213210 box30597_14_gram55_run0_eq (box30597_14_gram55_run32_eq)

private def box30597_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram55_run32 0 0 1 10 (153979824876986) false).map Grid.toRows)
private def box30597_14_gram55_left : Option (Grid 12) := box30597_14_gram55_leftRows.map Grid.ofRows
private theorem box30597_14_gram55_left_eq : splitChild? row30597Orientation.signs box30597_14_gram55_run32 0 0 1 10 (153979824876986) false = box30597_14_gram55_left := by decide +kernel

private def box30597_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram55_run32 0 0 1 10 (153979824876986) true).map Grid.toRows)
private def box30597_14_gram55_right : Option (Grid 12) := box30597_14_gram55_rightRows.map Grid.ofRows
private theorem box30597_14_gram55_right_eq : splitChild? row30597Orientation.signs box30597_14_gram55_run32 0 0 1 10 (153979824876986) true = box30597_14_gram55_right := by decide +kernel

private def box30597_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram55_left.bind (run row30597Orientation.signs 32 0xb093b0a2b361b261a261a0619031a6b06370b1603160913073a8a0b6b09363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370))).map Grid.toRows)
private def box30597_14_gram56_run0 : Option (Grid 12) := box30597_14_gram56_run0Rows.map Grid.ofRows
private theorem box30597_14_gram56_run0_eq : (box30597_14_gram55_left.bind (run row30597Orientation.signs 32 0xb093b0a2b361b261a261a0619031a6b06370b1603160913073a8a0b6b09363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370)) = box30597_14_gram56_run0 := by decide +kernel

private def box30597_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram56_run0.bind (run row30597Orientation.signs 5 0xb093b0a2b361b261a261))).map Grid.toRows)
private def box30597_14_gram56_run32 : Option (Grid 12) := box30597_14_gram56_run32Rows.map Grid.ofRows
private theorem box30597_14_gram56_run32_eq : (box30597_14_gram56_run0.bind (run row30597Orientation.signs 5 0xb093b0a2b361b261a261)) = box30597_14_gram56_run32 := by decide +kernel

private theorem box30597_14_gram56_run : box30597_14_gram55_left.bind (run row30597Orientation.signs 37 0xb093b0a2b361b261a261a0619031a6b06370b1603160913073a8a0b6b09363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370) = box30597_14_gram56_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb093b0a2b361b261a261a0619031a6b06370b1603160913073a8a0b6b09363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370 box30597_14_gram56_run0_eq (box30597_14_gram56_run32_eq)

def box30597_14_gram56 : Tree 12 := .close 37 0xb093b0a2b361b261a261a0619031a6b06370b1603160913073a8a0b6b09363b1b3619031a37063707360316073a891b763b1b761b361b061a370637073a8b1a2a751a251a051a621a370
private theorem box30597_14_gram56_checked : box30597_14_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram56_run (by decide +kernel)

private def box30597_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram55_right.bind (run row30597Orientation.signs 32 0xb0a6a675b093b361a0619031a6b0a780b160316091b3b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251a051a621))).map Grid.toRows)
private def box30597_14_gram57_run0 : Option (Grid 12) := box30597_14_gram57_run0Rows.map Grid.ofRows
private theorem box30597_14_gram57_run0_eq : (box30597_14_gram55_right.bind (run row30597Orientation.signs 32 0xb0a6a675b093b361a0619031a6b0a780b160316091b3b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251a051a621)) = box30597_14_gram57_run0 := by decide +kernel

private def box30597_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram57_run0.bind (run row30597Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box30597_14_gram57_run32 : Option (Grid 12) := box30597_14_gram57_run32Rows.map Grid.ofRows
private theorem box30597_14_gram57_run32_eq : (box30597_14_gram57_run0.bind (run row30597Orientation.signs 1 0xb0a6)) = box30597_14_gram57_run32 := by decide +kernel

private theorem box30597_14_gram57_run : box30597_14_gram55_right.bind (run row30597Orientation.signs 33 0xb0a6a675b093b361a0619031a6b0a780b160316091b3b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251a051a621) = box30597_14_gram57_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xb0a6a675b093b361a0619031a6b0a780b160316091b3b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251a051a621 box30597_14_gram57_run0_eq (box30597_14_gram57_run32_eq)

def box30597_14_gram57 : Tree 12 := .close 33 0xb0a6a675b093b361a0619031a6b0a780b160316091b3b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251a051a621
private theorem box30597_14_gram57_checked : box30597_14_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram57_run (by decide +kernel)

def box30597_14_gram55 : Tree 12 := .split 38 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a3709764735453703120647573545471a75153703270732053207152615270526052a05150213210 1 10 (153979824876986) box30597_14_gram56 box30597_14_gram57
private theorem box30597_14_gram55_checked : box30597_14_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram55_run box30597_14_gram55_left_eq box30597_14_gram55_right_eq box30597_14_gram56_checked box30597_14_gram57_checked

def box30597_14_gram51 : Tree 12 := .split 0 0x0 1 2 (126001360331785) box30597_14_gram52 box30597_14_gram55
private theorem box30597_14_gram51_checked : box30597_14_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram51_run box30597_14_gram51_left_eq box30597_14_gram51_right_eq box30597_14_gram52_checked box30597_14_gram55_checked

private theorem box30597_14_gram58_run : box30597_14_gram50_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram50_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram50_right

private def box30597_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram50_right 0 0 1 2 (126001360331785) false).map Grid.toRows)
private def box30597_14_gram58_left : Option (Grid 12) := box30597_14_gram58_leftRows.map Grid.ofRows
private theorem box30597_14_gram58_left_eq : splitChild? row30597Orientation.signs box30597_14_gram50_right 0 0 1 2 (126001360331785) false = box30597_14_gram58_left := by decide +kernel

private def box30597_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram50_right 0 0 1 2 (126001360331785) true).map Grid.toRows)
private def box30597_14_gram58_right : Option (Grid 12) := box30597_14_gram58_rightRows.map Grid.ofRows
private theorem box30597_14_gram58_right_eq : splitChild? row30597Orientation.signs box30597_14_gram50_right 0 0 1 2 (126001360331785) true = box30597_14_gram58_right := by decide +kernel

private def box30597_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram58_left.bind (run row30597Orientation.signs 16 0x9764a32053203120647542755471637032707152615270526052a251a0515021))).map Grid.toRows)
private def box30597_14_gram59_run0 : Option (Grid 12) := box30597_14_gram59_run0Rows.map Grid.ofRows
private theorem box30597_14_gram59_run0_eq : (box30597_14_gram58_left.bind (run row30597Orientation.signs 16 0x9764a32053203120647542755471637032707152615270526052a251a0515021)) = box30597_14_gram59_run0 := by decide +kernel

private theorem box30597_14_gram59_run : box30597_14_gram58_left.bind (run row30597Orientation.signs 16 0x9764a32053203120647542755471637032707152615270526052a251a0515021) = box30597_14_gram59_run0 :=
  box30597_14_gram59_run0_eq

private def box30597_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram59_run0 0 0 1 10 (169793995409992) false).map Grid.toRows)
private def box30597_14_gram59_left : Option (Grid 12) := box30597_14_gram59_leftRows.map Grid.ofRows
private theorem box30597_14_gram59_left_eq : splitChild? row30597Orientation.signs box30597_14_gram59_run0 0 0 1 10 (169793995409992) false = box30597_14_gram59_left := by decide +kernel

private def box30597_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram59_run0 0 0 1 10 (169793995409992) true).map Grid.toRows)
private def box30597_14_gram59_right : Option (Grid 12) := box30597_14_gram59_rightRows.map Grid.ofRows
private theorem box30597_14_gram59_right_eq : splitChild? row30597Orientation.signs box30597_14_gram59_run0 0 0 1 10 (169793995409992) true = box30597_14_gram59_right := by decide +kernel

private def box30597_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram59_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b086706370b16031607354b093806363b1b3615341903186706370316073a891b7806363b1b761a321632131606350b1a263b1b261b32153707354b1a2b261b1a2a751a251a051a621))).map Grid.toRows)
private def box30597_14_gram60_run0 : Option (Grid 12) := box30597_14_gram60_run0Rows.map Grid.ofRows
private theorem box30597_14_gram60_run0_eq : (box30597_14_gram59_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b086706370b16031607354b093806363b1b3615341903186706370316073a891b7806363b1b761a321632131606350b1a263b1b261b32153707354b1a2b261b1a2a751a251a051a621)) = box30597_14_gram60_run0 := by decide +kernel

private def box30597_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram60_run0.bind (run row30597Orientation.signs 9 0x70a8a765806363b1a6b086706370b1603160))).map Grid.toRows)
private def box30597_14_gram60_run32 : Option (Grid 12) := box30597_14_gram60_run32Rows.map Grid.ofRows
private theorem box30597_14_gram60_run32_eq : (box30597_14_gram60_run0.bind (run row30597Orientation.signs 9 0x70a8a765806363b1a6b086706370b1603160)) = box30597_14_gram60_run32 := by decide +kernel

private theorem box30597_14_gram60_run : box30597_14_gram59_left.bind (run row30597Orientation.signs 41 0x70a8a765806363b1a6b086706370b16031607354b093806363b1b3615341903186706370316073a891b7806363b1b761a321632131606350b1a263b1b261b32153707354b1a2b261b1a2a751a251a051a621) = box30597_14_gram60_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0x70a8a765806363b1a6b086706370b16031607354b093806363b1b3615341903186706370316073a891b7806363b1b761a321632131606350b1a263b1b261b32153707354b1a2b261b1a2a751a251a051a621 box30597_14_gram60_run0_eq (box30597_14_gram60_run32_eq)

def box30597_14_gram60 : Tree 12 := .close 41 0x70a8a765806363b1a6b086706370b16031607354b093806363b1b3615341903186706370316073a891b7806363b1b761a321632131606350b1a263b1b261b32153707354b1a2b261b1a2a751a251a051a621
private theorem box30597_14_gram60_checked : box30597_14_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram60_run (by decide +kernel)

private def box30597_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram59_right.bind (run row30597Orientation.signs 32 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063b1a263b1b761b2619031a37063707360316073a8b1a263b1b2616321b370a370635073a8b1a2b761b261b0615370a32073a8b1a2a762a751a451a251a051a621))).map Grid.toRows)
private def box30597_14_gram61_run0 : Option (Grid 12) := box30597_14_gram61_run0Rows.map Grid.ofRows
private theorem box30597_14_gram61_run0_eq : (box30597_14_gram59_right.bind (run row30597Orientation.signs 32 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063b1a263b1b761b2619031a37063707360316073a8b1a263b1b2616321b370a370635073a8b1a2b761b261b0615370a32073a8b1a2a762a751a451a251a051a621)) = box30597_14_gram61_run0 := by decide +kernel

private def box30597_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram61_run0.bind (run row30597Orientation.signs 32 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063))).map Grid.toRows)
private def box30597_14_gram61_run32 : Option (Grid 12) := box30597_14_gram61_run32Rows.map Grid.ofRows
private theorem box30597_14_gram61_run32_eq : (box30597_14_gram61_run0.bind (run row30597Orientation.signs 32 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063)) = box30597_14_gram61_run32 := by decide +kernel

private def box30597_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram61_run32.bind (run row30597Orientation.signs 10 0xa740a42040b970a8a0b64076a675a76590b3b093))).map Grid.toRows)
private def box30597_14_gram61_run64 : Option (Grid 12) := box30597_14_gram61_run64Rows.map Grid.ofRows
private theorem box30597_14_gram61_run64_eq : (box30597_14_gram61_run32.bind (run row30597Orientation.signs 10 0xa740a42040b970a8a0b64076a675a76590b3b093)) = box30597_14_gram61_run64 := by decide +kernel

private theorem box30597_14_gram61_run : box30597_14_gram59_right.bind (run row30597Orientation.signs 74 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063b1a263b1b761b2619031a37063707360316073a8b1a263b1b2616321b370a370635073a8b1a2b761b261b0615370a32073a8b1a2a762a751a451a251a051a621) = box30597_14_gram61_run64 :=
  run_from_eq row30597Orientation.signs 32 42 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063b1a263b1b761b2619031a37063707360316073a8b1a263b1b2616321b370a370635073a8b1a2b761b261b0615370a32073a8b1a2a762a751a451a251a051a621 box30597_14_gram61_run0_eq (run_from_eq row30597Orientation.signs 32 10 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063 box30597_14_gram61_run32_eq (box30597_14_gram61_run64_eq))

def box30597_14_gram61 : Tree 12 := .close 74 0xa740a42040b970a8a0b64076a675a76590b3b0938063b4a263b1a471b361b261b0619031a6b0a78086706370b160316073a891b6b093806363b1b361903186706370316096309130a320321073a891b790b78063b1a263b1b761b2619031a37063707360316073a8b1a263b1b2616321b370a370635073a8b1a2b761b261b0615370a32073a8b1a2a762a751a451a251a051a621
private theorem box30597_14_gram61_checked : box30597_14_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram61_run (by decide +kernel)

def box30597_14_gram59 : Tree 12 := .split 16 0x9764a32053203120647542755471637032707152615270526052a251a0515021 1 10 (169793995409992) box30597_14_gram60 box30597_14_gram61
private theorem box30597_14_gram59_checked : box30597_14_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram59_run box30597_14_gram59_left_eq box30597_14_gram59_right_eq box30597_14_gram60_checked box30597_14_gram61_checked

private def box30597_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram58_right.bind (run row30597Orientation.signs 32 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a37073a891749764a32053203120a67564755471b061a7513270b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_14_gram62_run0 : Option (Grid 12) := box30597_14_gram62_run0Rows.map Grid.ofRows
private theorem box30597_14_gram62_run0_eq : (box30597_14_gram58_right.bind (run row30597Orientation.signs 32 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a37073a891749764a32053203120a67564755471b061a7513270b1a27152615270526052a251a0515021)) = box30597_14_gram62_run0 := by decide +kernel

private def box30597_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram62_run0.bind (run row30597Orientation.signs 19 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8))).map Grid.toRows)
private def box30597_14_gram62_run32 : Option (Grid 12) := box30597_14_gram62_run32Rows.map Grid.ofRows
private theorem box30597_14_gram62_run32_eq : (box30597_14_gram62_run0.bind (run row30597Orientation.signs 19 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8)) = box30597_14_gram62_run32 := by decide +kernel

private theorem box30597_14_gram62_run : box30597_14_gram58_right.bind (run row30597Orientation.signs 51 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a37073a891749764a32053203120a67564755471b061a7513270b1a27152615270526052a251a0515021) = box30597_14_gram62_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a37073a891749764a32053203120a67564755471b061a7513270b1a27152615270526052a251a0515021 box30597_14_gram62_run0_eq (box30597_14_gram62_run32_eq)

private def box30597_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram62_run32 0 0 1 10 (169793995409992) false).map Grid.toRows)
private def box30597_14_gram62_left : Option (Grid 12) := box30597_14_gram62_leftRows.map Grid.ofRows
private theorem box30597_14_gram62_left_eq : splitChild? row30597Orientation.signs box30597_14_gram62_run32 0 0 1 10 (169793995409992) false = box30597_14_gram62_left := by decide +kernel

private def box30597_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram62_run32 0 0 1 10 (169793995409992) true).map Grid.toRows)
private def box30597_14_gram62_right : Option (Grid 12) := box30597_14_gram62_rightRows.map Grid.ofRows
private theorem box30597_14_gram62_right_eq : splitChild? row30597Orientation.signs box30597_14_gram62_run32 0 0 1 10 (169793995409992) true = box30597_14_gram62_right := by decide +kernel

private def box30597_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram62_left.bind (run row30597Orientation.signs 27 0xa765a783a683867373b163b1b761a361a6b06370b160316073a8b093b1a263b1b361a361a751a251a0519031a6216370b16031609130))).map Grid.toRows)
private def box30597_14_gram63_run0 : Option (Grid 12) := box30597_14_gram63_run0Rows.map Grid.ofRows
private theorem box30597_14_gram63_run0_eq : (box30597_14_gram62_left.bind (run row30597Orientation.signs 27 0xa765a783a683867373b163b1b761a361a6b06370b160316073a8b093b1a263b1b361a361a751a251a0519031a6216370b16031609130)) = box30597_14_gram63_run0 := by decide +kernel

private theorem box30597_14_gram63_run : box30597_14_gram62_left.bind (run row30597Orientation.signs 27 0xa765a783a683867373b163b1b761a361a6b06370b160316073a8b093b1a263b1b361a361a751a251a0519031a6216370b16031609130) = box30597_14_gram63_run0 :=
  box30597_14_gram63_run0_eq

def box30597_14_gram63 : Tree 12 := .close 27 0xa765a783a683867373b163b1b761a361a6b06370b160316073a8b093b1a263b1b361a361a751a251a0519031a6216370b16031609130
private theorem box30597_14_gram63_checked : box30597_14_gram63.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram63_run (by decide +kernel)

private def box30597_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram62_right.bind (run row30597Orientation.signs 32 0x807686b360b36073b8638063706363b1b361b061b8a0b87086706370b760b160316073a870a880a7a387b0938063b1a263b1b361a751a251a0519031a7808670a37063707360b16031609130))).map Grid.toRows)
private def box30597_14_gram64_run0 : Option (Grid 12) := box30597_14_gram64_run0Rows.map Grid.ofRows
private theorem box30597_14_gram64_run0_eq : (box30597_14_gram62_right.bind (run row30597Orientation.signs 32 0x807686b360b36073b8638063706363b1b361b061b8a0b87086706370b760b160316073a870a880a7a387b0938063b1a263b1b361a751a251a0519031a7808670a37063707360b16031609130)) = box30597_14_gram64_run0 := by decide +kernel

private def box30597_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram64_run0.bind (run row30597Orientation.signs 6 0x807686b360b36073b8638063))).map Grid.toRows)
private def box30597_14_gram64_run32 : Option (Grid 12) := box30597_14_gram64_run32Rows.map Grid.ofRows
private theorem box30597_14_gram64_run32_eq : (box30597_14_gram64_run0.bind (run row30597Orientation.signs 6 0x807686b360b36073b8638063)) = box30597_14_gram64_run32 := by decide +kernel

private theorem box30597_14_gram64_run : box30597_14_gram62_right.bind (run row30597Orientation.signs 38 0x807686b360b36073b8638063706363b1b361b061b8a0b87086706370b760b160316073a870a880a7a387b0938063b1a263b1b361a751a251a0519031a7808670a37063707360b16031609130) = box30597_14_gram64_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0x807686b360b36073b8638063706363b1b361b061b8a0b87086706370b760b160316073a870a880a7a387b0938063b1a263b1b361a751a251a0519031a7808670a37063707360b16031609130 box30597_14_gram64_run0_eq (box30597_14_gram64_run32_eq)

def box30597_14_gram64 : Tree 12 := .close 38 0x807686b360b36073b8638063706363b1b361b061b8a0b87086706370b760b160316073a870a880a7a387b0938063b1a263b1b361a751a251a0519031a7808670a37063707360b16031609130
private theorem box30597_14_gram64_checked : box30597_14_gram64.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram64_run (by decide +kernel)

def box30597_14_gram62 : Tree 12 := .split 51 0x73a891b3b093806363b1b3619031a3707360316063b1316063b1b3616370317073a8a37073a8a37073a8a37073a8a37073a863716351a370537073a8a37073a891749764a32053203120a67564755471b061a7513270b1a27152615270526052a251a0515021 1 10 (169793995409992) box30597_14_gram63 box30597_14_gram64
private theorem box30597_14_gram62_checked : box30597_14_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram62_run box30597_14_gram62_left_eq box30597_14_gram62_right_eq box30597_14_gram63_checked box30597_14_gram64_checked

def box30597_14_gram58 : Tree 12 := .split 0 0x0 1 2 (126001360331785) box30597_14_gram59 box30597_14_gram62
private theorem box30597_14_gram58_checked : box30597_14_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram58_run box30597_14_gram58_left_eq box30597_14_gram58_right_eq box30597_14_gram59_checked box30597_14_gram62_checked

def box30597_14_gram50 : Tree 12 := .split 3 0x645254717152 1 10 (161886910143489) box30597_14_gram51 box30597_14_gram58
private theorem box30597_14_gram50_checked : box30597_14_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram50_run box30597_14_gram50_left_eq box30597_14_gram50_right_eq box30597_14_gram51_checked box30597_14_gram58_checked

private def box30597_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram49_right.bind (run row30597Orientation.signs 2 0xb1a53120))).map Grid.toRows)
private def box30597_14_gram65_run0 : Option (Grid 12) := box30597_14_gram65_run0Rows.map Grid.ofRows
private theorem box30597_14_gram65_run0_eq : (box30597_14_gram49_right.bind (run row30597Orientation.signs 2 0xb1a53120)) = box30597_14_gram65_run0 := by decide +kernel

private theorem box30597_14_gram65_run : box30597_14_gram49_right.bind (run row30597Orientation.signs 2 0xb1a53120) = box30597_14_gram65_run0 :=
  box30597_14_gram65_run0_eq

private def box30597_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram65_run0 0 0 1 10 (161886910143489) false).map Grid.toRows)
private def box30597_14_gram65_left : Option (Grid 12) := box30597_14_gram65_leftRows.map Grid.ofRows
private theorem box30597_14_gram65_left_eq : splitChild? row30597Orientation.signs box30597_14_gram65_run0 0 0 1 10 (161886910143489) false = box30597_14_gram65_left := by decide +kernel

private def box30597_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram65_run0 0 0 1 10 (161886910143489) true).map Grid.toRows)
private def box30597_14_gram65_right : Option (Grid 12) := box30597_14_gram65_rightRows.map Grid.ofRows
private theorem box30597_14_gram65_right_eq : splitChild? row30597Orientation.signs box30597_14_gram65_run0 0 0 1 10 (161886910143489) true = box30597_14_gram65_right := by decide +kernel

private theorem box30597_14_gram66_run : box30597_14_gram65_left.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram65_left :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram65_left

private def box30597_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram65_left 0 0 1 2 (153572037909297) false).map Grid.toRows)
private def box30597_14_gram66_left : Option (Grid 12) := box30597_14_gram66_leftRows.map Grid.ofRows
private theorem box30597_14_gram66_left_eq : splitChild? row30597Orientation.signs box30597_14_gram65_left 0 0 1 2 (153572037909297) false = box30597_14_gram66_left := by decide +kernel

private def box30597_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram65_left 0 0 1 2 (153572037909297) true).map Grid.toRows)
private def box30597_14_gram66_right : Option (Grid 12) := box30597_14_gram66_rightRows.map Grid.ofRows
private theorem box30597_14_gram66_right_eq : splitChild? row30597Orientation.signs box30597_14_gram65_left 0 0 1 2 (153572037909297) true = box30597_14_gram66_right := by decide +kernel

private def box30597_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram66_left.bind (run row30597Orientation.signs 32 0x61b3b173b3616370316073a870a8806363b1a3717361316073a863b1b371a3706370317073a8a37073a86351a370537073a8a370312073545471b761a751537032705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_14_gram67_run0 : Option (Grid 12) := box30597_14_gram67_run0Rows.map Grid.ofRows
private theorem box30597_14_gram67_run0_eq : (box30597_14_gram66_left.bind (run row30597Orientation.signs 32 0x61b3b173b3616370316073a870a8806363b1a3717361316073a863b1b371a3706370317073a8a37073a86351a370537073a8a370312073545471b761a751537032705310b1a27152615270526052a251a0515021)) = box30597_14_gram67_run0 := by decide +kernel

private def box30597_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram67_run0.bind (run row30597Orientation.signs 10 0x61b3b173b3616370316073a870a8806363b1a371))).map Grid.toRows)
private def box30597_14_gram67_run32 : Option (Grid 12) := box30597_14_gram67_run32Rows.map Grid.ofRows
private theorem box30597_14_gram67_run32_eq : (box30597_14_gram67_run0.bind (run row30597Orientation.signs 10 0x61b3b173b3616370316073a870a8806363b1a371)) = box30597_14_gram67_run32 := by decide +kernel

private theorem box30597_14_gram67_run : box30597_14_gram66_left.bind (run row30597Orientation.signs 42 0x61b3b173b3616370316073a870a8806363b1a3717361316073a863b1b371a3706370317073a8a37073a86351a370537073a8a370312073545471b761a751537032705310b1a27152615270526052a251a0515021) = box30597_14_gram67_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0x61b3b173b3616370316073a870a8806363b1a3717361316073a863b1b371a3706370317073a8a37073a86351a370537073a8a370312073545471b761a751537032705310b1a27152615270526052a251a0515021 box30597_14_gram67_run0_eq (box30597_14_gram67_run32_eq)

def box30597_14_gram67 : Tree 12 := .close 42 0x61b3b173b3616370316073a870a8806363b1a3717361316073a863b1b371a3706370317073a8a37073a86351a370537073a8a370312073545471b761a751537032705310b1a27152615270526052a251a0515021
private theorem box30597_14_gram67_checked : box30597_14_gram67.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram67_run (by decide +kernel)

private def box30597_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram66_right.bind (run row30597Orientation.signs 30 0xb210b083b871b371b8618061317073a881a7a7858175a37085a773545471b761b061a751537073205310b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_14_gram68_run0 : Option (Grid 12) := box30597_14_gram68_run0Rows.map Grid.ofRows
private theorem box30597_14_gram68_run0_eq : (box30597_14_gram66_right.bind (run row30597Orientation.signs 30 0xb210b083b871b371b8618061317073a881a7a7858175a37085a773545471b761b061a751537073205310b1a27152615270526052a251a05150213210)) = box30597_14_gram68_run0 := by decide +kernel

private theorem box30597_14_gram68_run : box30597_14_gram66_right.bind (run row30597Orientation.signs 30 0xb210b083b871b371b8618061317073a881a7a7858175a37085a773545471b761b061a751537073205310b1a27152615270526052a251a05150213210) = box30597_14_gram68_run0 :=
  box30597_14_gram68_run0_eq

def box30597_14_gram68 : Tree 12 := .close 30 0xb210b083b871b371b8618061317073a881a7a7858175a37085a773545471b761b061a751537073205310b1a27152615270526052a251a05150213210
private theorem box30597_14_gram68_checked : box30597_14_gram68.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram68_run (by decide +kernel)

def box30597_14_gram66 : Tree 12 := .split 0 0x0 1 2 (153572037909297) box30597_14_gram67 box30597_14_gram68
private theorem box30597_14_gram66_checked : box30597_14_gram66.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram66_run box30597_14_gram66_left_eq box30597_14_gram66_right_eq box30597_14_gram67_checked box30597_14_gram68_checked

private theorem box30597_14_gram69_run : box30597_14_gram65_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram65_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram65_right

private def box30597_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram65_right 0 0 1 2 (153572037909297) false).map Grid.toRows)
private def box30597_14_gram69_left : Option (Grid 12) := box30597_14_gram69_leftRows.map Grid.ofRows
private theorem box30597_14_gram69_left_eq : splitChild? row30597Orientation.signs box30597_14_gram65_right 0 0 1 2 (153572037909297) false = box30597_14_gram69_left := by decide +kernel

private def box30597_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram65_right 0 0 1 2 (153572037909297) true).map Grid.toRows)
private def box30597_14_gram69_right : Option (Grid 12) := box30597_14_gram69_rightRows.map Grid.ofRows
private theorem box30597_14_gram69_right_eq : splitChild? row30597Orientation.signs box30597_14_gram65_right 0 0 1 2 (153572037909297) true = box30597_14_gram69_right := by decide +kernel

private def box30597_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram69_left.bind (run row30597Orientation.signs 25 0x816080a7807373a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021))).map Grid.toRows)
private def box30597_14_gram70_run0 : Option (Grid 12) := box30597_14_gram70_run0Rows.map Grid.ofRows
private theorem box30597_14_gram70_run0_eq : (box30597_14_gram69_left.bind (run row30597Orientation.signs 25 0x816080a7807373a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021)) = box30597_14_gram70_run0 := by decide +kernel

private theorem box30597_14_gram70_run : box30597_14_gram69_left.bind (run row30597Orientation.signs 25 0x816080a7807373a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021) = box30597_14_gram70_run0 :=
  box30597_14_gram70_run0_eq

private def box30597_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram70_run0 0 0 1 10 (169793995409992) false).map Grid.toRows)
private def box30597_14_gram70_left : Option (Grid 12) := box30597_14_gram70_leftRows.map Grid.ofRows
private theorem box30597_14_gram70_left_eq : splitChild? row30597Orientation.signs box30597_14_gram70_run0 0 0 1 10 (169793995409992) false = box30597_14_gram70_left := by decide +kernel

private def box30597_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram70_run0 0 0 1 10 (169793995409992) true).map Grid.toRows)
private def box30597_14_gram70_right : Option (Grid 12) := box30597_14_gram70_rightRows.map Grid.ofRows
private theorem box30597_14_gram70_right_eq : splitChild? row30597Orientation.signs box30597_14_gram70_run0 0 0 1 10 (169793995409992) true = box30597_14_gram70_right := by decide +kernel

private def box30597_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram70_left.bind (run row30597Orientation.signs 30 0xa08770b6b0738063706373b163b18671b7316370316073a881a781a563b1b371b761b061a37063703170816073a885a780a7b1a2a751a251a051a370))).map Grid.toRows)
private def box30597_14_gram71_run0 : Option (Grid 12) := box30597_14_gram71_run0Rows.map Grid.ofRows
private theorem box30597_14_gram71_run0_eq : (box30597_14_gram70_left.bind (run row30597Orientation.signs 30 0xa08770b6b0738063706373b163b18671b7316370316073a881a781a563b1b371b761b061a37063703170816073a885a780a7b1a2a751a251a051a370)) = box30597_14_gram71_run0 := by decide +kernel

private theorem box30597_14_gram71_run : box30597_14_gram70_left.bind (run row30597Orientation.signs 30 0xa08770b6b0738063706373b163b18671b7316370316073a881a781a563b1b371b761b061a37063703170816073a885a780a7b1a2a751a251a051a370) = box30597_14_gram71_run0 :=
  box30597_14_gram71_run0_eq

def box30597_14_gram71 : Tree 12 := .close 30 0xa08770b6b0738063706373b163b18671b7316370316073a881a781a563b1b371b761b061a37063703170816073a885a780a7b1a2a751a251a051a370
private theorem box30597_14_gram71_checked : box30597_14_gram71.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram71_run (by decide +kernel)

private def box30597_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram70_right.bind (run row30597Orientation.signs 32 0xa087a78580b370b3b0738063b0a2a76263b1b871b761a061a6b0b370b16085ba73a8b57681a5b0738571b371b861b761b0618061a370317073a881a7b1a2a751a251a621a370))).map Grid.toRows)
private def box30597_14_gram72_run0 : Option (Grid 12) := box30597_14_gram72_run0Rows.map Grid.ofRows
private theorem box30597_14_gram72_run0_eq : (box30597_14_gram70_right.bind (run row30597Orientation.signs 32 0xa087a78580b370b3b0738063b0a2a76263b1b871b761a061a6b0b370b16085ba73a8b57681a5b0738571b371b861b761b0618061a370317073a881a7b1a2a751a251a621a370)) = box30597_14_gram72_run0 := by decide +kernel

private def box30597_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram72_run0.bind (run row30597Orientation.signs 3 0xa087a78580b3))).map Grid.toRows)
private def box30597_14_gram72_run32 : Option (Grid 12) := box30597_14_gram72_run32Rows.map Grid.ofRows
private theorem box30597_14_gram72_run32_eq : (box30597_14_gram72_run0.bind (run row30597Orientation.signs 3 0xa087a78580b3)) = box30597_14_gram72_run32 := by decide +kernel

private theorem box30597_14_gram72_run : box30597_14_gram70_right.bind (run row30597Orientation.signs 35 0xa087a78580b370b3b0738063b0a2a76263b1b871b761a061a6b0b370b16085ba73a8b57681a5b0738571b371b861b761b0618061a370317073a881a7b1a2a751a251a621a370) = box30597_14_gram72_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0xa087a78580b370b3b0738063b0a2a76263b1b871b761a061a6b0b370b16085ba73a8b57681a5b0738571b371b861b761b0618061a370317073a881a7b1a2a751a251a621a370 box30597_14_gram72_run0_eq (box30597_14_gram72_run32_eq)

def box30597_14_gram72 : Tree 12 := .close 35 0xa087a78580b370b3b0738063b0a2a76263b1b871b761a061a6b0b370b16085ba73a8b57681a5b0738571b371b861b761b0618061a370317073a881a7b1a2a751a251a621a370
private theorem box30597_14_gram72_checked : box30597_14_gram72.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram72_run (by decide +kernel)

def box30597_14_gram70 : Tree 12 := .split 25 0x816080a7807373a8a37073a863716351a370537073a8a370312073545471a7515370327053107152615270526052a0515021 1 10 (169793995409992) box30597_14_gram71 box30597_14_gram72
private theorem box30597_14_gram70_checked : box30597_14_gram70.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram70_run box30597_14_gram70_left_eq box30597_14_gram70_right_eq box30597_14_gram71_checked box30597_14_gram72_checked

private def box30597_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram69_right.bind (run row30597Orientation.signs 13 0xa18781a5857181a781a5812085a780a7a75171527052a0515021))).map Grid.toRows)
private def box30597_14_gram73_run0 : Option (Grid 12) := box30597_14_gram73_run0Rows.map Grid.ofRows
private theorem box30597_14_gram73_run0_eq : (box30597_14_gram69_right.bind (run row30597Orientation.signs 13 0xa18781a5857181a781a5812085a780a7a75171527052a0515021)) = box30597_14_gram73_run0 := by decide +kernel

private theorem box30597_14_gram73_run : box30597_14_gram69_right.bind (run row30597Orientation.signs 13 0xa18781a5857181a781a5812085a780a7a75171527052a0515021) = box30597_14_gram73_run0 :=
  box30597_14_gram73_run0_eq

def box30597_14_gram73 : Tree 12 := .close 13 0xa18781a5857181a781a5812085a780a7a75171527052a0515021
private theorem box30597_14_gram73_checked : box30597_14_gram73.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram73_run (by decide +kernel)

def box30597_14_gram69 : Tree 12 := .split 0 0x0 1 2 (153572037909297) box30597_14_gram70 box30597_14_gram73
private theorem box30597_14_gram69_checked : box30597_14_gram69.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram69_run box30597_14_gram69_left_eq box30597_14_gram69_right_eq box30597_14_gram70_checked box30597_14_gram73_checked

def box30597_14_gram65 : Tree 12 := .split 2 0xb1a53120 1 10 (161886910143489) box30597_14_gram66 box30597_14_gram69
private theorem box30597_14_gram65_checked : box30597_14_gram65.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram65_run box30597_14_gram65_left_eq box30597_14_gram65_right_eq box30597_14_gram66_checked box30597_14_gram69_checked

def box30597_14_gram49 : Tree 12 := .split 0 0x0 1 2 (139786699120541) box30597_14_gram50 box30597_14_gram65
theorem box30597_14_gram49_checked : box30597_14_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram49_run box30597_14_gram49_left_eq box30597_14_gram49_right_eq box30597_14_gram50_checked box30597_14_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
