module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_13_gram45_run : box30597_13_gram44_left.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram44_left :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram44_left

private def box30597_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram44_left 0 0 1 2 (140484771221932) false).map Grid.toRows)
private def box30597_13_gram45_left : Option (Grid 12) := box30597_13_gram45_leftRows.map Grid.ofRows
private theorem box30597_13_gram45_left_eq : splitChild? row30597Orientation.signs box30597_13_gram44_left 0 0 1 2 (140484771221932) false = box30597_13_gram45_left := by decide +kernel

private def box30597_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram44_left 0 0 1 2 (140484771221932) true).map Grid.toRows)
private def box30597_13_gram45_right : Option (Grid 12) := box30597_13_gram45_rightRows.map Grid.ofRows
private theorem box30597_13_gram45_right_eq : splitChild? row30597Orientation.signs box30597_13_gram44_left 0 0 1 2 (140484771221932) true = box30597_13_gram45_right := by decide +kernel

private def box30597_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram45_left.bind (run row30597Orientation.signs 3 0x645254717152))).map Grid.toRows)
private def box30597_13_gram46_run0 : Option (Grid 12) := box30597_13_gram46_run0Rows.map Grid.ofRows
private theorem box30597_13_gram46_run0_eq : (box30597_13_gram45_left.bind (run row30597Orientation.signs 3 0x645254717152)) = box30597_13_gram46_run0 := by decide +kernel

private theorem box30597_13_gram46_run : box30597_13_gram45_left.bind (run row30597Orientation.signs 3 0x645254717152) = box30597_13_gram46_run0 :=
  box30597_13_gram46_run0_eq

private def box30597_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram46_run0 0 0 1 10 (160284953955498) false).map Grid.toRows)
private def box30597_13_gram46_left : Option (Grid 12) := box30597_13_gram46_leftRows.map Grid.ofRows
private theorem box30597_13_gram46_left_eq : splitChild? row30597Orientation.signs box30597_13_gram46_run0 0 0 1 10 (160284953955498) false = box30597_13_gram46_left := by decide +kernel

private def box30597_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram46_run0 0 0 1 10 (160284953955498) true).map Grid.toRows)
private def box30597_13_gram46_right : Option (Grid 12) := box30597_13_gram46_rightRows.map Grid.ofRows
private theorem box30597_13_gram46_right_eq : splitChild? row30597Orientation.signs box30597_13_gram46_run0 0 0 1 10 (160284953955498) true = box30597_13_gram46_right := by decide +kernel

private theorem box30597_13_gram47_run : box30597_13_gram46_left.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram46_left :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram46_left

private def box30597_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram46_left 0 0 1 2 (126430826010930) false).map Grid.toRows)
private def box30597_13_gram47_left : Option (Grid 12) := box30597_13_gram47_leftRows.map Grid.ofRows
private theorem box30597_13_gram47_left_eq : splitChild? row30597Orientation.signs box30597_13_gram46_left 0 0 1 2 (126430826010930) false = box30597_13_gram47_left := by decide +kernel

private def box30597_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram46_left 0 0 1 2 (126430826010930) true).map Grid.toRows)
private def box30597_13_gram47_right : Option (Grid 12) := box30597_13_gram47_rightRows.map Grid.ofRows
private theorem box30597_13_gram47_right_eq : splitChild? row30597Orientation.signs box30597_13_gram46_left 0 0 1 2 (126430826010930) true = box30597_13_gram47_right := by decide +kernel

private def box30597_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram47_left.bind (run row30597Orientation.signs 16 0x9764a421312040766475427554713270a475a762715270526052a251a6215021))).map Grid.toRows)
private def box30597_13_gram48_run0 : Option (Grid 12) := box30597_13_gram48_run0Rows.map Grid.ofRows
private theorem box30597_13_gram48_run0_eq : (box30597_13_gram47_left.bind (run row30597Orientation.signs 16 0x9764a421312040766475427554713270a475a762715270526052a251a6215021)) = box30597_13_gram48_run0 := by decide +kernel

private theorem box30597_13_gram48_run : box30597_13_gram47_left.bind (run row30597Orientation.signs 16 0x9764a421312040766475427554713270a475a762715270526052a251a6215021) = box30597_13_gram48_run0 :=
  box30597_13_gram48_run0_eq

private def box30597_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram48_run0 0 0 1 10 (152172448642152) false).map Grid.toRows)
private def box30597_13_gram48_left : Option (Grid 12) := box30597_13_gram48_leftRows.map Grid.ofRows
private theorem box30597_13_gram48_left_eq : splitChild? row30597Orientation.signs box30597_13_gram48_run0 0 0 1 10 (152172448642152) false = box30597_13_gram48_left := by decide +kernel

private def box30597_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram48_run0 0 0 1 10 (152172448642152) true).map Grid.toRows)
private def box30597_13_gram48_right : Option (Grid 12) := box30597_13_gram48_rightRows.map Grid.ofRows
private theorem box30597_13_gram48_right_eq : splitChild? row30597Orientation.signs box30597_13_gram48_run0 0 0 1 10 (152172448642152) true = box30597_13_gram48_right := by decide +kernel

private def box30597_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram48_left.bind (run row30597Orientation.signs 21 0x40b9b4a2b261b0619041b16040b9b093b4a2b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421))).map Grid.toRows)
private def box30597_13_gram49_run0 : Option (Grid 12) := box30597_13_gram49_run0Rows.map Grid.ofRows
private theorem box30597_13_gram49_run0_eq : (box30597_13_gram48_left.bind (run row30597Orientation.signs 21 0x40b9b4a2b261b0619041b16040b9b093b4a2b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421)) = box30597_13_gram49_run0 := by decide +kernel

private theorem box30597_13_gram49_run : box30597_13_gram48_left.bind (run row30597Orientation.signs 21 0x40b9b4a2b261b0619041b16040b9b093b4a2b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421) = box30597_13_gram49_run0 :=
  box30597_13_gram49_run0_eq

def box30597_13_gram49 : Tree 12 := .close 21 0x40b9b4a2b261b0619041b16040b9b093b4a2b0619041b32191b7b1a2b761b26161a5b1a2a251a621a421
private theorem box30597_13_gram49_checked : box30597_13_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram49_run (by decide +kernel)

private def box30597_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram48_right.bind (run row30597Orientation.signs 23 0x714040b9b093904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a451a251))).map Grid.toRows)
private def box30597_13_gram50_run0 : Option (Grid 12) := box30597_13_gram50_run0Rows.map Grid.ofRows
private theorem box30597_13_gram50_run0_eq : (box30597_13_gram48_right.bind (run row30597Orientation.signs 23 0x714040b9b093904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a451a251)) = box30597_13_gram50_run0 := by decide +kernel

private theorem box30597_13_gram50_run : box30597_13_gram48_right.bind (run row30597Orientation.signs 23 0x714040b9b093904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a451a251) = box30597_13_gram50_run0 :=
  box30597_13_gram50_run0_eq

def box30597_13_gram50 : Tree 12 := .close 23 0x714040b9b093904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b26161a5b1a2a451a251
private theorem box30597_13_gram50_checked : box30597_13_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram50_run (by decide +kernel)

def box30597_13_gram48 : Tree 12 := .split 16 0x9764a421312040766475427554713270a475a762715270526052a251a6215021 1 10 (152172448642152) box30597_13_gram49 box30597_13_gram50
private theorem box30597_13_gram48_checked : box30597_13_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram48_run box30597_13_gram48_left_eq box30597_13_gram48_right_eq box30597_13_gram49_checked box30597_13_gram50_checked

private def box30597_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram47_right.bind (run row30597Orientation.signs 32 0x73a8a37073a8a37073a863716351a370537073a8a370976473544071534031204076a4756475437542755471a7515370327073205320b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_13_gram51_run0 : Option (Grid 12) := box30597_13_gram51_run0Rows.map Grid.ofRows
private theorem box30597_13_gram51_run0_eq : (box30597_13_gram47_right.bind (run row30597Orientation.signs 32 0x73a8a37073a8a37073a863716351a370537073a8a370976473544071534031204076a4756475437542755471a7515370327073205320b1a27152615270526052a251a05150213210)) = box30597_13_gram51_run0 := by decide +kernel

private def box30597_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram51_run0.bind (run row30597Orientation.signs 4 0x73a8a37073a8a370))).map Grid.toRows)
private def box30597_13_gram51_run32 : Option (Grid 12) := box30597_13_gram51_run32Rows.map Grid.ofRows
private theorem box30597_13_gram51_run32_eq : (box30597_13_gram51_run0.bind (run row30597Orientation.signs 4 0x73a8a37073a8a370)) = box30597_13_gram51_run32 := by decide +kernel

private theorem box30597_13_gram51_run : box30597_13_gram47_right.bind (run row30597Orientation.signs 36 0x73a8a37073a8a37073a863716351a370537073a8a370976473544071534031204076a4756475437542755471a7515370327073205320b1a27152615270526052a251a05150213210) = box30597_13_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0x73a8a37073a8a37073a863716351a370537073a8a370976473544071534031204076a4756475437542755471a7515370327073205320b1a27152615270526052a251a05150213210 box30597_13_gram51_run0_eq (box30597_13_gram51_run32_eq)

private def box30597_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram51_run32 0 0 1 10 (152172448642152) false).map Grid.toRows)
private def box30597_13_gram51_left : Option (Grid 12) := box30597_13_gram51_leftRows.map Grid.ofRows
private theorem box30597_13_gram51_left_eq : splitChild? row30597Orientation.signs box30597_13_gram51_run32 0 0 1 10 (152172448642152) false = box30597_13_gram51_left := by decide +kernel

private def box30597_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram51_run32 0 0 1 10 (152172448642152) true).map Grid.toRows)
private def box30597_13_gram51_right : Option (Grid 12) := box30597_13_gram51_rightRows.map Grid.ofRows
private theorem box30597_13_gram51_right_eq : splitChild? row30597Orientation.signs box30597_13_gram51_run32 0 0 1 10 (152172448642152) true = box30597_13_gram51_right := by decide +kernel

private def box30597_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram51_left.bind (run row30597Orientation.signs 32 0xa0b6b093b361a0619031a6b06370b160316073a891b7b093904363b1b761b361b061a3706370317043b973a8b4a2b1a2a471b361a751a251a051a621a37063703170))).map Grid.toRows)
private def box30597_13_gram52_run0 : Option (Grid 12) := box30597_13_gram52_run0Rows.map Grid.ofRows
private theorem box30597_13_gram52_run0_eq : (box30597_13_gram51_left.bind (run row30597Orientation.signs 32 0xa0b6b093b361a0619031a6b06370b160316073a891b7b093904363b1b761b361b061a3706370317043b973a8b4a2b1a2a471b361a751a251a051a621a37063703170)) = box30597_13_gram52_run0 := by decide +kernel

private def box30597_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram52_run0.bind (run row30597Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box30597_13_gram52_run32 : Option (Grid 12) := box30597_13_gram52_run32Rows.map Grid.ofRows
private theorem box30597_13_gram52_run32_eq : (box30597_13_gram52_run0.bind (run row30597Orientation.signs 1 0xa0b6)) = box30597_13_gram52_run32 := by decide +kernel

private theorem box30597_13_gram52_run : box30597_13_gram51_left.bind (run row30597Orientation.signs 33 0xa0b6b093b361a0619031a6b06370b160316073a891b7b093904363b1b761b361b061a3706370317043b973a8b4a2b1a2a471b361a751a251a051a621a37063703170) = box30597_13_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xa0b6b093b361a0619031a6b06370b160316073a891b7b093904363b1b761b361b061a3706370317043b973a8b4a2b1a2a471b361a751a251a051a621a37063703170 box30597_13_gram52_run0_eq (box30597_13_gram52_run32_eq)

def box30597_13_gram52 : Tree 12 := .close 33 0xa0b6b093b361a0619031a6b06370b160316073a891b7b093904363b1b761b361b061a3706370317043b973a8b4a2b1a2a471b361a751a251a051a621a37063703170
private theorem box30597_13_gram52_checked : box30597_13_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram52_run (by decide +kernel)

private def box30597_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram51_right.bind (run row30597Orientation.signs 24 0xb7a0a780b76070a8b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251))).map Grid.toRows)
private def box30597_13_gram53_run0 : Option (Grid 12) := box30597_13_gram53_run0Rows.map Grid.ofRows
private theorem box30597_13_gram53_run0_eq : (box30597_13_gram51_right.bind (run row30597Orientation.signs 24 0xb7a0a780b76070a8b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251)) = box30597_13_gram53_run0 := by decide +kernel

private theorem box30597_13_gram53_run : box30597_13_gram51_right.bind (run row30597Orientation.signs 24 0xb7a0a780b76070a8b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251) = box30597_13_gram53_run0 :=
  box30597_13_gram53_run0_eq

def box30597_13_gram53 : Tree 12 := .close 24 0xb7a0a780b76070a8b093806363b1b36190316370316073a891b763b1b761b361b061a3706370317073a8b1a2a751a251
private theorem box30597_13_gram53_checked : box30597_13_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram53_run (by decide +kernel)

def box30597_13_gram51 : Tree 12 := .split 36 0x73a8a37073a8a37073a863716351a370537073a8a370976473544071534031204076a4756475437542755471a7515370327073205320b1a27152615270526052a251a05150213210 1 10 (152172448642152) box30597_13_gram52 box30597_13_gram53
private theorem box30597_13_gram51_checked : box30597_13_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram51_run box30597_13_gram51_left_eq box30597_13_gram51_right_eq box30597_13_gram52_checked box30597_13_gram53_checked

def box30597_13_gram47 : Tree 12 := .split 0 0x0 1 2 (126430826010930) box30597_13_gram48 box30597_13_gram51
private theorem box30597_13_gram47_checked : box30597_13_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram47_run box30597_13_gram47_left_eq box30597_13_gram47_right_eq box30597_13_gram48_checked box30597_13_gram51_checked

private theorem box30597_13_gram54_run : box30597_13_gram46_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram46_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram46_right

private def box30597_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram46_right 0 0 1 2 (126430826010930) false).map Grid.toRows)
private def box30597_13_gram54_left : Option (Grid 12) := box30597_13_gram54_leftRows.map Grid.ofRows
private theorem box30597_13_gram54_left_eq : splitChild? row30597Orientation.signs box30597_13_gram46_right 0 0 1 2 (126430826010930) false = box30597_13_gram54_left := by decide +kernel

private def box30597_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram46_right 0 0 1 2 (126430826010930) true).map Grid.toRows)
private def box30597_13_gram54_right : Option (Grid 12) := box30597_13_gram54_rightRows.map Grid.ofRows
private theorem box30597_13_gram54_right_eq : splitChild? row30597Orientation.signs box30597_13_gram46_right 0 0 1 2 (126430826010930) true = box30597_13_gram54_right := by decide +kernel

private def box30597_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram54_left.bind (run row30597Orientation.signs 20 0x9764a421a320532031204076a475647542755471a751637032707152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram55_run0 : Option (Grid 12) := box30597_13_gram55_run0Rows.map Grid.ofRows
private theorem box30597_13_gram55_run0_eq : (box30597_13_gram54_left.bind (run row30597Orientation.signs 20 0x9764a421a320532031204076a475647542755471a751637032707152615270526052a251a0515021)) = box30597_13_gram55_run0 := by decide +kernel

private theorem box30597_13_gram55_run : box30597_13_gram54_left.bind (run row30597Orientation.signs 20 0x9764a421a320532031204076a475647542755471a751637032707152615270526052a251a0515021) = box30597_13_gram55_run0 :=
  box30597_13_gram55_run0_eq

private def box30597_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram55_run0 0 0 1 10 (168397459268844) false).map Grid.toRows)
private def box30597_13_gram55_left : Option (Grid 12) := box30597_13_gram55_leftRows.map Grid.ofRows
private theorem box30597_13_gram55_left_eq : splitChild? row30597Orientation.signs box30597_13_gram55_run0 0 0 1 10 (168397459268844) false = box30597_13_gram55_left := by decide +kernel

private def box30597_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram55_run0 0 0 1 10 (168397459268844) true).map Grid.toRows)
private def box30597_13_gram55_right : Option (Grid 12) := box30597_13_gram55_rightRows.map Grid.ofRows
private theorem box30597_13_gram55_right_eq : splitChild? row30597Orientation.signs box30597_13_gram55_run0 0 0 1 10 (168397459268844) true = box30597_13_gram55_right := by decide +kernel

private def box30597_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram55_left.bind (run row30597Orientation.signs 32 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361a37063707360316090b7b09363b1b761b061b3216321635090b7b093b1a232b1b261b0619041b321537073a891b7b1a2b761b261a320b1a2a751a251a051a621))).map Grid.toRows)
private def box30597_13_gram56_run0 : Option (Grid 12) := box30597_13_gram56_run0Rows.map Grid.ofRows
private theorem box30597_13_gram56_run0_eq : (box30597_13_gram55_left.bind (run row30597Orientation.signs 32 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361a37063707360316090b7b09363b1b761b061b3216321635090b7b093b1a232b1b261b0619041b321537073a891b7b1a2b761b261a320b1a2a751a251a051a621)) = box30597_13_gram56_run0 := by decide +kernel

private def box30597_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram56_run0.bind (run row30597Orientation.signs 15 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361))).map Grid.toRows)
private def box30597_13_gram56_run32 : Option (Grid 12) := box30597_13_gram56_run32Rows.map Grid.ofRows
private theorem box30597_13_gram56_run32_eq : (box30597_13_gram56_run0.bind (run row30597Orientation.signs 15 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361)) = box30597_13_gram56_run32 := by decide +kernel

private theorem box30597_13_gram56_run : box30597_13_gram55_left.bind (run row30597Orientation.signs 47 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361a37063707360316090b7b09363b1b761b061b3216321635090b7b093b1a232b1b261b0619041b321537073a891b7b1a2b761b261a320b1a2a751a251a051a621) = box30597_13_gram56_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361a37063707360316090b7b09363b1b761b061b3216321635090b7b093b1a232b1b261b0619041b321537073a891b7b1a2b761b261a320b1a2a751a251a051a621 box30597_13_gram56_run0_eq (box30597_13_gram56_run32_eq)

def box30597_13_gram56 : Tree 12 := .close 47 0xa087a765806363b1a6b0a78086706370b160316073a8b093806363b1b361a37063707360316090b7b09363b1b761b061b3216321635090b7b093b1a232b1b261b0619041b321537073a891b7b1a2b761b261a320b1a2a751a251a051a621
private theorem box30597_13_gram56_checked : box30597_13_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram56_run (by decide +kernel)

private def box30597_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram55_right.bind (run row30597Orientation.signs 32 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a263b1b361b261a37063707360316073a890b7b1a263b1b261b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a451a251a051))).map Grid.toRows)
private def box30597_13_gram57_run0 : Option (Grid 12) := box30597_13_gram57_run0Rows.map Grid.ofRows
private theorem box30597_13_gram57_run0_eq : (box30597_13_gram55_right.bind (run row30597Orientation.signs 32 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a263b1b361b261a37063707360316073a890b7b1a263b1b261b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a451a251a051)) = box30597_13_gram57_run0 := by decide +kernel

private def box30597_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram57_run0.bind (run row30597Orientation.signs 24 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a2))).map Grid.toRows)
private def box30597_13_gram57_run32 : Option (Grid 12) := box30597_13_gram57_run32Rows.map Grid.ofRows
private theorem box30597_13_gram57_run32_eq : (box30597_13_gram57_run0.bind (run row30597Orientation.signs 24 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a2)) = box30597_13_gram57_run32 := by decide +kernel

private theorem box30597_13_gram57_run : box30597_13_gram55_right.bind (run row30597Orientation.signs 56 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a263b1b361b261a37063707360316073a890b7b1a263b1b261b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a451a251a051) = box30597_13_gram57_run32 :=
  run_from_eq row30597Orientation.signs 32 24 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a263b1b361b261a37063707360316073a890b7b1a263b1b261b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a451a251a051 box30597_13_gram57_run0_eq (box30597_13_gram57_run32_eq)

def box30597_13_gram57 : Tree 12 := .close 56 0x714040b970a890b3b09380639043b4a263b1a471b361b261b061a78086706370b160316043b973a8b0938063b4a2b1a263b1b361b261a37063707360316073a890b7b1a263b1b261b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a451a251a051
private theorem box30597_13_gram57_checked : box30597_13_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram57_run (by decide +kernel)

def box30597_13_gram55 : Tree 12 := .split 20 0x9764a421a320532031204076a475647542755471a751637032707152615270526052a251a0515021 1 10 (168397459268844) box30597_13_gram56 box30597_13_gram57
private theorem box30597_13_gram55_checked : box30597_13_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram55_run box30597_13_gram55_left_eq box30597_13_gram55_right_eq box30597_13_gram56_checked box30597_13_gram57_checked

private def box30597_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram54_right.bind (run row30597Orientation.signs 32 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a37073603160806363b1316063b1b3616370317073a8a37073a8a37073a863716351a370537073a8a32053203120a751a6213270b1a2b0a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_13_gram58_run0 : Option (Grid 12) := box30597_13_gram58_run0Rows.map Grid.ofRows
private theorem box30597_13_gram58_run0_eq : (box30597_13_gram54_right.bind (run row30597Orientation.signs 32 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a37073603160806363b1316063b1b3616370317073a8a37073a8a37073a863716351a370537073a8a32053203120a751a6213270b1a2b0a27152615270526052a251a05150213210)) = box30597_13_gram58_run0 := by decide +kernel

private def box30597_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram58_run0.bind (run row30597Orientation.signs 22 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a370736031608063))).map Grid.toRows)
private def box30597_13_gram58_run32 : Option (Grid 12) := box30597_13_gram58_run32Rows.map Grid.ofRows
private theorem box30597_13_gram58_run32_eq : (box30597_13_gram58_run0.bind (run row30597Orientation.signs 22 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a370736031608063)) = box30597_13_gram58_run32 := by decide +kernel

private theorem box30597_13_gram58_run : box30597_13_gram54_right.bind (run row30597Orientation.signs 54 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a37073603160806363b1316063b1b3616370317073a8a37073a8a37073a863716351a370537073a8a32053203120a751a6213270b1a2b0a27152615270526052a251a05150213210) = box30597_13_gram58_run32 :=
  run_from_eq row30597Orientation.signs 32 22 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a37073603160806363b1316063b1b3616370317073a8a37073a8a37073a863716351a370537073a8a32053203120a751a6213270b1a2b0a27152615270526052a251a05150213210 box30597_13_gram58_run0_eq (box30597_13_gram58_run32_eq)

def box30597_13_gram58 : Tree 12 := .close 54 0xa0b6a675b093b3619031a7806370b160316073a870a891b3b093806363b1b36190318670a37073603160806363b1316063b1b3616370317073a8a37073a8a37073a863716351a370537073a8a32053203120a751a6213270b1a2b0a27152615270526052a251a05150213210
private theorem box30597_13_gram58_checked : box30597_13_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram58_run (by decide +kernel)

def box30597_13_gram54 : Tree 12 := .split 0 0x0 1 2 (126430826010930) box30597_13_gram55 box30597_13_gram58
private theorem box30597_13_gram54_checked : box30597_13_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram54_run box30597_13_gram54_left_eq box30597_13_gram54_right_eq box30597_13_gram55_checked box30597_13_gram58_checked

def box30597_13_gram46 : Tree 12 := .split 3 0x645254717152 1 10 (160284953955498) box30597_13_gram47 box30597_13_gram54
private theorem box30597_13_gram46_checked : box30597_13_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram46_run box30597_13_gram46_left_eq box30597_13_gram46_right_eq box30597_13_gram47_checked box30597_13_gram54_checked

private def box30597_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram45_right.bind (run row30597Orientation.signs 3 0xb1a531203210))).map Grid.toRows)
private def box30597_13_gram59_run0 : Option (Grid 12) := box30597_13_gram59_run0Rows.map Grid.ofRows
private theorem box30597_13_gram59_run0_eq : (box30597_13_gram45_right.bind (run row30597Orientation.signs 3 0xb1a531203210)) = box30597_13_gram59_run0 := by decide +kernel

private theorem box30597_13_gram59_run : box30597_13_gram45_right.bind (run row30597Orientation.signs 3 0xb1a531203210) = box30597_13_gram59_run0 :=
  box30597_13_gram59_run0_eq

private def box30597_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram59_run0 0 0 1 10 (160284953955498) false).map Grid.toRows)
private def box30597_13_gram59_left : Option (Grid 12) := box30597_13_gram59_leftRows.map Grid.ofRows
private theorem box30597_13_gram59_left_eq : splitChild? row30597Orientation.signs box30597_13_gram59_run0 0 0 1 10 (160284953955498) false = box30597_13_gram59_left := by decide +kernel

private def box30597_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram59_run0 0 0 1 10 (160284953955498) true).map Grid.toRows)
private def box30597_13_gram59_right : Option (Grid 12) := box30597_13_gram59_rightRows.map Grid.ofRows
private theorem box30597_13_gram59_right_eq : splitChild? row30597Orientation.signs box30597_13_gram59_run0 0 0 1 10 (160284953955498) true = box30597_13_gram59_right := by decide +kernel

private theorem box30597_13_gram60_run : box30597_13_gram59_left.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram59_left :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram59_left

private def box30597_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram59_left 0 0 1 2 (154538716432934) false).map Grid.toRows)
private def box30597_13_gram60_left : Option (Grid 12) := box30597_13_gram60_leftRows.map Grid.ofRows
private theorem box30597_13_gram60_left_eq : splitChild? row30597Orientation.signs box30597_13_gram59_left 0 0 1 2 (154538716432934) false = box30597_13_gram60_left := by decide +kernel

private def box30597_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram59_left 0 0 1 2 (154538716432934) true).map Grid.toRows)
private def box30597_13_gram60_right : Option (Grid 12) := box30597_13_gram60_rightRows.map Grid.ofRows
private theorem box30597_13_gram60_right_eq : splitChild? row30597Orientation.signs box30597_13_gram59_left 0 0 1 2 (154538716432934) true = box30597_13_gram60_right := by decide +kernel

private def box30597_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram60_left.bind (run row30597Orientation.signs 32 0x63b163713170736073a870a8a387b173806373b163b1a371316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a751537073205310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram61_run0 : Option (Grid 12) := box30597_13_gram61_run0Rows.map Grid.ofRows
private theorem box30597_13_gram61_run0_eq : (box30597_13_gram60_left.bind (run row30597Orientation.signs 32 0x63b163713170736073a870a8a387b173806373b163b1a371316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a751537073205310b1a27152615270526052a251a0515021)) = box30597_13_gram61_run0 := by decide +kernel

private def box30597_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram61_run0.bind (run row30597Orientation.signs 8 0x63b163713170736073a870a8a387b173))).map Grid.toRows)
private def box30597_13_gram61_run32 : Option (Grid 12) := box30597_13_gram61_run32Rows.map Grid.ofRows
private theorem box30597_13_gram61_run32_eq : (box30597_13_gram61_run0.bind (run row30597Orientation.signs 8 0x63b163713170736073a870a8a387b173)) = box30597_13_gram61_run32 := by decide +kernel

private theorem box30597_13_gram61_run : box30597_13_gram60_left.bind (run row30597Orientation.signs 40 0x63b163713170736073a870a8a387b173806373b163b1a371316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a751537073205310b1a27152615270526052a251a0515021) = box30597_13_gram61_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0x63b163713170736073a870a8a387b173806373b163b1a371316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a751537073205310b1a27152615270526052a251a0515021 box30597_13_gram61_run0_eq (box30597_13_gram61_run32_eq)

def box30597_13_gram61 : Tree 12 := .close 40 0x63b163713170736073a870a8a387b173806373b163b1a371316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a751537073205310b1a27152615270526052a251a0515021
private theorem box30597_13_gram61_checked : box30597_13_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram61_run (by decide +kernel)

private def box30597_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram60_right.bind (run row30597Orientation.signs 28 0xb210b083b871b3718061317073a881a78175a37085a773545471b761a75153707320531032106175b1a2b0a2715270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram62_run0 : Option (Grid 12) := box30597_13_gram62_run0Rows.map Grid.ofRows
private theorem box30597_13_gram62_run0_eq : (box30597_13_gram60_right.bind (run row30597Orientation.signs 28 0xb210b083b871b3718061317073a881a78175a37085a773545471b761a75153707320531032106175b1a2b0a2715270526052a251a0515021)) = box30597_13_gram62_run0 := by decide +kernel

private theorem box30597_13_gram62_run : box30597_13_gram60_right.bind (run row30597Orientation.signs 28 0xb210b083b871b3718061317073a881a78175a37085a773545471b761a75153707320531032106175b1a2b0a2715270526052a251a0515021) = box30597_13_gram62_run0 :=
  box30597_13_gram62_run0_eq

def box30597_13_gram62 : Tree 12 := .close 28 0xb210b083b871b3718061317073a881a78175a37085a773545471b761a75153707320531032106175b1a2b0a2715270526052a251a0515021
private theorem box30597_13_gram62_checked : box30597_13_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram62_run (by decide +kernel)

def box30597_13_gram60 : Tree 12 := .split 0 0x0 1 2 (154538716432934) box30597_13_gram61 box30597_13_gram62
private theorem box30597_13_gram60_checked : box30597_13_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram60_run box30597_13_gram60_left_eq box30597_13_gram60_right_eq box30597_13_gram61_checked box30597_13_gram62_checked

private theorem box30597_13_gram63_run : box30597_13_gram59_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram59_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram59_right

private def box30597_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram59_right 0 0 1 2 (154538716432934) false).map Grid.toRows)
private def box30597_13_gram63_left : Option (Grid 12) := box30597_13_gram63_leftRows.map Grid.ofRows
private theorem box30597_13_gram63_left_eq : splitChild? row30597Orientation.signs box30597_13_gram59_right 0 0 1 2 (154538716432934) false = box30597_13_gram63_left := by decide +kernel

private def box30597_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram59_right 0 0 1 2 (154538716432934) true).map Grid.toRows)
private def box30597_13_gram63_right : Option (Grid 12) := box30597_13_gram63_rightRows.map Grid.ofRows
private theorem box30597_13_gram63_right_eq : splitChild? row30597Orientation.signs box30597_13_gram59_right 0 0 1 2 (154538716432934) true = box30597_13_gram63_right := by decide +kernel

private def box30597_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram63_left.bind (run row30597Orientation.signs 32 0x70a8806363b131603120b17373b163b163703270316063b1b3713170312073a8a3706370327073a8a37073a8a37073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram64_run0 : Option (Grid 12) := box30597_13_gram64_run0Rows.map Grid.ofRows
private theorem box30597_13_gram64_run0_eq : (box30597_13_gram63_left.bind (run row30597Orientation.signs 32 0x70a8806363b131603120b17373b163b163703270316063b1b3713170312073a8a3706370327073a8a37073a8a37073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_13_gram64_run0 := by decide +kernel

private def box30597_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram64_run0.bind (run row30597Orientation.signs 7 0x70a8806363b131603120b17373b1))).map Grid.toRows)
private def box30597_13_gram64_run32 : Option (Grid 12) := box30597_13_gram64_run32Rows.map Grid.ofRows
private theorem box30597_13_gram64_run32_eq : (box30597_13_gram64_run0.bind (run row30597Orientation.signs 7 0x70a8806363b131603120b17373b1)) = box30597_13_gram64_run32 := by decide +kernel

private theorem box30597_13_gram64_run : box30597_13_gram63_left.bind (run row30597Orientation.signs 39 0x70a8806363b131603120b17373b163b163703270316063b1b3713170312073a8a3706370327073a8a37073a8a37073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_13_gram64_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0x70a8806363b131603120b17373b163b163703270316063b1b3713170312073a8a3706370327073a8a37073a8a37073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021 box30597_13_gram64_run0_eq (box30597_13_gram64_run32_eq)

def box30597_13_gram64 : Tree 12 := .close 39 0x70a8806363b131603120b17373b163b163703270316063b1b3713170312073a8a3706370327073a8a37073a8a37073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_13_gram64_checked : box30597_13_gram64.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram64_run (by decide +kernel)

private def box30597_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram63_right.bind (run row30597Orientation.signs 20 0x81a5857185ba81a781a5a785b871b7618160b5a785a780a7a751b1a2715261527052a251a0515021))).map Grid.toRows)
private def box30597_13_gram65_run0 : Option (Grid 12) := box30597_13_gram65_run0Rows.map Grid.ofRows
private theorem box30597_13_gram65_run0_eq : (box30597_13_gram63_right.bind (run row30597Orientation.signs 20 0x81a5857185ba81a781a5a785b871b7618160b5a785a780a7a751b1a2715261527052a251a0515021)) = box30597_13_gram65_run0 := by decide +kernel

private theorem box30597_13_gram65_run : box30597_13_gram63_right.bind (run row30597Orientation.signs 20 0x81a5857185ba81a781a5a785b871b7618160b5a785a780a7a751b1a2715261527052a251a0515021) = box30597_13_gram65_run0 :=
  box30597_13_gram65_run0_eq

def box30597_13_gram65 : Tree 12 := .close 20 0x81a5857185ba81a781a5a785b871b7618160b5a785a780a7a751b1a2715261527052a251a0515021
private theorem box30597_13_gram65_checked : box30597_13_gram65.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram65_run (by decide +kernel)

def box30597_13_gram63 : Tree 12 := .split 0 0x0 1 2 (154538716432934) box30597_13_gram64 box30597_13_gram65
private theorem box30597_13_gram63_checked : box30597_13_gram63.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram63_run box30597_13_gram63_left_eq box30597_13_gram63_right_eq box30597_13_gram64_checked box30597_13_gram65_checked

def box30597_13_gram59 : Tree 12 := .split 3 0xb1a531203210 1 10 (160284953955498) box30597_13_gram60 box30597_13_gram63
private theorem box30597_13_gram59_checked : box30597_13_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram59_run box30597_13_gram59_left_eq box30597_13_gram59_right_eq box30597_13_gram60_checked box30597_13_gram63_checked

def box30597_13_gram45 : Tree 12 := .split 0 0x0 1 2 (140484771221932) box30597_13_gram46 box30597_13_gram59
theorem box30597_13_gram45_checked : box30597_13_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram45_run box30597_13_gram45_left_eq box30597_13_gram45_right_eq box30597_13_gram46_checked box30597_13_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
