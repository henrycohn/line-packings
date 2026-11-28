module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

/-! # Gram checks for row 30597 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_12_gram47_run : box30597_12_gram46_left.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram46_left :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram46_left

private def box30597_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram46_left 0 0 1 2 (141172672540706) false).map Grid.toRows)
private def box30597_12_gram47_left : Option (Grid 12) := box30597_12_gram47_leftRows.map Grid.ofRows
private theorem box30597_12_gram47_left_eq : splitChild? row30597Orientation.signs box30597_12_gram46_left 0 0 1 2 (141172672540706) false = box30597_12_gram47_left := by decide +kernel

private def box30597_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram46_left 0 0 1 2 (141172672540706) true).map Grid.toRows)
private def box30597_12_gram47_right : Option (Grid 12) := box30597_12_gram47_rightRows.map Grid.ofRows
private theorem box30597_12_gram47_right_eq : splitChild? row30597Orientation.signs box30597_12_gram46_left 0 0 1 2 (141172672540706) true = box30597_12_gram47_right := by decide +kernel

private def box30597_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram47_left.bind (run row30597Orientation.signs 3 0x645254717152))).map Grid.toRows)
private def box30597_12_gram48_run0 : Option (Grid 12) := box30597_12_gram48_run0Rows.map Grid.ofRows
private theorem box30597_12_gram48_run0_eq : (box30597_12_gram47_left.bind (run row30597Orientation.signs 3 0x645254717152)) = box30597_12_gram48_run0 := by decide +kernel

private theorem box30597_12_gram48_run : box30597_12_gram47_left.bind (run row30597Orientation.signs 3 0x645254717152) = box30597_12_gram48_run0 :=
  box30597_12_gram48_run0_eq

private def box30597_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram48_run0 0 0 1 10 (158711732062464) false).map Grid.toRows)
private def box30597_12_gram48_left : Option (Grid 12) := box30597_12_gram48_leftRows.map Grid.ofRows
private theorem box30597_12_gram48_left_eq : splitChild? row30597Orientation.signs box30597_12_gram48_run0 0 0 1 10 (158711732062464) false = box30597_12_gram48_left := by decide +kernel

private def box30597_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram48_run0 0 0 1 10 (158711732062464) true).map Grid.toRows)
private def box30597_12_gram48_right : Option (Grid 12) := box30597_12_gram48_rightRows.map Grid.ofRows
private theorem box30597_12_gram48_right_eq : splitChild? row30597Orientation.signs box30597_12_gram48_run0 0 0 1 10 (158711732062464) true = box30597_12_gram48_right := by decide +kernel

private def box30597_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram48_left.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
private def box30597_12_gram49_run0 : Option (Grid 12) := box30597_12_gram49_run0Rows.map Grid.ofRows
private theorem box30597_12_gram49_run0_eq : (box30597_12_gram48_left.bind (run row30597Orientation.signs 1 0xa451)) = box30597_12_gram49_run0 := by decide +kernel

private theorem box30597_12_gram49_run : box30597_12_gram48_left.bind (run row30597Orientation.signs 1 0xa451) = box30597_12_gram49_run0 :=
  box30597_12_gram49_run0_eq

private def box30597_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram49_run0 0 0 1 2 (126852106170244) false).map Grid.toRows)
private def box30597_12_gram49_left : Option (Grid 12) := box30597_12_gram49_leftRows.map Grid.ofRows
private theorem box30597_12_gram49_left_eq : splitChild? row30597Orientation.signs box30597_12_gram49_run0 0 0 1 2 (126852106170244) false = box30597_12_gram49_left := by decide +kernel

private def box30597_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram49_run0 0 0 1 2 (126852106170244) true).map Grid.toRows)
private def box30597_12_gram49_right : Option (Grid 12) := box30597_12_gram49_rightRows.map Grid.ofRows
private theorem box30597_12_gram49_right_eq : splitChild? row30597Orientation.signs box30597_12_gram49_run0 0 0 1 2 (126852106170244) true = box30597_12_gram49_right := by decide +kernel

private def box30597_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram49_left.bind (run row30597Orientation.signs 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_12_gram50_run0 : Option (Grid 12) := box30597_12_gram50_run0Rows.map Grid.ofRows
private theorem box30597_12_gram50_run0_eq : (box30597_12_gram49_left.bind (run row30597Orientation.signs 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021)) = box30597_12_gram50_run0 := by decide +kernel

private theorem box30597_12_gram50_run : box30597_12_gram49_left.bind (run row30597Orientation.signs 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021) = box30597_12_gram50_run0 :=
  box30597_12_gram50_run0_eq

private def box30597_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram50_run0 0 0 1 10 (150398595751435) false).map Grid.toRows)
private def box30597_12_gram50_left : Option (Grid 12) := box30597_12_gram50_leftRows.map Grid.ofRows
private theorem box30597_12_gram50_left_eq : splitChild? row30597Orientation.signs box30597_12_gram50_run0 0 0 1 10 (150398595751435) false = box30597_12_gram50_left := by decide +kernel

private def box30597_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram50_run0 0 0 1 10 (150398595751435) true).map Grid.toRows)
private def box30597_12_gram50_right : Option (Grid 12) := box30597_12_gram50_rightRows.map Grid.ofRows
private theorem box30597_12_gram50_right_eq : splitChild? row30597Orientation.signs box30597_12_gram50_run0 0 0 1 10 (150398595751435) true = box30597_12_gram50_right := by decide +kernel

private def box30597_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram50_left.bind (run row30597Orientation.signs 21 0x714040b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a251a621a421))).map Grid.toRows)
private def box30597_12_gram51_run0 : Option (Grid 12) := box30597_12_gram51_run0Rows.map Grid.ofRows
private theorem box30597_12_gram51_run0_eq : (box30597_12_gram50_left.bind (run row30597Orientation.signs 21 0x714040b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a251a621a421)) = box30597_12_gram51_run0 := by decide +kernel

private theorem box30597_12_gram51_run : box30597_12_gram50_left.bind (run row30597Orientation.signs 21 0x714040b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a251a621a421) = box30597_12_gram51_run0 :=
  box30597_12_gram51_run0_eq

def box30597_12_gram51 : Tree 12 := .close 21 0x714040b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a251a621a421
private theorem box30597_12_gram51_checked : box30597_12_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram51_run (by decide +kernel)

private def box30597_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram50_right.bind (run row30597Orientation.signs 21 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b261b1a2a451a251))).map Grid.toRows)
private def box30597_12_gram52_run0 : Option (Grid 12) := box30597_12_gram52_run0Rows.map Grid.ofRows
private theorem box30597_12_gram52_run0_eq : (box30597_12_gram50_right.bind (run row30597Orientation.signs 21 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b261b1a2a451a251)) = box30597_12_gram52_run0 := by decide +kernel

private theorem box30597_12_gram52_run : box30597_12_gram50_right.bind (run row30597Orientation.signs 21 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b261b1a2a451a251) = box30597_12_gram52_run0 :=
  box30597_12_gram52_run0_eq

def box30597_12_gram52 : Tree 12 := .close 21 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b7b1a2b761b261b1a2a451a251
private theorem box30597_12_gram52_checked : box30597_12_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram52_run (by decide +kernel)

def box30597_12_gram50 : Tree 12 := .split 19 0x9764a42131204076647542755471b7613270a475a765b1a27152615270526052a251a6215021 1 10 (150398595751435) box30597_12_gram51 box30597_12_gram52
private theorem box30597_12_gram50_checked : box30597_12_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram50_run box30597_12_gram50_left_eq box30597_12_gram50_right_eq box30597_12_gram51_checked box30597_12_gram52_checked

private def box30597_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram49_right.bind (run row30597Orientation.signs 32 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370537073a8a37073a89764b4a2a471a37031204076a4756475427573545471b761b061a7515370327073205320b1a27152615270526052a251a051a62150213210))).map Grid.toRows)
private def box30597_12_gram53_run0 : Option (Grid 12) := box30597_12_gram53_run0Rows.map Grid.ofRows
private theorem box30597_12_gram53_run0_eq : (box30597_12_gram49_right.bind (run row30597Orientation.signs 32 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370537073a8a37073a89764b4a2a471a37031204076a4756475427573545471b761b061a7515370327073205320b1a27152615270526052a251a051a62150213210)) = box30597_12_gram53_run0 := by decide +kernel

private def box30597_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram53_run0.bind (run row30597Orientation.signs 32 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370))).map Grid.toRows)
private def box30597_12_gram53_run32 : Option (Grid 12) := box30597_12_gram53_run32Rows.map Grid.ofRows
private theorem box30597_12_gram53_run32_eq : (box30597_12_gram53_run0.bind (run row30597Orientation.signs 32 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370)) = box30597_12_gram53_run32 := by decide +kernel

private def box30597_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram53_run32.bind (run row30597Orientation.signs 6 0x70a8a0b6b093806363b1b361))).map Grid.toRows)
private def box30597_12_gram53_run64 : Option (Grid 12) := box30597_12_gram53_run64Rows.map Grid.ofRows
private theorem box30597_12_gram53_run64_eq : (box30597_12_gram53_run32.bind (run row30597Orientation.signs 6 0x70a8a0b6b093806363b1b361)) = box30597_12_gram53_run64 := by decide +kernel

private theorem box30597_12_gram53_run : box30597_12_gram49_right.bind (run row30597Orientation.signs 70 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370537073a8a37073a89764b4a2a471a37031204076a4756475427573545471b761b061a7515370327073205320b1a27152615270526052a251a051a62150213210) = box30597_12_gram53_run64 :=
  run_from_eq row30597Orientation.signs 32 38 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370537073a8a37073a89764b4a2a471a37031204076a4756475427573545471b761b061a7515370327073205320b1a27152615270526052a251a051a62150213210 box30597_12_gram53_run0_eq (run_from_eq row30597Orientation.signs 32 6 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370 box30597_12_gram53_run32_eq (box30597_12_gram53_run64_eq))

def box30597_12_gram53 : Tree 12 := .close 70 0x70a8a0b6b093806363b1b361b160316090b7b09363b1b3703170b760b16073a890b7b0939043b370a37043b973a8b0939043b361a3706370317043b973a8b361a3706370317073a86351a370537073a8a37073a89764b4a2a471a37031204076a4756475427573545471b761b061a7515370327073205320b1a27152615270526052a251a051a62150213210
private theorem box30597_12_gram53_checked : box30597_12_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram53_run (by decide +kernel)

def box30597_12_gram49 : Tree 12 := .split 1 0xa451 1 2 (126852106170244) box30597_12_gram50 box30597_12_gram53
private theorem box30597_12_gram49_checked : box30597_12_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram49_run box30597_12_gram49_left_eq box30597_12_gram49_right_eq box30597_12_gram50_checked box30597_12_gram53_checked

private theorem box30597_12_gram54_run : box30597_12_gram48_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram48_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram48_right

private def box30597_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram48_right 0 0 1 2 (126852106170244) false).map Grid.toRows)
private def box30597_12_gram54_left : Option (Grid 12) := box30597_12_gram54_leftRows.map Grid.ofRows
private theorem box30597_12_gram54_left_eq : splitChild? row30597Orientation.signs box30597_12_gram48_right 0 0 1 2 (126852106170244) false = box30597_12_gram54_left := by decide +kernel

private def box30597_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram48_right 0 0 1 2 (126852106170244) true).map Grid.toRows)
private def box30597_12_gram54_right : Option (Grid 12) := box30597_12_gram54_rightRows.map Grid.ofRows
private theorem box30597_12_gram54_right_eq : splitChild? row30597Orientation.signs box30597_12_gram48_right 0 0 1 2 (126852106170244) true = box30597_12_gram54_right := by decide +kernel

private def box30597_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram54_left.bind (run row30597Orientation.signs 18 0x9764a32053203120407664755471b76163703270b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram55_run0 : Option (Grid 12) := box30597_12_gram55_run0Rows.map Grid.ofRows
private theorem box30597_12_gram55_run0_eq : (box30597_12_gram54_left.bind (run row30597Orientation.signs 18 0x9764a32053203120407664755471b76163703270b1a27152615270526052a251a0515021)) = box30597_12_gram55_run0 := by decide +kernel

private theorem box30597_12_gram55_run : box30597_12_gram54_left.bind (run row30597Orientation.signs 18 0x9764a32053203120407664755471b76163703270b1a27152615270526052a251a0515021) = box30597_12_gram55_run0 :=
  box30597_12_gram55_run0_eq

private def box30597_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram55_run0 0 0 1 10 (167024868373493) false).map Grid.toRows)
private def box30597_12_gram55_left : Option (Grid 12) := box30597_12_gram55_leftRows.map Grid.ofRows
private theorem box30597_12_gram55_left_eq : splitChild? row30597Orientation.signs box30597_12_gram55_run0 0 0 1 10 (167024868373493) false = box30597_12_gram55_left := by decide +kernel

private def box30597_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram55_run0 0 0 1 10 (167024868373493) true).map Grid.toRows)
private def box30597_12_gram55_right : Option (Grid 12) := box30597_12_gram55_rightRows.map Grid.ofRows
private theorem box30597_12_gram55_right_eq : splitChild? row30597Orientation.signs box30597_12_gram55_run0 0 0 1 10 (167024868373493) true = box30597_12_gram55_right := by decide +kernel

private def box30597_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram55_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b0b1603160b09363b16321b370635073a890b7b093b061b321a370537073a890b7b093b1a2b761b261b0619041b321a32091b7b1a2a751a251a051a621))).map Grid.toRows)
private def box30597_12_gram56_run0 : Option (Grid 12) := box30597_12_gram56_run0Rows.map Grid.ofRows
private theorem box30597_12_gram56_run0_eq : (box30597_12_gram55_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b0b1603160b09363b16321b370635073a890b7b093b061b321a370537073a890b7b093b1a2b761b261b0619041b321a32091b7b1a2a751a251a051a621)) = box30597_12_gram56_run0 := by decide +kernel

private def box30597_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram56_run0.bind (run row30597Orientation.signs 3 0x70a8a7658063))).map Grid.toRows)
private def box30597_12_gram56_run32 : Option (Grid 12) := box30597_12_gram56_run32Rows.map Grid.ofRows
private theorem box30597_12_gram56_run32_eq : (box30597_12_gram56_run0.bind (run row30597Orientation.signs 3 0x70a8a7658063)) = box30597_12_gram56_run32 := by decide +kernel

private theorem box30597_12_gram56_run : box30597_12_gram55_left.bind (run row30597Orientation.signs 35 0x70a8a765806363b1a6b0b1603160b09363b16321b370635073a890b7b093b061b321a370537073a890b7b093b1a2b761b261b0619041b321a32091b7b1a2a751a251a051a621) = box30597_12_gram56_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0x70a8a765806363b1a6b0b1603160b09363b16321b370635073a890b7b093b061b321a370537073a890b7b093b1a2b761b261b0619041b321a32091b7b1a2a751a251a051a621 box30597_12_gram56_run0_eq (box30597_12_gram56_run32_eq)

def box30597_12_gram56 : Tree 12 := .close 35 0x70a8a765806363b1a6b0b1603160b09363b16321b370635073a890b7b093b061b321a370537073a890b7b093b1a2b761b261b0619041b321a32091b7b1a2a751a251a051a621
private theorem box30597_12_gram56_checked : box30597_12_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram56_run (by decide +kernel)

private def box30597_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram55_right.bind (run row30597Orientation.signs 32 0xa675a6b0a780b093806363b1b3616370316073a890b7b09363b1b761b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a251a051))).map Grid.toRows)
private def box30597_12_gram57_run0 : Option (Grid 12) := box30597_12_gram57_run0Rows.map Grid.ofRows
private theorem box30597_12_gram57_run0_eq : (box30597_12_gram55_right.bind (run row30597Orientation.signs 32 0xa675a6b0a780b093806363b1b3616370316073a890b7b09363b1b761b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a251a051)) = box30597_12_gram57_run0 := by decide +kernel

private def box30597_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram57_run0.bind (run row30597Orientation.signs 1 0xa675))).map Grid.toRows)
private def box30597_12_gram57_run32 : Option (Grid 12) := box30597_12_gram57_run32Rows.map Grid.ofRows
private theorem box30597_12_gram57_run32_eq : (box30597_12_gram57_run0.bind (run row30597Orientation.signs 1 0xa675)) = box30597_12_gram57_run32 := by decide +kernel

private theorem box30597_12_gram57_run : box30597_12_gram55_right.bind (run row30597Orientation.signs 33 0xa675a6b0a780b093806363b1b3616370316073a890b7b09363b1b761b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a251a051) = box30597_12_gram57_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xa675a6b0a780b093806363b1b3616370316073a890b7b09363b1b761b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a251a051 box30597_12_gram57_run0_eq (box30597_12_gram57_run32_eq)

def box30597_12_gram57 : Tree 12 := .close 33 0xa675a6b0a780b093806363b1b3616370316073a890b7b09363b1b761b06190416321b370a370635073a891b7b1a2b761b261a370537073a8b1a2b0a2a751a251a051
private theorem box30597_12_gram57_checked : box30597_12_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram57_run (by decide +kernel)

def box30597_12_gram55 : Tree 12 := .split 18 0x9764a32053203120407664755471b76163703270b1a27152615270526052a251a0515021 1 10 (167024868373493) box30597_12_gram56 box30597_12_gram57
private theorem box30597_12_gram55_checked : box30597_12_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram55_run box30597_12_gram55_left_eq box30597_12_gram55_right_eq box30597_12_gram56_checked box30597_12_gram57_checked

private def box30597_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram54_right.bind (run row30597Orientation.signs 32 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1b361a3706370317073a8a37073a863716351a370537073a891b79764a3205320312064755471b761b061a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_12_gram58_run0 : Option (Grid 12) := box30597_12_gram58_run0Rows.map Grid.ofRows
private theorem box30597_12_gram58_run0_eq : (box30597_12_gram54_right.bind (run row30597Orientation.signs 32 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1b361a3706370317073a8a37073a863716351a370537073a891b79764a3205320312064755471b761b061a7513270b1a27152615270526052a251a05150213210)) = box30597_12_gram58_run0 := by decide +kernel

private def box30597_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram58_run0.bind (run row30597Orientation.signs 23 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1))).map Grid.toRows)
private def box30597_12_gram58_run32 : Option (Grid 12) := box30597_12_gram58_run32Rows.map Grid.ofRows
private theorem box30597_12_gram58_run32_eq : (box30597_12_gram58_run0.bind (run row30597Orientation.signs 23 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1)) = box30597_12_gram58_run32 := by decide +kernel

private theorem box30597_12_gram58_run : box30597_12_gram54_right.bind (run row30597Orientation.signs 55 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1b361a3706370317073a8a37073a863716351a370537073a891b79764a3205320312064755471b761b061a7513270b1a27152615270526052a251a05150213210) = box30597_12_gram58_run32 :=
  run_from_eq row30597Orientation.signs 32 23 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1b361a3706370317073a8a37073a863716351a370537073a891b79764a3205320312064755471b761b061a7513270b1a27152615270526052a251a05150213210 box30597_12_gram58_run0_eq (box30597_12_gram58_run32_eq)

def box30597_12_gram58 : Tree 12 := .close 55 0xa0b6a675b093a672b3619031a7806370b160316073a870a891b3b093806363b1b3619031a3706370316073a863b1b361a3706370317073a8a37073a863716351a370537073a891b79764a3205320312064755471b761b061a7513270b1a27152615270526052a251a05150213210
private theorem box30597_12_gram58_checked : box30597_12_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram58_run (by decide +kernel)

def box30597_12_gram54 : Tree 12 := .split 0 0x0 1 2 (126852106170244) box30597_12_gram55 box30597_12_gram58
private theorem box30597_12_gram54_checked : box30597_12_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram54_run box30597_12_gram54_left_eq box30597_12_gram54_right_eq box30597_12_gram55_checked box30597_12_gram58_checked

def box30597_12_gram48 : Tree 12 := .split 3 0x645254717152 1 10 (158711732062464) box30597_12_gram49 box30597_12_gram54
private theorem box30597_12_gram48_checked : box30597_12_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram48_run box30597_12_gram48_left_eq box30597_12_gram48_right_eq box30597_12_gram49_checked box30597_12_gram54_checked

private def box30597_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram47_right.bind (run row30597Orientation.signs 3 0xb1a531203210))).map Grid.toRows)
private def box30597_12_gram59_run0 : Option (Grid 12) := box30597_12_gram59_run0Rows.map Grid.ofRows
private theorem box30597_12_gram59_run0_eq : (box30597_12_gram47_right.bind (run row30597Orientation.signs 3 0xb1a531203210)) = box30597_12_gram59_run0 := by decide +kernel

private theorem box30597_12_gram59_run : box30597_12_gram47_right.bind (run row30597Orientation.signs 3 0xb1a531203210) = box30597_12_gram59_run0 :=
  box30597_12_gram59_run0_eq

private def box30597_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram59_run0 0 0 1 10 (158711732062464) false).map Grid.toRows)
private def box30597_12_gram59_left : Option (Grid 12) := box30597_12_gram59_leftRows.map Grid.ofRows
private theorem box30597_12_gram59_left_eq : splitChild? row30597Orientation.signs box30597_12_gram59_run0 0 0 1 10 (158711732062464) false = box30597_12_gram59_left := by decide +kernel

private def box30597_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram59_run0 0 0 1 10 (158711732062464) true).map Grid.toRows)
private def box30597_12_gram59_right : Option (Grid 12) := box30597_12_gram59_rightRows.map Grid.ofRows
private theorem box30597_12_gram59_right_eq : splitChild? row30597Orientation.signs box30597_12_gram59_run0 0 0 1 10 (158711732062464) true = box30597_12_gram59_right := by decide +kernel

private theorem box30597_12_gram60_run : box30597_12_gram59_left.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram59_left :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram59_left

private def box30597_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram59_left 0 0 1 2 (155493238911167) false).map Grid.toRows)
private def box30597_12_gram60_left : Option (Grid 12) := box30597_12_gram60_leftRows.map Grid.ofRows
private theorem box30597_12_gram60_left_eq : splitChild? row30597Orientation.signs box30597_12_gram59_left 0 0 1 2 (155493238911167) false = box30597_12_gram60_left := by decide +kernel

private def box30597_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram59_left 0 0 1 2 (155493238911167) true).map Grid.toRows)
private def box30597_12_gram60_right : Option (Grid 12) := box30597_12_gram60_rightRows.map Grid.ofRows
private theorem box30597_12_gram60_right_eq : splitChild? row30597Orientation.signs box30597_12_gram59_left 0 0 1 2 (155493238911167) true = box30597_12_gram60_right := by decide +kernel

private def box30597_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram60_left.bind (run row30597Orientation.signs 32 0x61b3b173b37163717360316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram61_run0 : Option (Grid 12) := box30597_12_gram61_run0Rows.map Grid.ofRows
private theorem box30597_12_gram61_run0_eq : (box30597_12_gram60_left.bind (run row30597Orientation.signs 32 0x61b3b173b37163717360316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_12_gram61_run0 := by decide +kernel

private theorem box30597_12_gram61_run : box30597_12_gram60_left.bind (run row30597Orientation.signs 32 0x61b3b173b37163717360316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_12_gram61_run0 :=
  box30597_12_gram61_run0_eq

def box30597_12_gram61 : Tree 12 := .close 32 0x61b3b173b37163717360316073a863b1b371a3706370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_12_gram61_checked : box30597_12_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram61_run (by decide +kernel)

private def box30597_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram60_right.bind (run row30597Orientation.signs 26 0xb210b083b371b8618061317073a881a78175a37085a773545471b761b061a751537053206175b1a2715270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram62_run0 : Option (Grid 12) := box30597_12_gram62_run0Rows.map Grid.ofRows
private theorem box30597_12_gram62_run0_eq : (box30597_12_gram60_right.bind (run row30597Orientation.signs 26 0xb210b083b371b8618061317073a881a78175a37085a773545471b761b061a751537053206175b1a2715270526052a251a0515021)) = box30597_12_gram62_run0 := by decide +kernel

private theorem box30597_12_gram62_run : box30597_12_gram60_right.bind (run row30597Orientation.signs 26 0xb210b083b371b8618061317073a881a78175a37085a773545471b761b061a751537053206175b1a2715270526052a251a0515021) = box30597_12_gram62_run0 :=
  box30597_12_gram62_run0_eq

def box30597_12_gram62 : Tree 12 := .close 26 0xb210b083b371b8618061317073a881a78175a37085a773545471b761b061a751537053206175b1a2715270526052a251a0515021
private theorem box30597_12_gram62_checked : box30597_12_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram62_run (by decide +kernel)

def box30597_12_gram60 : Tree 12 := .split 0 0x0 1 2 (155493238911167) box30597_12_gram61 box30597_12_gram62
private theorem box30597_12_gram60_checked : box30597_12_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram60_run box30597_12_gram60_left_eq box30597_12_gram60_right_eq box30597_12_gram61_checked box30597_12_gram62_checked

private def box30597_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram59_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box30597_12_gram63_run0 : Option (Grid 12) := box30597_12_gram63_run0Rows.map Grid.ofRows
private theorem box30597_12_gram63_run0_eq : (box30597_12_gram59_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_12_gram63_run0 := by decide +kernel

private theorem box30597_12_gram63_run : box30597_12_gram59_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_12_gram63_run0 :=
  box30597_12_gram63_run0_eq

private def box30597_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram63_run0 0 0 1 2 (155493238911167) false).map Grid.toRows)
private def box30597_12_gram63_left : Option (Grid 12) := box30597_12_gram63_leftRows.map Grid.ofRows
private theorem box30597_12_gram63_left_eq : splitChild? row30597Orientation.signs box30597_12_gram63_run0 0 0 1 2 (155493238911167) false = box30597_12_gram63_left := by decide +kernel

private def box30597_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram63_run0 0 0 1 2 (155493238911167) true).map Grid.toRows)
private def box30597_12_gram63_right : Option (Grid 12) := box30597_12_gram63_rightRows.map Grid.ofRows
private theorem box30597_12_gram63_right_eq : splitChild? row30597Orientation.signs box30597_12_gram63_run0 0 0 1 2 (155493238911167) true = box30597_12_gram63_right := by decide +kernel

private def box30597_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram63_left.bind (run row30597Orientation.signs 32 0x63b163703160b12073a870a8a387b073806373b163b1b371a371316063b1b371317073a8a370637073a86371a370317073a8a37073545471b761b061a7515370732063205310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram64_run0 : Option (Grid 12) := box30597_12_gram64_run0Rows.map Grid.ofRows
private theorem box30597_12_gram64_run0_eq : (box30597_12_gram63_left.bind (run row30597Orientation.signs 32 0x63b163703160b12073a870a8a387b073806373b163b1b371a371316063b1b371317073a8a370637073a86371a370317073a8a37073545471b761b061a7515370732063205310b1a27152615270526052a251a0515021)) = box30597_12_gram64_run0 := by decide +kernel

private def box30597_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram64_run0.bind (run row30597Orientation.signs 11 0x63b163703160b12073a870a8a387b073806373b163b1))).map Grid.toRows)
private def box30597_12_gram64_run32 : Option (Grid 12) := box30597_12_gram64_run32Rows.map Grid.ofRows
private theorem box30597_12_gram64_run32_eq : (box30597_12_gram64_run0.bind (run row30597Orientation.signs 11 0x63b163703160b12073a870a8a387b073806373b163b1)) = box30597_12_gram64_run32 := by decide +kernel

private theorem box30597_12_gram64_run : box30597_12_gram63_left.bind (run row30597Orientation.signs 43 0x63b163703160b12073a870a8a387b073806373b163b1b371a371316063b1b371317073a8a370637073a86371a370317073a8a37073545471b761b061a7515370732063205310b1a27152615270526052a251a0515021) = box30597_12_gram64_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0x63b163703160b12073a870a8a387b073806373b163b1b371a371316063b1b371317073a8a370637073a86371a370317073a8a37073545471b761b061a7515370732063205310b1a27152615270526052a251a0515021 box30597_12_gram64_run0_eq (box30597_12_gram64_run32_eq)

def box30597_12_gram64 : Tree 12 := .close 43 0x63b163703160b12073a870a8a387b073806373b163b1b371a371316063b1b371317073a8a370637073a86371a370317073a8a37073545471b761b061a7515370732063205310b1a27152615270526052a251a0515021
private theorem box30597_12_gram64_checked : box30597_12_gram64.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram64_run (by decide +kernel)

private def box30597_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram63_right.bind (run row30597Orientation.signs 26 0x71a5a785857185ba81a781a5a785b871b861816085a780a780a6a675b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram65_run0 : Option (Grid 12) := box30597_12_gram65_run0Rows.map Grid.ofRows
private theorem box30597_12_gram65_run0_eq : (box30597_12_gram63_right.bind (run row30597Orientation.signs 26 0x71a5a785857185ba81a781a5a785b871b861816085a780a780a6a675b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_12_gram65_run0 := by decide +kernel

private theorem box30597_12_gram65_run : box30597_12_gram63_right.bind (run row30597Orientation.signs 26 0x71a5a785857185ba81a781a5a785b871b861816085a780a780a6a675b175b571b761a751b1a27152615270526052a251a0515021) = box30597_12_gram65_run0 :=
  box30597_12_gram65_run0_eq

def box30597_12_gram65 : Tree 12 := .close 26 0x71a5a785857185ba81a781a5a785b871b861816085a780a780a6a675b175b571b761a751b1a27152615270526052a251a0515021
private theorem box30597_12_gram65_checked : box30597_12_gram65.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram65_run (by decide +kernel)

def box30597_12_gram63 : Tree 12 := .split 1 0x81a5 1 2 (155493238911167) box30597_12_gram64 box30597_12_gram65
private theorem box30597_12_gram63_checked : box30597_12_gram63.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram63_run box30597_12_gram63_left_eq box30597_12_gram63_right_eq box30597_12_gram64_checked box30597_12_gram65_checked

def box30597_12_gram59 : Tree 12 := .split 3 0xb1a531203210 1 10 (158711732062464) box30597_12_gram60 box30597_12_gram63
private theorem box30597_12_gram59_checked : box30597_12_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram59_run box30597_12_gram59_left_eq box30597_12_gram59_right_eq box30597_12_gram60_checked box30597_12_gram63_checked

def box30597_12_gram47 : Tree 12 := .split 0 0x0 1 2 (141172672540706) box30597_12_gram48 box30597_12_gram59
theorem box30597_12_gram47_checked : box30597_12_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram47_run box30597_12_gram47_left_eq box30597_12_gram47_right_eq box30597_12_gram48_checked box30597_12_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
