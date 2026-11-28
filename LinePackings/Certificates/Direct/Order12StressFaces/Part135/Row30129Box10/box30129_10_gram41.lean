module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_10_gram41_run : box30129_10_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram3_right

private def box30129_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram3_right 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box30129_10_gram41_left : Option (Grid 12) := box30129_10_gram41_leftRows.map Grid.ofRows
private theorem box30129_10_gram41_left_eq : splitChild? row30129Orientation.signs box30129_10_gram3_right 0 0 4 5 (72829797055200) false = box30129_10_gram41_left := by decide +kernel

private def box30129_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram3_right 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box30129_10_gram41_right : Option (Grid 12) := box30129_10_gram41_rightRows.map Grid.ofRows
private theorem box30129_10_gram41_right_eq : splitChild? row30129Orientation.signs box30129_10_gram3_right 0 0 4 5 (72829797055200) true = box30129_10_gram41_right := by decide +kernel

private def box30129_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram41_left.bind (run row30129Orientation.signs 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154))).map Grid.toRows)
private def box30129_10_gram42_run0 : Option (Grid 12) := box30129_10_gram42_run0Rows.map Grid.ofRows
private theorem box30129_10_gram42_run0_eq : (box30129_10_gram41_left.bind (run row30129Orientation.signs 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154)) = box30129_10_gram42_run0 := by decide +kernel

private theorem box30129_10_gram42_run : box30129_10_gram41_left.bind (run row30129Orientation.signs 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154) = box30129_10_gram42_run0 :=
  box30129_10_gram42_run0_eq

def box30129_10_gram42 : Tree 12 := .close 18 0x758485748754549187b974b9b48798b475b4b784b754875491545491b495b48575949154
private theorem box30129_10_gram42_checked : box30129_10_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram42_run (by decide +kernel)

private theorem box30129_10_gram43_run : box30129_10_gram41_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram41_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram41_right

private def box30129_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram41_right 0 0 2 8 (-172140495013778) false).map Grid.toRows)
private def box30129_10_gram43_left : Option (Grid 12) := box30129_10_gram43_leftRows.map Grid.ofRows
private theorem box30129_10_gram43_left_eq : splitChild? row30129Orientation.signs box30129_10_gram41_right 0 0 2 8 (-172140495013778) false = box30129_10_gram43_left := by decide +kernel

private def box30129_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram41_right 0 0 2 8 (-172140495013778) true).map Grid.toRows)
private def box30129_10_gram43_right : Option (Grid 12) := box30129_10_gram43_rightRows.map Grid.ofRows
private theorem box30129_10_gram43_right_eq : splitChild? row30129Orientation.signs box30129_10_gram41_right 0 0 2 8 (-172140495013778) true = box30129_10_gram43_right := by decide +kernel

private def box30129_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram43_left.bind (run row30129Orientation.signs 6 0x865265828652658285628652))).map Grid.toRows)
private def box30129_10_gram44_run0 : Option (Grid 12) := box30129_10_gram44_run0Rows.map Grid.ofRows
private theorem box30129_10_gram44_run0_eq : (box30129_10_gram43_left.bind (run row30129Orientation.signs 6 0x865265828652658285628652)) = box30129_10_gram44_run0 := by decide +kernel

private theorem box30129_10_gram44_run : box30129_10_gram43_left.bind (run row30129Orientation.signs 6 0x865265828652658285628652) = box30129_10_gram44_run0 :=
  box30129_10_gram44_run0_eq

private def box30129_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram44_run0 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box30129_10_gram44_left : Option (Grid 12) := box30129_10_gram44_leftRows.map Grid.ofRows
private theorem box30129_10_gram44_left_eq : splitChild? row30129Orientation.signs box30129_10_gram44_run0 0 0 4 5 (94945605382629) false = box30129_10_gram44_left := by decide +kernel

private def box30129_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram44_run0 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box30129_10_gram44_right : Option (Grid 12) := box30129_10_gram44_rightRows.map Grid.ofRows
private theorem box30129_10_gram44_right_eq : splitChild? row30129Orientation.signs box30129_10_gram44_run0 0 0 4 5 (94945605382629) true = box30129_10_gram44_right := by decide +kernel

private theorem box30129_10_gram45_run : box30129_10_gram44_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram44_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram44_left

private def box30129_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram44_left 0 0 5 8 (-65019563286482) false).map Grid.toRows)
private def box30129_10_gram45_left : Option (Grid 12) := box30129_10_gram45_leftRows.map Grid.ofRows
private theorem box30129_10_gram45_left_eq : splitChild? row30129Orientation.signs box30129_10_gram44_left 0 0 5 8 (-65019563286482) false = box30129_10_gram45_left := by decide +kernel

private def box30129_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram44_left 0 0 5 8 (-65019563286482) true).map Grid.toRows)
private def box30129_10_gram45_right : Option (Grid 12) := box30129_10_gram45_rightRows.map Grid.ofRows
private theorem box30129_10_gram45_right_eq : splitChild? row30129Orientation.signs box30129_10_gram44_left 0 0 5 8 (-65019563286482) true = box30129_10_gram45_right := by decide +kernel

private def box30129_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram45_left.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_10_gram46_run0 : Option (Grid 12) := box30129_10_gram46_run0Rows.map Grid.ofRows
private theorem box30129_10_gram46_run0_eq : (box30129_10_gram45_left.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_10_gram46_run0 := by decide +kernel

private theorem box30129_10_gram46_run : box30129_10_gram45_left.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_10_gram46_run0 :=
  box30129_10_gram46_run0_eq

def box30129_10_gram46 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_10_gram46_checked : box30129_10_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram46_run (by decide +kernel)

private def box30129_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram45_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_10_gram47_run0 : Option (Grid 12) := box30129_10_gram47_run0Rows.map Grid.ofRows
private theorem box30129_10_gram47_run0_eq : (box30129_10_gram45_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_10_gram47_run0 := by decide +kernel

private theorem box30129_10_gram47_run : box30129_10_gram45_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_10_gram47_run0 :=
  box30129_10_gram47_run0_eq

def box30129_10_gram47 : Tree 12 := .close 2 0x856265b8
private theorem box30129_10_gram47_checked : box30129_10_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram47_run (by decide +kernel)

def box30129_10_gram45 : Tree 12 := .split 0 0x0 5 8 (-65019563286482) box30129_10_gram46 box30129_10_gram47
private theorem box30129_10_gram45_checked : box30129_10_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram45_run box30129_10_gram45_left_eq box30129_10_gram45_right_eq box30129_10_gram46_checked box30129_10_gram47_checked

private theorem box30129_10_gram48_run : box30129_10_gram44_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram44_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram44_right

private def box30129_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram44_right 0 0 5 8 (-65019563286482) false).map Grid.toRows)
private def box30129_10_gram48_left : Option (Grid 12) := box30129_10_gram48_leftRows.map Grid.ofRows
private theorem box30129_10_gram48_left_eq : splitChild? row30129Orientation.signs box30129_10_gram44_right 0 0 5 8 (-65019563286482) false = box30129_10_gram48_left := by decide +kernel

private def box30129_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram44_right 0 0 5 8 (-65019563286482) true).map Grid.toRows)
private def box30129_10_gram48_right : Option (Grid 12) := box30129_10_gram48_rightRows.map Grid.ofRows
private theorem box30129_10_gram48_right_eq : splitChild? row30129Orientation.signs box30129_10_gram44_right 0 0 5 8 (-65019563286482) true = box30129_10_gram48_right := by decide +kernel

private def box30129_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram48_left.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_10_gram49_run0 : Option (Grid 12) := box30129_10_gram49_run0Rows.map Grid.ofRows
private theorem box30129_10_gram49_run0_eq : (box30129_10_gram48_left.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_10_gram49_run0 := by decide +kernel

private theorem box30129_10_gram49_run : box30129_10_gram48_left.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_10_gram49_run0 :=
  box30129_10_gram49_run0_eq

def box30129_10_gram49 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_10_gram49_checked : box30129_10_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram49_run (by decide +kernel)

private def box30129_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram48_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_10_gram50_run0 : Option (Grid 12) := box30129_10_gram50_run0Rows.map Grid.ofRows
private theorem box30129_10_gram50_run0_eq : (box30129_10_gram48_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_10_gram50_run0 := by decide +kernel

private theorem box30129_10_gram50_run : box30129_10_gram48_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_10_gram50_run0 :=
  box30129_10_gram50_run0_eq

def box30129_10_gram50 : Tree 12 := .close 2 0x856265b8
private theorem box30129_10_gram50_checked : box30129_10_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram50_run (by decide +kernel)

def box30129_10_gram48 : Tree 12 := .split 0 0x0 5 8 (-65019563286482) box30129_10_gram49 box30129_10_gram50
private theorem box30129_10_gram48_checked : box30129_10_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram48_run box30129_10_gram48_left_eq box30129_10_gram48_right_eq box30129_10_gram49_checked box30129_10_gram50_checked

def box30129_10_gram44 : Tree 12 := .split 6 0x865265828652658285628652 4 5 (94945605382629) box30129_10_gram45 box30129_10_gram48
private theorem box30129_10_gram44_checked : box30129_10_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram44_run box30129_10_gram44_left_eq box30129_10_gram44_right_eq box30129_10_gram45_checked box30129_10_gram48_checked

private def box30129_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram43_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_10_gram51_run0 : Option (Grid 12) := box30129_10_gram51_run0Rows.map Grid.ofRows
private theorem box30129_10_gram51_run0_eq : (box30129_10_gram43_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_10_gram51_run0 := by decide +kernel

private theorem box30129_10_gram51_run : box30129_10_gram43_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_10_gram51_run0 :=
  box30129_10_gram51_run0_eq

private def box30129_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram51_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram51_left : Option (Grid 12) := box30129_10_gram51_leftRows.map Grid.ofRows
private theorem box30129_10_gram51_left_eq : splitChild? row30129Orientation.signs box30129_10_gram51_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram51_left := by decide +kernel

private def box30129_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram51_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram51_right : Option (Grid 12) := box30129_10_gram51_rightRows.map Grid.ofRows
private theorem box30129_10_gram51_right_eq : splitChild? row30129Orientation.signs box30129_10_gram51_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram51_right := by decide +kernel

private def box30129_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram51_left.bind (run row30129Orientation.signs 7 0x42b886b5b485b285b26565828652))).map Grid.toRows)
private def box30129_10_gram52_run0 : Option (Grid 12) := box30129_10_gram52_run0Rows.map Grid.ofRows
private theorem box30129_10_gram52_run0_eq : (box30129_10_gram51_left.bind (run row30129Orientation.signs 7 0x42b886b5b485b285b26565828652)) = box30129_10_gram52_run0 := by decide +kernel

private theorem box30129_10_gram52_run : box30129_10_gram51_left.bind (run row30129Orientation.signs 7 0x42b886b5b485b285b26565828652) = box30129_10_gram52_run0 :=
  box30129_10_gram52_run0_eq

private def box30129_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram52_run0 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box30129_10_gram52_left : Option (Grid 12) := box30129_10_gram52_leftRows.map Grid.ofRows
private theorem box30129_10_gram52_left_eq : splitChild? row30129Orientation.signs box30129_10_gram52_run0 0 0 4 5 (94945605382629) false = box30129_10_gram52_left := by decide +kernel

private def box30129_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram52_run0 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box30129_10_gram52_right : Option (Grid 12) := box30129_10_gram52_rightRows.map Grid.ofRows
private theorem box30129_10_gram52_right_eq : splitChild? row30129Orientation.signs box30129_10_gram52_run0 0 0 4 5 (94945605382629) true = box30129_10_gram52_right := by decide +kernel

private def box30129_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram52_left.bind (run row30129Orientation.signs 8 0x425186b52194658286b5915465828652))).map Grid.toRows)
private def box30129_10_gram53_run0 : Option (Grid 12) := box30129_10_gram53_run0Rows.map Grid.ofRows
private theorem box30129_10_gram53_run0_eq : (box30129_10_gram52_left.bind (run row30129Orientation.signs 8 0x425186b52194658286b5915465828652)) = box30129_10_gram53_run0 := by decide +kernel

private theorem box30129_10_gram53_run : box30129_10_gram52_left.bind (run row30129Orientation.signs 8 0x425186b52194658286b5915465828652) = box30129_10_gram53_run0 :=
  box30129_10_gram53_run0_eq

private def box30129_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram53_run0 0 0 2 8 (-154284903463280) false).map Grid.toRows)
private def box30129_10_gram53_left : Option (Grid 12) := box30129_10_gram53_leftRows.map Grid.ofRows
private theorem box30129_10_gram53_left_eq : splitChild? row30129Orientation.signs box30129_10_gram53_run0 0 0 2 8 (-154284903463280) false = box30129_10_gram53_left := by decide +kernel

private def box30129_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram53_run0 0 0 2 8 (-154284903463280) true).map Grid.toRows)
private def box30129_10_gram53_right : Option (Grid 12) := box30129_10_gram53_rightRows.map Grid.ofRows
private theorem box30129_10_gram53_right_eq : splitChild? row30129Orientation.signs box30129_10_gram53_run0 0 0 2 8 (-154284903463280) true = box30129_10_gram53_right := by decide +kernel

private def box30129_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram53_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_10_gram54_run0 : Option (Grid 12) := box30129_10_gram54_run0Rows.map Grid.ofRows
private theorem box30129_10_gram54_run0_eq : (box30129_10_gram53_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_10_gram54_run0 := by decide +kernel

private theorem box30129_10_gram54_run : box30129_10_gram53_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_10_gram54_run0 :=
  box30129_10_gram54_run0_eq

def box30129_10_gram54 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_10_gram54_checked : box30129_10_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram54_run (by decide +kernel)

private def box30129_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram53_right.bind (run row30129Orientation.signs 32 0xb165b594b184b56481646154b492b46261526451654161ba64b842b8b28686b5b485b2858165b19465828562865261526142425164b8b58686b5ba85a685b4852194a68265828562865242b8b28686b5b2856582))).map Grid.toRows)
private def box30129_10_gram55_run0 : Option (Grid 12) := box30129_10_gram55_run0Rows.map Grid.ofRows
private theorem box30129_10_gram55_run0_eq : (box30129_10_gram53_right.bind (run row30129Orientation.signs 32 0xb165b594b184b56481646154b492b46261526451654161ba64b842b8b28686b5b485b2858165b19465828562865261526142425164b8b58686b5ba85a685b4852194a68265828562865242b8b28686b5b2856582)) = box30129_10_gram55_run0 := by decide +kernel

private def box30129_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram55_run0.bind (run row30129Orientation.signs 10 0xb165b594b184b56481646154b492b46261526451))).map Grid.toRows)
private def box30129_10_gram55_run32 : Option (Grid 12) := box30129_10_gram55_run32Rows.map Grid.ofRows
private theorem box30129_10_gram55_run32_eq : (box30129_10_gram55_run0.bind (run row30129Orientation.signs 10 0xb165b594b184b56481646154b492b46261526451)) = box30129_10_gram55_run32 := by decide +kernel

private theorem box30129_10_gram55_run : box30129_10_gram53_right.bind (run row30129Orientation.signs 42 0xb165b594b184b56481646154b492b46261526451654161ba64b842b8b28686b5b485b2858165b19465828562865261526142425164b8b58686b5ba85a685b4852194a68265828562865242b8b28686b5b2856582) = box30129_10_gram55_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0xb165b594b184b56481646154b492b46261526451654161ba64b842b8b28686b5b485b2858165b19465828562865261526142425164b8b58686b5ba85a685b4852194a68265828562865242b8b28686b5b2856582 box30129_10_gram55_run0_eq (box30129_10_gram55_run32_eq)

def box30129_10_gram55 : Tree 12 := .close 42 0xb165b594b184b56481646154b492b46261526451654161ba64b842b8b28686b5b485b2858165b19465828562865261526142425164b8b58686b5ba85a685b4852194a68265828562865242b8b28686b5b2856582
private theorem box30129_10_gram55_checked : box30129_10_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram55_run (by decide +kernel)

def box30129_10_gram53 : Tree 12 := .split 8 0x425186b52194658286b5915465828652 2 8 (-154284903463280) box30129_10_gram54 box30129_10_gram55
private theorem box30129_10_gram53_checked : box30129_10_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram53_run box30129_10_gram53_left_eq box30129_10_gram53_right_eq box30129_10_gram54_checked box30129_10_gram55_checked

private def box30129_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram52_right.bind (run row30129Orientation.signs 12 0x8652425186b5b1942194658242b886b5b485915465828652))).map Grid.toRows)
private def box30129_10_gram56_run0 : Option (Grid 12) := box30129_10_gram56_run0Rows.map Grid.ofRows
private theorem box30129_10_gram56_run0_eq : (box30129_10_gram52_right.bind (run row30129Orientation.signs 12 0x8652425186b5b1942194658242b886b5b485915465828652)) = box30129_10_gram56_run0 := by decide +kernel

private theorem box30129_10_gram56_run : box30129_10_gram52_right.bind (run row30129Orientation.signs 12 0x8652425186b5b1942194658242b886b5b485915465828652) = box30129_10_gram56_run0 :=
  box30129_10_gram56_run0_eq

private def box30129_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram56_run0 0 0 2 8 (-154284903463280) false).map Grid.toRows)
private def box30129_10_gram56_left : Option (Grid 12) := box30129_10_gram56_leftRows.map Grid.ofRows
private theorem box30129_10_gram56_left_eq : splitChild? row30129Orientation.signs box30129_10_gram56_run0 0 0 2 8 (-154284903463280) false = box30129_10_gram56_left := by decide +kernel

private def box30129_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram56_run0 0 0 2 8 (-154284903463280) true).map Grid.toRows)
private def box30129_10_gram56_right : Option (Grid 12) := box30129_10_gram56_rightRows.map Grid.ofRows
private theorem box30129_10_gram56_right_eq : splitChild? row30129Orientation.signs box30129_10_gram56_run0 0 0 2 8 (-154284903463280) true = box30129_10_gram56_right := by decide +kernel

private def box30129_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram56_left.bind (run row30129Orientation.signs 4 0x865265b885628652))).map Grid.toRows)
private def box30129_10_gram57_run0 : Option (Grid 12) := box30129_10_gram57_run0Rows.map Grid.ofRows
private theorem box30129_10_gram57_run0_eq : (box30129_10_gram56_left.bind (run row30129Orientation.signs 4 0x865265b885628652)) = box30129_10_gram57_run0 := by decide +kernel

private theorem box30129_10_gram57_run : box30129_10_gram56_left.bind (run row30129Orientation.signs 4 0x865265b885628652) = box30129_10_gram57_run0 :=
  box30129_10_gram57_run0_eq

def box30129_10_gram57 : Tree 12 := .close 4 0x865265b885628652
private theorem box30129_10_gram57_checked : box30129_10_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram57_run (by decide +kernel)

private def box30129_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram56_right.bind (run row30129Orientation.signs 28 0xb594b564b492b46254616451654161ba64b842b8b1a6b28686b5ba85a685b485b285a682658285628652b1526152614264b8b28686b56582))).map Grid.toRows)
private def box30129_10_gram58_run0 : Option (Grid 12) := box30129_10_gram58_run0Rows.map Grid.ofRows
private theorem box30129_10_gram58_run0_eq : (box30129_10_gram56_right.bind (run row30129Orientation.signs 28 0xb594b564b492b46254616451654161ba64b842b8b1a6b28686b5ba85a685b485b285a682658285628652b1526152614264b8b28686b56582)) = box30129_10_gram58_run0 := by decide +kernel

private theorem box30129_10_gram58_run : box30129_10_gram56_right.bind (run row30129Orientation.signs 28 0xb594b564b492b46254616451654161ba64b842b8b1a6b28686b5ba85a685b485b285a682658285628652b1526152614264b8b28686b56582) = box30129_10_gram58_run0 :=
  box30129_10_gram58_run0_eq

def box30129_10_gram58 : Tree 12 := .close 28 0xb594b564b492b46254616451654161ba64b842b8b1a6b28686b5ba85a685b485b285a682658285628652b1526152614264b8b28686b56582
private theorem box30129_10_gram58_checked : box30129_10_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram58_run (by decide +kernel)

def box30129_10_gram56 : Tree 12 := .split 12 0x8652425186b5b1942194658242b886b5b485915465828652 2 8 (-154284903463280) box30129_10_gram57 box30129_10_gram58
private theorem box30129_10_gram56_checked : box30129_10_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram56_run box30129_10_gram56_left_eq box30129_10_gram56_right_eq box30129_10_gram57_checked box30129_10_gram58_checked

def box30129_10_gram52 : Tree 12 := .split 7 0x42b886b5b485b285b26565828652 4 5 (94945605382629) box30129_10_gram53 box30129_10_gram56
private theorem box30129_10_gram52_checked : box30129_10_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram52_run box30129_10_gram52_left_eq box30129_10_gram52_right_eq box30129_10_gram53_checked box30129_10_gram56_checked

private def box30129_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram51_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_10_gram59_run0 : Option (Grid 12) := box30129_10_gram59_run0Rows.map Grid.ofRows
private theorem box30129_10_gram59_run0_eq : (box30129_10_gram51_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_10_gram59_run0 := by decide +kernel

private theorem box30129_10_gram59_run : box30129_10_gram51_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_10_gram59_run0 :=
  box30129_10_gram59_run0_eq

def box30129_10_gram59 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_10_gram59_checked : box30129_10_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram59_run (by decide +kernel)

def box30129_10_gram51 : Tree 12 := .split 2 0x65828652 5 8 (-54604030857070) box30129_10_gram52 box30129_10_gram59
private theorem box30129_10_gram51_checked : box30129_10_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram51_run box30129_10_gram51_left_eq box30129_10_gram51_right_eq box30129_10_gram52_checked box30129_10_gram59_checked

def box30129_10_gram43 : Tree 12 := .split 0 0x0 2 8 (-172140495013778) box30129_10_gram44 box30129_10_gram51
private theorem box30129_10_gram43_checked : box30129_10_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram43_run box30129_10_gram43_left_eq box30129_10_gram43_right_eq box30129_10_gram44_checked box30129_10_gram51_checked

def box30129_10_gram41 : Tree 12 := .split 0 0x0 4 5 (72829797055200) box30129_10_gram42 box30129_10_gram43
theorem box30129_10_gram41_checked : box30129_10_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram41_run box30129_10_gram41_left_eq box30129_10_gram41_right_eq box30129_10_gram42_checked box30129_10_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
