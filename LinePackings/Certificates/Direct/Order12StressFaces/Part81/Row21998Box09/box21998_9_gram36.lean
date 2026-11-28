module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09.Bounds

/-! # Gram checks for row 21998 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21998_9_gram36_run : box21998_9_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_9_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_9_gram2_right

private def box21998_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram2_right 0 0 0 8 (162505405643904) false).map Grid.toRows)
private def box21998_9_gram36_left : Option (Grid 12) := box21998_9_gram36_leftRows.map Grid.ofRows
private theorem box21998_9_gram36_left_eq : splitChild? row21998Orientation.signs box21998_9_gram2_right 0 0 0 8 (162505405643904) false = box21998_9_gram36_left := by decide +kernel

private def box21998_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram2_right 0 0 0 8 (162505405643904) true).map Grid.toRows)
private def box21998_9_gram36_right : Option (Grid 12) := box21998_9_gram36_rightRows.map Grid.ofRows
private theorem box21998_9_gram36_right_eq : splitChild? row21998Orientation.signs box21998_9_gram2_right 0 0 0 8 (162505405643904) true = box21998_9_gram36_right := by decide +kernel

private def box21998_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram36_left.bind (run row21998Orientation.signs 9 0x823181208210321021858521218082308510))).map Grid.toRows)
private def box21998_9_gram37_run0 : Option (Grid 12) := box21998_9_gram37_run0Rows.map Grid.ofRows
private theorem box21998_9_gram37_run0_eq : (box21998_9_gram36_left.bind (run row21998Orientation.signs 9 0x823181208210321021858521218082308510)) = box21998_9_gram37_run0 := by decide +kernel

private theorem box21998_9_gram37_run : box21998_9_gram36_left.bind (run row21998Orientation.signs 9 0x823181208210321021858521218082308510) = box21998_9_gram37_run0 :=
  box21998_9_gram37_run0_eq

def box21998_9_gram37 : Tree 12 := .close 9 0x823181208210321021858521218082308510
private theorem box21998_9_gram37_checked : box21998_9_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram37_run (by decide +kernel)

private def box21998_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram36_right.bind (run row21998Orientation.signs 2 0x90838130))).map Grid.toRows)
private def box21998_9_gram38_run0 : Option (Grid 12) := box21998_9_gram38_run0Rows.map Grid.ofRows
private theorem box21998_9_gram38_run0_eq : (box21998_9_gram36_right.bind (run row21998Orientation.signs 2 0x90838130)) = box21998_9_gram38_run0 := by decide +kernel

private theorem box21998_9_gram38_run : box21998_9_gram36_right.bind (run row21998Orientation.signs 2 0x90838130) = box21998_9_gram38_run0 :=
  box21998_9_gram38_run0_eq

private def box21998_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram38_run0 0 0 2 8 (157467080558182) false).map Grid.toRows)
private def box21998_9_gram38_left : Option (Grid 12) := box21998_9_gram38_leftRows.map Grid.ofRows
private theorem box21998_9_gram38_left_eq : splitChild? row21998Orientation.signs box21998_9_gram38_run0 0 0 2 8 (157467080558182) false = box21998_9_gram38_left := by decide +kernel

private def box21998_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram38_run0 0 0 2 8 (157467080558182) true).map Grid.toRows)
private def box21998_9_gram38_right : Option (Grid 12) := box21998_9_gram38_rightRows.map Grid.ofRows
private theorem box21998_9_gram38_right_eq : splitChild? row21998Orientation.signs box21998_9_gram38_run0 0 0 2 8 (157467080558182) true = box21998_9_gram38_right := by decide +kernel

private def box21998_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram38_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21998_9_gram39_run0 : Option (Grid 12) := box21998_9_gram39_run0Rows.map Grid.ofRows
private theorem box21998_9_gram39_run0_eq : (box21998_9_gram38_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_9_gram39_run0 := by decide +kernel

private theorem box21998_9_gram39_run : box21998_9_gram38_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_9_gram39_run0 :=
  box21998_9_gram39_run0_eq

private def box21998_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram39_run0 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box21998_9_gram39_left : Option (Grid 12) := box21998_9_gram39_leftRows.map Grid.ofRows
private theorem box21998_9_gram39_left_eq : splitChild? row21998Orientation.signs box21998_9_gram39_run0 0 0 0 8 (184993823925872) false = box21998_9_gram39_left := by decide +kernel

private def box21998_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram39_run0 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box21998_9_gram39_right : Option (Grid 12) := box21998_9_gram39_rightRows.map Grid.ofRows
private theorem box21998_9_gram39_right_eq : splitChild? row21998Orientation.signs box21998_9_gram39_run0 0 0 0 8 (184993823925872) true = box21998_9_gram39_right := by decide +kernel

private def box21998_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram39_left.bind (run row21998Orientation.signs 13 0x2153532132102153325153212190928191309083918021808130))).map Grid.toRows)
private def box21998_9_gram40_run0 : Option (Grid 12) := box21998_9_gram40_run0Rows.map Grid.ofRows
private theorem box21998_9_gram40_run0_eq : (box21998_9_gram39_left.bind (run row21998Orientation.signs 13 0x2153532132102153325153212190928191309083918021808130)) = box21998_9_gram40_run0 := by decide +kernel

private theorem box21998_9_gram40_run : box21998_9_gram39_left.bind (run row21998Orientation.signs 13 0x2153532132102153325153212190928191309083918021808130) = box21998_9_gram40_run0 :=
  box21998_9_gram40_run0_eq

private def box21998_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram40_run0 0 0 2 8 (134631344502999) false).map Grid.toRows)
private def box21998_9_gram40_left : Option (Grid 12) := box21998_9_gram40_leftRows.map Grid.ofRows
private theorem box21998_9_gram40_left_eq : splitChild? row21998Orientation.signs box21998_9_gram40_run0 0 0 2 8 (134631344502999) false = box21998_9_gram40_left := by decide +kernel

private def box21998_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram40_run0 0 0 2 8 (134631344502999) true).map Grid.toRows)
private def box21998_9_gram40_right : Option (Grid 12) := box21998_9_gram40_rightRows.map Grid.ofRows
private theorem box21998_9_gram40_right_eq : splitChild? row21998Orientation.signs box21998_9_gram40_run0 0 0 2 8 (134631344502999) true = box21998_9_gram40_right := by decide +kernel

private theorem box21998_9_gram41_run : box21998_9_gram40_left.bind (run row21998Orientation.signs 0 0x0) = box21998_9_gram40_left :=
  run_from_zero row21998Orientation.signs 0 box21998_9_gram40_left

private def box21998_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram40_left 0 0 0 8 (173749614784888) false).map Grid.toRows)
private def box21998_9_gram41_left : Option (Grid 12) := box21998_9_gram41_leftRows.map Grid.ofRows
private theorem box21998_9_gram41_left_eq : splitChild? row21998Orientation.signs box21998_9_gram40_left 0 0 0 8 (173749614784888) false = box21998_9_gram41_left := by decide +kernel

private def box21998_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram40_left 0 0 0 8 (173749614784888) true).map Grid.toRows)
private def box21998_9_gram41_right : Option (Grid 12) := box21998_9_gram41_rightRows.map Grid.ofRows
private theorem box21998_9_gram41_right_eq : splitChild? row21998Orientation.signs box21998_9_gram40_left 0 0 0 8 (173749614784888) true = box21998_9_gram41_right := by decide +kernel

private def box21998_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram41_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_9_gram42_run0 : Option (Grid 12) := box21998_9_gram42_run0Rows.map Grid.ofRows
private theorem box21998_9_gram42_run0_eq : (box21998_9_gram41_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_9_gram42_run0 := by decide +kernel

private theorem box21998_9_gram42_run : box21998_9_gram41_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_9_gram42_run0 :=
  box21998_9_gram42_run0_eq

def box21998_9_gram42 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_9_gram42_checked : box21998_9_gram42.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram42_run (by decide +kernel)

private def box21998_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram41_right.bind (run row21998Orientation.signs 12 0x823181203210218585318521812021858531852121808130))).map Grid.toRows)
private def box21998_9_gram43_run0 : Option (Grid 12) := box21998_9_gram43_run0Rows.map Grid.ofRows
private theorem box21998_9_gram43_run0_eq : (box21998_9_gram41_right.bind (run row21998Orientation.signs 12 0x823181203210218585318521812021858531852121808130)) = box21998_9_gram43_run0 := by decide +kernel

private theorem box21998_9_gram43_run : box21998_9_gram41_right.bind (run row21998Orientation.signs 12 0x823181203210218585318521812021858531852121808130) = box21998_9_gram43_run0 :=
  box21998_9_gram43_run0_eq

def box21998_9_gram43 : Tree 12 := .close 12 0x823181203210218585318521812021858531852121808130
private theorem box21998_9_gram43_checked : box21998_9_gram43.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram43_run (by decide +kernel)

def box21998_9_gram41 : Tree 12 := .split 0 0x0 0 8 (173749614784888) box21998_9_gram42 box21998_9_gram43
private theorem box21998_9_gram41_checked : box21998_9_gram41.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram41_run box21998_9_gram41_left_eq box21998_9_gram41_right_eq box21998_9_gram42_checked box21998_9_gram43_checked

private def box21998_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram40_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120))).map Grid.toRows)
private def box21998_9_gram44_run0 : Option (Grid 12) := box21998_9_gram44_run0Rows.map Grid.ofRows
private theorem box21998_9_gram44_run0_eq : (box21998_9_gram40_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120)) = box21998_9_gram44_run0 := by decide +kernel

private theorem box21998_9_gram44_run : box21998_9_gram40_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120) = box21998_9_gram44_run0 :=
  box21998_9_gram44_run0_eq

def box21998_9_gram44 : Tree 12 := .close 8 0x85325381328132518531852121808120
private theorem box21998_9_gram44_checked : box21998_9_gram44.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram44_run (by decide +kernel)

def box21998_9_gram40 : Tree 12 := .split 13 0x2153532132102153325153212190928191309083918021808130 2 8 (134631344502999) box21998_9_gram41 box21998_9_gram44
private theorem box21998_9_gram40_checked : box21998_9_gram40.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram40_run box21998_9_gram40_left_eq box21998_9_gram40_right_eq box21998_9_gram41_checked box21998_9_gram44_checked

private def box21998_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram39_right.bind (run row21998Orientation.signs 5 0x91309083918081308410))).map Grid.toRows)
private def box21998_9_gram45_run0 : Option (Grid 12) := box21998_9_gram45_run0Rows.map Grid.ofRows
private theorem box21998_9_gram45_run0_eq : (box21998_9_gram39_right.bind (run row21998Orientation.signs 5 0x91309083918081308410)) = box21998_9_gram45_run0 := by decide +kernel

private theorem box21998_9_gram45_run : box21998_9_gram39_right.bind (run row21998Orientation.signs 5 0x91309083918081308410) = box21998_9_gram45_run0 :=
  box21998_9_gram45_run0_eq

private def box21998_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram45_run0 0 0 2 8 (135108801608804) false).map Grid.toRows)
private def box21998_9_gram45_left : Option (Grid 12) := box21998_9_gram45_leftRows.map Grid.ofRows
private theorem box21998_9_gram45_left_eq : splitChild? row21998Orientation.signs box21998_9_gram45_run0 0 0 2 8 (135108801608804) false = box21998_9_gram45_left := by decide +kernel

private def box21998_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram45_run0 0 0 2 8 (135108801608804) true).map Grid.toRows)
private def box21998_9_gram45_right : Option (Grid 12) := box21998_9_gram45_rightRows.map Grid.ofRows
private theorem box21998_9_gram45_right_eq : splitChild? row21998Orientation.signs box21998_9_gram45_run0 0 0 2 8 (135108801608804) true = box21998_9_gram45_right := by decide +kernel

private theorem box21998_9_gram46_run : box21998_9_gram45_left.bind (run row21998Orientation.signs 0 0x0) = box21998_9_gram45_left :=
  run_from_zero row21998Orientation.signs 0 box21998_9_gram45_left

private def box21998_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram45_left 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box21998_9_gram46_left : Option (Grid 12) := box21998_9_gram46_leftRows.map Grid.ofRows
private theorem box21998_9_gram46_left_eq : splitChild? row21998Orientation.signs box21998_9_gram45_left 0 0 0 8 (196238033066856) false = box21998_9_gram46_left := by decide +kernel

private def box21998_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram45_left 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box21998_9_gram46_right : Option (Grid 12) := box21998_9_gram46_rightRows.map Grid.ofRows
private theorem box21998_9_gram46_right_eq : splitChild? row21998Orientation.signs box21998_9_gram45_left 0 0 0 8 (196238033066856) true = box21998_9_gram46_right := by decide +kernel

private def box21998_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram46_left.bind (run row21998Orientation.signs 16 0xb19884919781b85194609130b19871852185b0939083b8518531852121808130))).map Grid.toRows)
private def box21998_9_gram47_run0 : Option (Grid 12) := box21998_9_gram47_run0Rows.map Grid.ofRows
private theorem box21998_9_gram47_run0_eq : (box21998_9_gram46_left.bind (run row21998Orientation.signs 16 0xb19884919781b85194609130b19871852185b0939083b8518531852121808130)) = box21998_9_gram47_run0 := by decide +kernel

private theorem box21998_9_gram47_run : box21998_9_gram46_left.bind (run row21998Orientation.signs 16 0xb19884919781b85194609130b19871852185b0939083b8518531852121808130) = box21998_9_gram47_run0 :=
  box21998_9_gram47_run0_eq

private def box21998_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram47_run0 0 0 2 8 (123929662134115) false).map Grid.toRows)
private def box21998_9_gram47_left : Option (Grid 12) := box21998_9_gram47_leftRows.map Grid.ofRows
private theorem box21998_9_gram47_left_eq : splitChild? row21998Orientation.signs box21998_9_gram47_run0 0 0 2 8 (123929662134115) false = box21998_9_gram47_left := by decide +kernel

private def box21998_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram47_run0 0 0 2 8 (123929662134115) true).map Grid.toRows)
private def box21998_9_gram47_right : Option (Grid 12) := box21998_9_gram47_rightRows.map Grid.ofRows
private theorem box21998_9_gram47_right_eq : splitChild? row21998Orientation.signs box21998_9_gram47_run0 0 0 2 8 (123929662134115) true = box21998_9_gram47_right := by decide +kernel

private def box21998_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram47_left.bind (run row21998Orientation.signs 32 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b1986072b832b732409171909460a897b253768286914091978154815371719061909460718521856072768285215021769075329781719071857382708232808520))).map Grid.toRows)
private def box21998_9_gram48_run0 : Option (Grid 12) := box21998_9_gram48_run0Rows.map Grid.ofRows
private theorem box21998_9_gram48_run0_eq : (box21998_9_gram47_left.bind (run row21998Orientation.signs 32 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b1986072b832b732409171909460a897b253768286914091978154815371719061909460718521856072768285215021769075329781719071857382708232808520)) = box21998_9_gram48_run0 := by decide +kernel

private def box21998_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram48_run0.bind (run row21998Orientation.signs 32 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b198))).map Grid.toRows)
private def box21998_9_gram48_run32 : Option (Grid 12) := box21998_9_gram48_run32Rows.map Grid.ofRows
private theorem box21998_9_gram48_run32_eq : (box21998_9_gram48_run0.bind (run row21998Orientation.signs 32 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b198)) = box21998_9_gram48_run32 := by decide +kernel

private def box21998_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram48_run32.bind (run row21998Orientation.signs 25 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a1978475))).map Grid.toRows)
private def box21998_9_gram48_run64 : Option (Grid 12) := box21998_9_gram48_run64Rows.map Grid.ofRows
private theorem box21998_9_gram48_run64_eq : (box21998_9_gram48_run32.bind (run row21998Orientation.signs 25 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a1978475)) = box21998_9_gram48_run64 := by decide +kernel

private theorem box21998_9_gram48_run : box21998_9_gram47_left.bind (run row21998Orientation.signs 89 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b1986072b832b732409171909460a897b253768286914091978154815371719061909460718521856072768285215021769075329781719071857382708232808520) = box21998_9_gram48_run64 :=
  run_from_eq row21998Orientation.signs 32 57 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b1986072b832b732409171909460a897b253768286914091978154815371719061909460718521856072768285215021769075329781719071857382708232808520 box21998_9_gram48_run0_eq (run_from_eq row21998Orientation.signs 32 25 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b198 box21998_9_gram48_run32_eq (box21998_9_gram48_run64_eq))

private def box21998_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram48_run64 0 0 0 8 (190615928496364) false).map Grid.toRows)
private def box21998_9_gram48_left : Option (Grid 12) := box21998_9_gram48_leftRows.map Grid.ofRows
private theorem box21998_9_gram48_left_eq : splitChild? row21998Orientation.signs box21998_9_gram48_run64 0 0 0 8 (190615928496364) false = box21998_9_gram48_left := by decide +kernel

private def box21998_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram48_run64 0 0 0 8 (190615928496364) true).map Grid.toRows)
private def box21998_9_gram48_right : Option (Grid 12) := box21998_9_gram48_rightRows.map Grid.ofRows
private theorem box21998_9_gram48_right_eq : splitChild? row21998Orientation.signs box21998_9_gram48_run64 0 0 0 8 (190615928496364) true = box21998_9_gram48_right := by decide +kernel

private def box21998_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram48_left.bind (run row21998Orientation.signs 4 0x9781974194608130))).map Grid.toRows)
private def box21998_9_gram49_run0 : Option (Grid 12) := box21998_9_gram49_run0Rows.map Grid.ofRows
private theorem box21998_9_gram49_run0_eq : (box21998_9_gram48_left.bind (run row21998Orientation.signs 4 0x9781974194608130)) = box21998_9_gram49_run0 := by decide +kernel

private theorem box21998_9_gram49_run : box21998_9_gram48_left.bind (run row21998Orientation.signs 4 0x9781974194608130) = box21998_9_gram49_run0 :=
  box21998_9_gram49_run0_eq

def box21998_9_gram49 : Tree 12 := .close 4 0x9781974194608130
private theorem box21998_9_gram49_checked : box21998_9_gram49.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram49_run (by decide +kernel)

private def box21998_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram48_right.bind (run row21998Orientation.signs 10 0x7064607276917491709140919781946076408130))).map Grid.toRows)
private def box21998_9_gram50_run0 : Option (Grid 12) := box21998_9_gram50_run0Rows.map Grid.ofRows
private theorem box21998_9_gram50_run0_eq : (box21998_9_gram48_right.bind (run row21998Orientation.signs 10 0x7064607276917491709140919781946076408130)) = box21998_9_gram50_run0 := by decide +kernel

private theorem box21998_9_gram50_run : box21998_9_gram48_right.bind (run row21998Orientation.signs 10 0x7064607276917491709140919781946076408130) = box21998_9_gram50_run0 :=
  box21998_9_gram50_run0_eq

def box21998_9_gram50 : Tree 12 := .close 10 0x7064607276917491709140919781946076408130
private theorem box21998_9_gram50_checked : box21998_9_gram50.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram50_run (by decide +kernel)

def box21998_9_gram48 : Tree 12 := .split 89 0x74ba71a4a1746174a1826072a841b490749074baa2878475b05476828691409194715471a841b490946074bab4a7a197847561746072849140915471a941b4907490946074baa197768286914091a941b49061909460a19760724091a9419460a197768286914091b051a94161909460b1986072b832b732409171909460a897b253768286914091978154815371719061909460718521856072768285215021769075329781719071857382708232808520 0 8 (190615928496364) box21998_9_gram49 box21998_9_gram50
private theorem box21998_9_gram48_checked : box21998_9_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram48_run box21998_9_gram48_left_eq box21998_9_gram48_right_eq box21998_9_gram49_checked box21998_9_gram50_checked

private def box21998_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram47_right.bind (run row21998Orientation.signs 32 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b0518521532150217490719021909460321074bab1986592b19260927382b73275329781958154819281b85185217190219092103210b19871852185b2536582738270829281b85185215321328021808520))).map Grid.toRows)
private def box21998_9_gram51_run0 : Option (Grid 12) := box21998_9_gram51_run0Rows.map Grid.ofRows
private theorem box21998_9_gram51_run0_eq : (box21998_9_gram47_right.bind (run row21998Orientation.signs 32 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b0518521532150217490719021909460321074bab1986592b19260927382b73275329781958154819281b85185217190219092103210b19871852185b2536582738270829281b85185215321328021808520)) = box21998_9_gram51_run0 := by decide +kernel

private def box21998_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram51_run0.bind (run row21998Orientation.signs 26 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b05185215321502174907190219094603210))).map Grid.toRows)
private def box21998_9_gram51_run32 : Option (Grid 12) := box21998_9_gram51_run32Rows.map Grid.ofRows
private theorem box21998_9_gram51_run32_eq : (box21998_9_gram51_run0.bind (run row21998Orientation.signs 26 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b05185215321502174907190219094603210)) = box21998_9_gram51_run32 := by decide +kernel

private theorem box21998_9_gram51_run : box21998_9_gram47_right.bind (run row21998Orientation.signs 58 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b0518521532150217490719021909460321074bab1986592b19260927382b73275329781958154819281b85185217190219092103210b19871852185b2536582738270829281b85185215321328021808520) = box21998_9_gram51_run32 :=
  run_from_eq row21998Orientation.signs 32 26 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b0518521532150217490719021909460321074bab1986592b19260927382b73275329781958154819281b85185217190219092103210b19871852185b2536582738270829281b85185215321328021808520 box21998_9_gram51_run0_eq (box21998_9_gram51_run32_eq)

def box21998_9_gram51 : Tree 12 := .close 58 0x754074bab73240915481b4909460321073858475b253b09260527532409192815471b0518521532150217490719021909460321074bab1986592b19260927382b73275329781958154819281b85185217190219092103210b19871852185b2536582738270829281b85185215321328021808520
private theorem box21998_9_gram51_checked : box21998_9_gram51.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram51_run (by decide +kernel)

def box21998_9_gram47 : Tree 12 := .split 16 0xb19884919781b85194609130b19871852185b0939083b8518531852121808130 2 8 (123929662134115) box21998_9_gram48 box21998_9_gram51
private theorem box21998_9_gram47_checked : box21998_9_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram47_run box21998_9_gram47_left_eq box21998_9_gram47_right_eq box21998_9_gram48_checked box21998_9_gram51_checked

private def box21998_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram46_right.bind (run row21998Orientation.signs 20 0x76914391409197817190946097817190978171857532869161909130908373827082853232808130))).map Grid.toRows)
private def box21998_9_gram52_run0 : Option (Grid 12) := box21998_9_gram52_run0Rows.map Grid.ofRows
private theorem box21998_9_gram52_run0_eq : (box21998_9_gram46_right.bind (run row21998Orientation.signs 20 0x76914391409197817190946097817190978171857532869161909130908373827082853232808130)) = box21998_9_gram52_run0 := by decide +kernel

private theorem box21998_9_gram52_run : box21998_9_gram46_right.bind (run row21998Orientation.signs 20 0x76914391409197817190946097817190978171857532869161909130908373827082853232808130) = box21998_9_gram52_run0 :=
  box21998_9_gram52_run0_eq

private def box21998_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram52_run0 0 0 2 8 (123929662134115) false).map Grid.toRows)
private def box21998_9_gram52_left : Option (Grid 12) := box21998_9_gram52_leftRows.map Grid.ofRows
private theorem box21998_9_gram52_left_eq : splitChild? row21998Orientation.signs box21998_9_gram52_run0 0 0 2 8 (123929662134115) false = box21998_9_gram52_left := by decide +kernel

private def box21998_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram52_run0 0 0 2 8 (123929662134115) true).map Grid.toRows)
private def box21998_9_gram52_right : Option (Grid 12) := box21998_9_gram52_rightRows.map Grid.ofRows
private theorem box21998_9_gram52_right_eq : splitChild? row21998Orientation.signs box21998_9_gram52_run0 0 0 2 8 (123929662134115) true = box21998_9_gram52_right := by decide +kernel

private def box21998_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram52_left.bind (run row21998Orientation.signs 24 0x764074ba4091b490749094606072b7324091b0519460b198768286914091619094606072b832b2537682738270823280))).map Grid.toRows)
private def box21998_9_gram53_run0 : Option (Grid 12) := box21998_9_gram53_run0Rows.map Grid.ofRows
private theorem box21998_9_gram53_run0_eq : (box21998_9_gram52_left.bind (run row21998Orientation.signs 24 0x764074ba4091b490749094606072b7324091b0519460b198768286914091619094606072b832b2537682738270823280)) = box21998_9_gram53_run0 := by decide +kernel

private theorem box21998_9_gram53_run : box21998_9_gram52_left.bind (run row21998Orientation.signs 24 0x764074ba4091b490749094606072b7324091b0519460b198768286914091619094606072b832b2537682738270823280) = box21998_9_gram53_run0 :=
  box21998_9_gram53_run0_eq

def box21998_9_gram53 : Tree 12 := .close 24 0x764074ba4091b490749094606072b7324091b0519460b198768286914091619094606072b832b2537682738270823280
private theorem box21998_9_gram53_checked : box21998_9_gram53.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram53_run (by decide +kernel)

private def box21998_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram52_right.bind (run row21998Orientation.signs 32 0x9781a9417190b198a197b25397815371b851a941852171902190b198a1977185753297819281b851a941852171902190946097819281b198a087718521856582738271827082b851852132802180))).map Grid.toRows)
private def box21998_9_gram54_run0 : Option (Grid 12) := box21998_9_gram54_run0Rows.map Grid.ofRows
private theorem box21998_9_gram54_run0_eq : (box21998_9_gram52_right.bind (run row21998Orientation.signs 32 0x9781a9417190b198a197b25397815371b851a941852171902190b198a1977185753297819281b851a941852171902190946097819281b198a087718521856582738271827082b851852132802180)) = box21998_9_gram54_run0 := by decide +kernel

private def box21998_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram54_run0.bind (run row21998Orientation.signs 7 0x9781a9417190b198a197b2539781))).map Grid.toRows)
private def box21998_9_gram54_run32 : Option (Grid 12) := box21998_9_gram54_run32Rows.map Grid.ofRows
private theorem box21998_9_gram54_run32_eq : (box21998_9_gram54_run0.bind (run row21998Orientation.signs 7 0x9781a9417190b198a197b2539781)) = box21998_9_gram54_run32 := by decide +kernel

private theorem box21998_9_gram54_run : box21998_9_gram52_right.bind (run row21998Orientation.signs 39 0x9781a9417190b198a197b25397815371b851a941852171902190b198a1977185753297819281b851a941852171902190946097819281b198a087718521856582738271827082b851852132802180) = box21998_9_gram54_run32 :=
  run_from_eq row21998Orientation.signs 32 7 0x9781a9417190b198a197b25397815371b851a941852171902190b198a1977185753297819281b851a941852171902190946097819281b198a087718521856582738271827082b851852132802180 box21998_9_gram54_run0_eq (box21998_9_gram54_run32_eq)

private def box21998_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram54_run32 0 0 0 8 (201860137637348) false).map Grid.toRows)
private def box21998_9_gram54_left : Option (Grid 12) := box21998_9_gram54_leftRows.map Grid.ofRows
private theorem box21998_9_gram54_left_eq : splitChild? row21998Orientation.signs box21998_9_gram54_run32 0 0 0 8 (201860137637348) false = box21998_9_gram54_left := by decide +kernel

private def box21998_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram54_run32 0 0 0 8 (201860137637348) true).map Grid.toRows)
private def box21998_9_gram54_right : Option (Grid 12) := box21998_9_gram54_rightRows.map Grid.ofRows
private theorem box21998_9_gram54_right_eq : splitChild? row21998Orientation.signs box21998_9_gram54_run32 0 0 0 8 (201860137637348) true = box21998_9_gram54_right := by decide +kernel

private def box21998_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram54_left.bind (run row21998Orientation.signs 32 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b19275328491978154819281a941a8418521532171909780946091309210321074baa19773857185218591839083718270826052b732849197816581b85185213280218081308520))).map Grid.toRows)
private def box21998_9_gram55_run0 : Option (Grid 12) := box21998_9_gram55_run0Rows.map Grid.ofRows
private theorem box21998_9_gram55_run0_eq : (box21998_9_gram54_left.bind (run row21998Orientation.signs 32 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b19275328491978154819281a941a8418521532171909780946091309210321074baa19773857185218591839083718270826052b732849197816581b85185213280218081308520)) = box21998_9_gram55_run0 := by decide +kernel

private def box21998_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram55_run0.bind (run row21998Orientation.signs 26 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b192753284919781))).map Grid.toRows)
private def box21998_9_gram55_run32 : Option (Grid 12) := box21998_9_gram55_run32Rows.map Grid.ofRows
private theorem box21998_9_gram55_run32_eq : (box21998_9_gram55_run0.bind (run row21998Orientation.signs 26 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b192753284919781)) = box21998_9_gram55_run32 := by decide +kernel

private theorem box21998_9_gram55_run : box21998_9_gram54_left.bind (run row21998Orientation.signs 58 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b19275328491978154819281a941a8418521532171909780946091309210321074baa19773857185218591839083718270826052b732849197816581b85185213280218081308520) = box21998_9_gram55_run32 :=
  run_from_eq row21998Orientation.signs 32 26 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b19275328491978154819281a941a8418521532171909780946091309210321074baa19773857185218591839083718270826052b732849197816581b85185213280218081308520 box21998_9_gram55_run0_eq (box21998_9_gram55_run32_eq)

def box21998_9_gram55 : Tree 12 := .close 58 0x8271219092ba71bab7a9b198a197a287a9b2b7329781a971b851a8417190b198a197a287738571858475b253b19275328491978154819281a941a8418521532171909780946091309210321074baa19773857185218591839083718270826052b732849197816581b85185213280218081308520
private theorem box21998_9_gram55_checked : box21998_9_gram55.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram55_run (by decide +kernel)

private def box21998_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram54_right.bind (run row21998Orientation.signs 32 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051a941a841a34171906190219097809460b198a1977185218591839083b253738270826052753284919781658153819281b8518431852171909780328021808130))).map Grid.toRows)
private def box21998_9_gram56_run0 : Option (Grid 12) := box21998_9_gram56_run0Rows.map Grid.ofRows
private theorem box21998_9_gram56_run0_eq : (box21998_9_gram54_right.bind (run row21998Orientation.signs 32 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051a941a841a34171906190219097809460b198a1977185218591839083b253738270826052753284919781658153819281b8518431852171909780328021808130)) = box21998_9_gram56_run0 := by decide +kernel

private def box21998_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram56_run0.bind (run row21998Orientation.signs 32 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051))).map Grid.toRows)
private def box21998_9_gram56_run32 : Option (Grid 12) := box21998_9_gram56_run32Rows.map Grid.ofRows
private theorem box21998_9_gram56_run32_eq : (box21998_9_gram56_run0.bind (run row21998Orientation.signs 32 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051)) = box21998_9_gram56_run32 := by decide +kernel

private def box21998_9_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram56_run32.bind (run row21998Orientation.signs 32 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2))).map Grid.toRows)
private def box21998_9_gram56_run64 : Option (Grid 12) := box21998_9_gram56_run64Rows.map Grid.ofRows
private theorem box21998_9_gram56_run64_eq : (box21998_9_gram56_run32.bind (run row21998Orientation.signs 32 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2)) = box21998_9_gram56_run64 := by decide +kernel

private def box21998_9_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram56_run64.bind (run row21998Orientation.signs 3 0xa0b9a096a9b5))).map Grid.toRows)
private def box21998_9_gram56_run96 : Option (Grid 12) := box21998_9_gram56_run96Rows.map Grid.ofRows
private theorem box21998_9_gram56_run96_eq : (box21998_9_gram56_run64.bind (run row21998Orientation.signs 3 0xa0b9a096a9b5)) = box21998_9_gram56_run96 := by decide +kernel

private theorem box21998_9_gram56_run : box21998_9_gram54_right.bind (run row21998Orientation.signs 99 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051a941a841a34171906190219097809460b198a1977185218591839083b253738270826052753284919781658153819281b8518431852171909780328021808130) = box21998_9_gram56_run96 :=
  run_from_eq row21998Orientation.signs 32 67 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051a941a841a34171906190219097809460b198a1977185218591839083b253738270826052753284919781658153819281b8518431852171909780328021808130 box21998_9_gram56_run0_eq (run_from_eq row21998Orientation.signs 32 35 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051 box21998_9_gram56_run32_eq (run_from_eq row21998Orientation.signs 32 3 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2 box21998_9_gram56_run64_eq (box21998_9_gram56_run96_eq)))

def box21998_9_gram56 : Tree 12 := .close 99 0xa0b9a096a9b5b054a5b36072a53276917091409197815481957184715371a941a341b4a094a07490a190719061909460a940a640951074ba71bab198a197a097a287b7a3a9b2a3b26072b732a091409197819281a971b851a8418521a3215021a9b0719021909460a197a097a2877185b092768260727532869176918491409197819281b051a941a841a34171906190219097809460b198a1977185218591839083b253738270826052753284919781658153819281b8518431852171909780328021808130
private theorem box21998_9_gram56_checked : box21998_9_gram56.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram56_run (by decide +kernel)

def box21998_9_gram54 : Tree 12 := .split 39 0x9781a9417190b198a197b25397815371b851a941852171902190b198a1977185753297819281b851a941852171902190946097819281b198a087718521856582738271827082b851852132802180 0 8 (201860137637348) box21998_9_gram55 box21998_9_gram56
private theorem box21998_9_gram54_checked : box21998_9_gram54.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram54_run box21998_9_gram54_left_eq box21998_9_gram54_right_eq box21998_9_gram55_checked box21998_9_gram56_checked

def box21998_9_gram52 : Tree 12 := .split 20 0x76914391409197817190946097817190978171857532869161909130908373827082853232808130 2 8 (123929662134115) box21998_9_gram53 box21998_9_gram54
private theorem box21998_9_gram52_checked : box21998_9_gram52.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram52_run box21998_9_gram52_left_eq box21998_9_gram52_right_eq box21998_9_gram53_checked box21998_9_gram54_checked

def box21998_9_gram46 : Tree 12 := .split 0 0x0 0 8 (196238033066856) box21998_9_gram47 box21998_9_gram52
private theorem box21998_9_gram46_checked : box21998_9_gram46.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram46_run box21998_9_gram46_left_eq box21998_9_gram46_right_eq box21998_9_gram47_checked box21998_9_gram52_checked

private def box21998_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram45_right.bind (run row21998Orientation.signs 32 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385b253b7329732853275327032849165819281532161902190946032107385b2536052853275326581928185215321219032107385218592818521219065829281))).map Grid.toRows)
private def box21998_9_gram57_run0 : Option (Grid 12) := box21998_9_gram57_run0Rows.map Grid.ofRows
private theorem box21998_9_gram57_run0_eq : (box21998_9_gram45_right.bind (run row21998Orientation.signs 32 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385b253b7329732853275327032849165819281532161902190946032107385b2536052853275326581928185215321219032107385218592818521219065829281)) = box21998_9_gram57_run0 := by decide +kernel

private def box21998_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram57_run0.bind (run row21998Orientation.signs 32 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385))).map Grid.toRows)
private def box21998_9_gram57_run32 : Option (Grid 12) := box21998_9_gram57_run32Rows.map Grid.ofRows
private theorem box21998_9_gram57_run32_eq : (box21998_9_gram57_run0.bind (run row21998Orientation.signs 32 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385)) = box21998_9_gram57_run32 := by decide +kernel

private def box21998_9_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram57_run32.bind (run row21998Orientation.signs 32 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481))).map Grid.toRows)
private def box21998_9_gram57_run64 : Option (Grid 12) := box21998_9_gram57_run64Rows.map Grid.ofRows
private theorem box21998_9_gram57_run64_eq : (box21998_9_gram57_run32.bind (run row21998Orientation.signs 32 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481)) = box21998_9_gram57_run64 := by decide +kernel

private def box21998_9_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram57_run64.bind (run row21998Orientation.signs 15 0x8475a574605240915481946074ba74858475437565846052b73275328491))).map Grid.toRows)
private def box21998_9_gram57_run96 : Option (Grid 12) := box21998_9_gram57_run96Rows.map Grid.ofRows
private theorem box21998_9_gram57_run96_eq : (box21998_9_gram57_run64.bind (run row21998Orientation.signs 15 0x8475a574605240915481946074ba74858475437565846052b73275328491)) = box21998_9_gram57_run96 := by decide +kernel

private theorem box21998_9_gram57_run : box21998_9_gram45_right.bind (run row21998Orientation.signs 111 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385b253b7329732853275327032849165819281532161902190946032107385b2536052853275326581928185215321219032107385218592818521219065829281) = box21998_9_gram57_run96 :=
  run_from_eq row21998Orientation.signs 32 79 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385b253b7329732853275327032849165819281532161902190946032107385b2536052853275326581928185215321219032107385218592818521219065829281 box21998_9_gram57_run0_eq (run_from_eq row21998Orientation.signs 32 47 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385 box21998_9_gram57_run32_eq (run_from_eq row21998Orientation.signs 32 15 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481 box21998_9_gram57_run64_eq (box21998_9_gram57_run96_eq)))

private def box21998_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram57_run96 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box21998_9_gram57_left : Option (Grid 12) := box21998_9_gram57_leftRows.map Grid.ofRows
private theorem box21998_9_gram57_left_eq : splitChild? row21998Orientation.signs box21998_9_gram57_run96 0 0 0 8 (196238033066856) false = box21998_9_gram57_left := by decide +kernel

private def box21998_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_9_gram57_run96 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box21998_9_gram57_right : Option (Grid 12) := box21998_9_gram57_rightRows.map Grid.ofRows
private theorem box21998_9_gram57_right_eq : splitChild? row21998Orientation.signs box21998_9_gram57_run96 0 0 0 8 (196238033066856) true = box21998_9_gram57_right := by decide +kernel

private def box21998_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram57_left.bind (run row21998Orientation.signs 5 0x82102185853181308120))).map Grid.toRows)
private def box21998_9_gram58_run0 : Option (Grid 12) := box21998_9_gram58_run0Rows.map Grid.ofRows
private theorem box21998_9_gram58_run0_eq : (box21998_9_gram57_left.bind (run row21998Orientation.signs 5 0x82102185853181308120)) = box21998_9_gram58_run0 := by decide +kernel

private theorem box21998_9_gram58_run : box21998_9_gram57_left.bind (run row21998Orientation.signs 5 0x82102185853181308120) = box21998_9_gram58_run0 :=
  box21998_9_gram58_run0_eq

def box21998_9_gram58 : Tree 12 := .close 5 0x82102185853181308120
private theorem box21998_9_gram58_checked : box21998_9_gram58.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box21998_9_gram58_run (by decide +kernel)

private def box21998_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram57_right.bind (run row21998Orientation.signs 32 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b39270826052973275327032849143918291409197816581548143819281a941a841a34185215321619021909460913092103210a5877385718521858475a15490836052849140916581548192818521619094608130))).map Grid.toRows)
private def box21998_9_gram59_run0 : Option (Grid 12) := box21998_9_gram59_run0Rows.map Grid.ofRows
private theorem box21998_9_gram59_run0_eq : (box21998_9_gram57_right.bind (run row21998Orientation.signs 32 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b39270826052973275327032849143918291409197816581548143819281a941a841a34185215321619021909460913092103210a5877385718521858475a15490836052849140916581548192818521619094608130)) = box21998_9_gram59_run0 := by decide +kernel

private def box21998_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram59_run0.bind (run row21998Orientation.signs 32 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b3927082605297327532703284914391829140919781))).map Grid.toRows)
private def box21998_9_gram59_run32 : Option (Grid 12) := box21998_9_gram59_run32Rows.map Grid.ofRows
private theorem box21998_9_gram59_run32_eq : (box21998_9_gram59_run0.bind (run row21998Orientation.signs 32 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b3927082605297327532703284914391829140919781)) = box21998_9_gram59_run32 := by decide +kernel

private def box21998_9_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram59_run32.bind (run row21998Orientation.signs 14 0x875475b3b7a3b3a2b392847275328491829142919481928184714231))).map Grid.toRows)
private def box21998_9_gram59_run64 : Option (Grid 12) := box21998_9_gram59_run64Rows.map Grid.ofRows
private theorem box21998_9_gram59_run64_eq : (box21998_9_gram59_run32.bind (run row21998Orientation.signs 14 0x875475b3b7a3b3a2b392847275328491829142919481928184714231)) = box21998_9_gram59_run64 := by decide +kernel

private theorem box21998_9_gram59_run : box21998_9_gram57_right.bind (run row21998Orientation.signs 78 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b39270826052973275327032849143918291409197816581548143819281a941a841a34185215321619021909460913092103210a5877385718521858475a15490836052849140916581548192818521619094608130) = box21998_9_gram59_run64 :=
  run_from_eq row21998Orientation.signs 32 46 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b39270826052973275327032849143918291409197816581548143819281a941a841a34185215321619021909460913092103210a5877385718521858475a15490836052849140916581548192818521619094608130 box21998_9_gram59_run0_eq (run_from_eq row21998Orientation.signs 32 14 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b3927082605297327532703284914391829140919781 box21998_9_gram59_run32_eq (box21998_9_gram59_run64_eq))

def box21998_9_gram59 : Tree 12 := .close 78 0x875475b3b7a3b3a2b3928472753284918291429194819281847142318521a321532171902190547094609210321074baa197a2877485738521858475a354b753b453b2537153b39270826052973275327032849143918291409197816581548143819281a941a841a34185215321619021909460913092103210a5877385718521858475a15490836052849140916581548192818521619094608130
private theorem box21998_9_gram59_checked : box21998_9_gram59.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram59_run (by decide +kernel)

def box21998_9_gram57 : Tree 12 := .split 111 0x8475a574605240915481946074ba74858475437565846052b7327532849140915481946073858475658460528532753284914091548153212190946032108475658460528532753284915481928153215021219094607385847565845481928174ba84756052b732753284916581548173858475b253853275325481532161909460321074ba738584756052b7328532753274902190321074ba54867385b253b7329732853275327032849165819281532161902190946032107385b2536052853275326581928185215321219032107385218592818521219065829281 0 8 (196238033066856) box21998_9_gram58 box21998_9_gram59
private theorem box21998_9_gram57_checked : box21998_9_gram57.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram57_run box21998_9_gram57_left_eq box21998_9_gram57_right_eq box21998_9_gram58_checked box21998_9_gram59_checked

def box21998_9_gram45 : Tree 12 := .split 5 0x91309083918081308410 2 8 (135108801608804) box21998_9_gram46 box21998_9_gram57
private theorem box21998_9_gram45_checked : box21998_9_gram45.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram45_run box21998_9_gram45_left_eq box21998_9_gram45_right_eq box21998_9_gram46_checked box21998_9_gram57_checked

def box21998_9_gram39 : Tree 12 := .split 1 0x7120 0 8 (184993823925872) box21998_9_gram40 box21998_9_gram45
private theorem box21998_9_gram39_checked : box21998_9_gram39.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box21998_9_gram39_run box21998_9_gram39_left_eq box21998_9_gram39_right_eq box21998_9_gram40_checked box21998_9_gram45_checked

private def box21998_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_9_gram38_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921091852185958392838532))).map Grid.toRows)
private def box21998_9_gram60_run0 : Option (Grid 12) := box21998_9_gram60_run0Rows.map Grid.ofRows
private theorem box21998_9_gram60_run0_eq : (box21998_9_gram38_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921091852185958392838532)) = box21998_9_gram60_run0 := by decide +kernel

private theorem box21998_9_gram60_run : box21998_9_gram38_right.bind (run row21998Orientation.signs 12 0x815281328291325121909120921091852185958392838532) = box21998_9_gram60_run0 :=
  box21998_9_gram60_run0_eq

def box21998_9_gram60 : Tree 12 := .close 12 0x815281328291325121909120921091852185958392838532
private theorem box21998_9_gram60_checked : box21998_9_gram60.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box21998_9_gram60_run (by decide +kernel)

def box21998_9_gram38 : Tree 12 := .split 2 0x90838130 2 8 (157467080558182) box21998_9_gram39 box21998_9_gram60
private theorem box21998_9_gram38_checked : box21998_9_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram38_run box21998_9_gram38_left_eq box21998_9_gram38_right_eq box21998_9_gram39_checked box21998_9_gram60_checked

def box21998_9_gram36 : Tree 12 := .split 0 0x0 0 8 (162505405643904) box21998_9_gram37 box21998_9_gram38
theorem box21998_9_gram36_checked : box21998_9_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_9_gram36_run box21998_9_gram36_left_eq box21998_9_gram36_right_eq box21998_9_gram37_checked box21998_9_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
