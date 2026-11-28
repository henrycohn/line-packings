module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_10_gram51_run : box27773_10_gram50_left.bind (run row27773Orientation.signs 0 0x0) = box27773_10_gram50_left :=
  run_from_zero row27773Orientation.signs 0 box27773_10_gram50_left

private def box27773_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram50_left 0 0 0 5 (140631616471862) false).map Grid.toRows)
private def box27773_10_gram51_left : Option (Grid 12) := box27773_10_gram51_leftRows.map Grid.ofRows
private theorem box27773_10_gram51_left_eq : splitChild? row27773Orientation.signs box27773_10_gram50_left 0 0 0 5 (140631616471862) false = box27773_10_gram51_left := by decide +kernel

private def box27773_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram50_left 0 0 0 5 (140631616471862) true).map Grid.toRows)
private def box27773_10_gram51_right : Option (Grid 12) := box27773_10_gram51_rightRows.map Grid.ofRows
private theorem box27773_10_gram51_right_eq : splitChild? row27773Orientation.signs box27773_10_gram50_left 0 0 0 5 (140631616471862) true = box27773_10_gram51_right := by decide +kernel

private def box27773_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram51_left.bind (run row27773Orientation.signs 4 0xa495954076424051))).map Grid.toRows)
private def box27773_10_gram52_run0 : Option (Grid 12) := box27773_10_gram52_run0Rows.map Grid.ofRows
private theorem box27773_10_gram52_run0_eq : (box27773_10_gram51_left.bind (run row27773Orientation.signs 4 0xa495954076424051)) = box27773_10_gram52_run0 := by decide +kernel

private theorem box27773_10_gram52_run : box27773_10_gram51_left.bind (run row27773Orientation.signs 4 0xa495954076424051) = box27773_10_gram52_run0 :=
  box27773_10_gram52_run0_eq

private def box27773_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram52_run0 0 0 1 2 (40591889804869) false).map Grid.toRows)
private def box27773_10_gram52_left : Option (Grid 12) := box27773_10_gram52_leftRows.map Grid.ofRows
private theorem box27773_10_gram52_left_eq : splitChild? row27773Orientation.signs box27773_10_gram52_run0 0 0 1 2 (40591889804869) false = box27773_10_gram52_left := by decide +kernel

private def box27773_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram52_run0 0 0 1 2 (40591889804869) true).map Grid.toRows)
private def box27773_10_gram52_right : Option (Grid 12) := box27773_10_gram52_rightRows.map Grid.ofRows
private theorem box27773_10_gram52_right_eq : splitChild? row27773Orientation.signs box27773_10_gram52_run0 0 0 1 2 (40591889804869) true = box27773_10_gram52_right := by decide +kernel

private def box27773_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram52_left.bind (run row27773Orientation.signs 25 0xa021a450a152a281a2b6a152a621a2b6a065a621a421a021a265b264647261526052a281a671827142517621612052103210))).map Grid.toRows)
private def box27773_10_gram53_run0 : Option (Grid 12) := box27773_10_gram53_run0Rows.map Grid.ofRows
private theorem box27773_10_gram53_run0_eq : (box27773_10_gram52_left.bind (run row27773Orientation.signs 25 0xa021a450a152a281a2b6a152a621a2b6a065a621a421a021a265b264647261526052a281a671827142517621612052103210)) = box27773_10_gram53_run0 := by decide +kernel

private theorem box27773_10_gram53_run : box27773_10_gram52_left.bind (run row27773Orientation.signs 25 0xa021a450a152a281a2b6a152a621a2b6a065a621a421a021a265b264647261526052a281a671827142517621612052103210) = box27773_10_gram53_run0 :=
  box27773_10_gram53_run0_eq

private def box27773_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram53_run0 0 0 0 5 (129428272864710) false).map Grid.toRows)
private def box27773_10_gram53_left : Option (Grid 12) := box27773_10_gram53_leftRows.map Grid.ofRows
private theorem box27773_10_gram53_left_eq : splitChild? row27773Orientation.signs box27773_10_gram53_run0 0 0 0 5 (129428272864710) false = box27773_10_gram53_left := by decide +kernel

private def box27773_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram53_run0 0 0 0 5 (129428272864710) true).map Grid.toRows)
private def box27773_10_gram53_right : Option (Grid 12) := box27773_10_gram53_rightRows.map Grid.ofRows
private theorem box27773_10_gram53_right_eq : splitChild? row27773Orientation.signs box27773_10_gram53_run0 0 0 0 5 (129428272864710) true = box27773_10_gram53_right := by decide +kernel

private def box27773_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram53_left.bind (run row27773Orientation.signs 32 0xa182a1626142813282a1a2818271a2b642767154a15276427532813282a1a2818271a62173a8a2b642767564b264715461546472a352a152615281324251a7217521325053105210))).map Grid.toRows)
private def box27773_10_gram54_run0 : Option (Grid 12) := box27773_10_gram54_run0Rows.map Grid.ofRows
private theorem box27773_10_gram54_run0_eq : (box27773_10_gram53_left.bind (run row27773Orientation.signs 32 0xa182a1626142813282a1a2818271a2b642767154a15276427532813282a1a2818271a62173a8a2b642767564b264715461546472a352a152615281324251a7217521325053105210)) = box27773_10_gram54_run0 := by decide +kernel

private def box27773_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram54_run0.bind (run row27773Orientation.signs 4 0xa182a16261428132))).map Grid.toRows)
private def box27773_10_gram54_run32 : Option (Grid 12) := box27773_10_gram54_run32Rows.map Grid.ofRows
private theorem box27773_10_gram54_run32_eq : (box27773_10_gram54_run0.bind (run row27773Orientation.signs 4 0xa182a16261428132)) = box27773_10_gram54_run32 := by decide +kernel

private theorem box27773_10_gram54_run : box27773_10_gram53_left.bind (run row27773Orientation.signs 36 0xa182a1626142813282a1a2818271a2b642767154a15276427532813282a1a2818271a62173a8a2b642767564b264715461546472a352a152615281324251a7217521325053105210) = box27773_10_gram54_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0xa182a1626142813282a1a2818271a2b642767154a15276427532813282a1a2818271a62173a8a2b642767564b264715461546472a352a152615281324251a7217521325053105210 box27773_10_gram54_run0_eq (box27773_10_gram54_run32_eq)

def box27773_10_gram54 : Tree 12 := .close 36 0xa182a1626142813282a1a2818271a2b642767154a15276427532813282a1a2818271a62173a8a2b642767564b264715461546472a352a152615281324251a7217521325053105210
private theorem box27773_10_gram54_checked : box27773_10_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram54_run (by decide +kernel)

private def box27773_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram53_right.bind (run row27773Orientation.signs 32 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a4506150a640a2b6a065a15260528132a2814051a4503250a6405310))).map Grid.toRows)
private def box27773_10_gram55_run0 : Option (Grid 12) := box27773_10_gram55_run0Rows.map Grid.ofRows
private theorem box27773_10_gram55_run0_eq : (box27773_10_gram53_right.bind (run row27773Orientation.signs 32 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a4506150a640a2b6a065a15260528132a2814051a4503250a6405310)) = box27773_10_gram55_run0 := by decide +kernel

private def box27773_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram55_run0.bind (run row27773Orientation.signs 32 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a281))).map Grid.toRows)
private def box27773_10_gram55_run32 : Option (Grid 12) := box27773_10_gram55_run32Rows.map Grid.ofRows
private theorem box27773_10_gram55_run32_eq : (box27773_10_gram55_run0.bind (run row27773Orientation.signs 32 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a281)) = box27773_10_gram55_run32 := by decide +kernel

private def box27773_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram55_run32.bind (run row27773Orientation.signs 32 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021))).map Grid.toRows)
private def box27773_10_gram55_run64 : Option (Grid 12) := box27773_10_gram55_run64Rows.map Grid.ofRows
private theorem box27773_10_gram55_run64_eq : (box27773_10_gram55_run32.bind (run row27773Orientation.signs 32 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021)) = box27773_10_gram55_run64 := by decide +kernel

private def box27773_10_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram55_run64.bind (run row27773Orientation.signs 8 0xa2b6a152813282a1a2818271a640a2b6))).map Grid.toRows)
private def box27773_10_gram55_run96 : Option (Grid 12) := box27773_10_gram55_run96Rows.map Grid.ofRows
private theorem box27773_10_gram55_run96_eq : (box27773_10_gram55_run64.bind (run row27773Orientation.signs 8 0xa2b6a152813282a1a2818271a640a2b6)) = box27773_10_gram55_run96 := by decide +kernel

private theorem box27773_10_gram55_run : box27773_10_gram53_right.bind (run row27773Orientation.signs 104 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a4506150a640a2b6a065a15260528132a2814051a4503250a6405310) = box27773_10_gram55_run96 :=
  run_from_eq row27773Orientation.signs 32 72 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a4506150a640a2b6a065a15260528132a2814051a4503250a6405310 box27773_10_gram55_run0_eq (run_from_eq row27773Orientation.signs 32 40 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a281 box27773_10_gram55_run32_eq (run_from_eq row27773Orientation.signs 32 8 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021 box27773_10_gram55_run64_eq (box27773_10_gram55_run96_eq)))

private def box27773_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram55_run96 0 0 1 2 (32498804334559) false).map Grid.toRows)
private def box27773_10_gram55_left : Option (Grid 12) := box27773_10_gram55_leftRows.map Grid.ofRows
private theorem box27773_10_gram55_left_eq : splitChild? row27773Orientation.signs box27773_10_gram55_run96 0 0 1 2 (32498804334559) false = box27773_10_gram55_left := by decide +kernel

private def box27773_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram55_run96 0 0 1 2 (32498804334559) true).map Grid.toRows)
private def box27773_10_gram55_right : Option (Grid 12) := box27773_10_gram55_rightRows.map Grid.ofRows
private theorem box27773_10_gram55_right_eq : splitChild? row27773Orientation.signs box27773_10_gram55_run96 0 0 1 2 (32498804334559) true = box27773_10_gram55_right := by decide +kernel

private def box27773_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram55_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_10_gram56_run0 : Option (Grid 12) := box27773_10_gram56_run0Rows.map Grid.ofRows
private theorem box27773_10_gram56_run0_eq : (box27773_10_gram55_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_10_gram56_run0 := by decide +kernel

private theorem box27773_10_gram56_run : box27773_10_gram55_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_10_gram56_run0 :=
  box27773_10_gram56_run0_eq

def box27773_10_gram56 : Tree 12 := .close 3 0x647242515210
private theorem box27773_10_gram56_checked : box27773_10_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram56_run (by decide +kernel)

private def box27773_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram55_right.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a052704276327532813282a1a2818271a721a62173216321615073a8427660a5a265715464726372a352a152615275328132703282a1a28182714251a721762175217321a02152103210))).map Grid.toRows)
private def box27773_10_gram57_run0 : Option (Grid 12) := box27773_10_gram57_run0Rows.map Grid.ofRows
private theorem box27773_10_gram57_run0_eq : (box27773_10_gram55_right.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a052704276327532813282a1a2818271a721a62173216321615073a8427660a5a265715464726372a352a152615275328132703282a1a28182714251a721762175217321a02152103210)) = box27773_10_gram57_run0 := by decide +kernel

private def box27773_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram57_run0.bind (run row27773Orientation.signs 25 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a0527042763275328132))).map Grid.toRows)
private def box27773_10_gram57_run32 : Option (Grid 12) := box27773_10_gram57_run32Rows.map Grid.ofRows
private theorem box27773_10_gram57_run32_eq : (box27773_10_gram57_run0.bind (run row27773Orientation.signs 25 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a0527042763275328132)) = box27773_10_gram57_run32 := by decide +kernel

private theorem box27773_10_gram57_run : box27773_10_gram55_right.bind (run row27773Orientation.signs 57 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a052704276327532813282a1a2818271a721a62173216321615073a8427660a5a265715464726372a352a152615275328132703282a1a28182714251a721762175217321a02152103210) = box27773_10_gram57_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a052704276327532813282a1a2818271a721a62173216321615073a8427660a5a265715464726372a352a152615275328132703282a1a28182714251a721762175217321a02152103210 box27773_10_gram57_run0_eq (box27773_10_gram57_run32_eq)

def box27773_10_gram57 : Tree 12 := .close 57 0x63a2a3826372763282a1a2818271a32173216321615073a8a165715461a260a263726072a352a152a052704276327532813282a1a2818271a721a62173216321615073a8427660a5a265715464726372a352a152615275328132703282a1a28182714251a721762175217321a02152103210
private theorem box27773_10_gram57_checked : box27773_10_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram57_run (by decide +kernel)

def box27773_10_gram55 : Tree 12 := .split 104 0xa2b6a152813282a1a2818271a640a2b6a152813282a18271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a152813282a1a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a450a640a2b6a1528132a2818271a021a4506150a640a2b6a065a15260528132a2814051a4503250a6405310 1 2 (32498804334559) box27773_10_gram56 box27773_10_gram57
private theorem box27773_10_gram55_checked : box27773_10_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram55_run box27773_10_gram55_left_eq box27773_10_gram55_right_eq box27773_10_gram56_checked box27773_10_gram57_checked

def box27773_10_gram53 : Tree 12 := .split 25 0xa021a450a152a281a2b6a152a621a2b6a065a621a421a021a265b264647261526052a281a671827142517621612052103210 0 5 (129428272864710) box27773_10_gram54 box27773_10_gram55
private theorem box27773_10_gram53_checked : box27773_10_gram53.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram53_run box27773_10_gram53_left_eq box27773_10_gram53_right_eq box27773_10_gram54_checked box27773_10_gram55_checked

private def box27773_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram52_right.bind (run row27773Orientation.signs 9 0xa265a640a065a0216052a281827152103210))).map Grid.toRows)
private def box27773_10_gram58_run0 : Option (Grid 12) := box27773_10_gram58_run0Rows.map Grid.ofRows
private theorem box27773_10_gram58_run0_eq : (box27773_10_gram52_right.bind (run row27773Orientation.signs 9 0xa265a640a065a0216052a281827152103210)) = box27773_10_gram58_run0 := by decide +kernel

private theorem box27773_10_gram58_run : box27773_10_gram52_right.bind (run row27773Orientation.signs 9 0xa265a640a065a0216052a281827152103210) = box27773_10_gram58_run0 :=
  box27773_10_gram58_run0_eq

private def box27773_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram58_run0 0 0 0 5 (129428272864710) false).map Grid.toRows)
private def box27773_10_gram58_left : Option (Grid 12) := box27773_10_gram58_leftRows.map Grid.ofRows
private theorem box27773_10_gram58_left_eq : splitChild? row27773Orientation.signs box27773_10_gram58_run0 0 0 0 5 (129428272864710) false = box27773_10_gram58_left := by decide +kernel

private def box27773_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram58_run0 0 0 0 5 (129428272864710) true).map Grid.toRows)
private def box27773_10_gram58_right : Option (Grid 12) := box27773_10_gram58_rightRows.map Grid.ofRows
private theorem box27773_10_gram58_right_eq : splitChild? row27773Orientation.signs box27773_10_gram58_run0 0 0 0 5 (129428272864710) true = box27773_10_gram58_right := by decide +kernel

private def box27773_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram58_left.bind (run row27773Orientation.signs 11 0x73a8a352a721a265a6216150a640a265405153105210))).map Grid.toRows)
private def box27773_10_gram59_run0 : Option (Grid 12) := box27773_10_gram59_run0Rows.map Grid.ofRows
private theorem box27773_10_gram59_run0_eq : (box27773_10_gram58_left.bind (run row27773Orientation.signs 11 0x73a8a352a721a265a6216150a640a265405153105210)) = box27773_10_gram59_run0 := by decide +kernel

private theorem box27773_10_gram59_run : box27773_10_gram58_left.bind (run row27773Orientation.signs 11 0x73a8a352a721a265a6216150a640a265405153105210) = box27773_10_gram59_run0 :=
  box27773_10_gram59_run0_eq

private def box27773_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram59_run0 0 0 1 2 (48684975275178) false).map Grid.toRows)
private def box27773_10_gram59_left : Option (Grid 12) := box27773_10_gram59_leftRows.map Grid.ofRows
private theorem box27773_10_gram59_left_eq : splitChild? row27773Orientation.signs box27773_10_gram59_run0 0 0 1 2 (48684975275178) false = box27773_10_gram59_left := by decide +kernel

private def box27773_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram59_run0 0 0 1 2 (48684975275178) true).map Grid.toRows)
private def box27773_10_gram59_right : Option (Grid 12) := box27773_10_gram59_rightRows.map Grid.ofRows
private theorem box27773_10_gram59_right_eq : splitChild? row27773Orientation.signs box27773_10_gram59_run0 0 0 1 2 (48684975275178) true = box27773_10_gram59_right := by decide +kernel

private def box27773_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram59_left.bind (run row27773Orientation.signs 16 0xa182a152813282a1a2818271a2657154a152753281328271a621732152103210))).map Grid.toRows)
private def box27773_10_gram60_run0 : Option (Grid 12) := box27773_10_gram60_run0Rows.map Grid.ofRows
private theorem box27773_10_gram60_run0_eq : (box27773_10_gram59_left.bind (run row27773Orientation.signs 16 0xa182a152813282a1a2818271a2657154a152753281328271a621732152103210)) = box27773_10_gram60_run0 := by decide +kernel

private theorem box27773_10_gram60_run : box27773_10_gram59_left.bind (run row27773Orientation.signs 16 0xa182a152813282a1a2818271a2657154a152753281328271a621732152103210) = box27773_10_gram60_run0 :=
  box27773_10_gram60_run0_eq

def box27773_10_gram60 : Tree 12 := .close 16 0xa182a152813282a1a2818271a2657154a152753281328271a621732152103210
private theorem box27773_10_gram60_checked : box27773_10_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram60_run (by decide +kernel)

private def box27773_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram59_right.bind (run row27773Orientation.signs 13 0xa182a152813282a1a2818271a2657154a1527532a62152103210))).map Grid.toRows)
private def box27773_10_gram61_run0 : Option (Grid 12) := box27773_10_gram61_run0Rows.map Grid.ofRows
private theorem box27773_10_gram61_run0_eq : (box27773_10_gram59_right.bind (run row27773Orientation.signs 13 0xa182a152813282a1a2818271a2657154a1527532a62152103210)) = box27773_10_gram61_run0 := by decide +kernel

private theorem box27773_10_gram61_run : box27773_10_gram59_right.bind (run row27773Orientation.signs 13 0xa182a152813282a1a2818271a2657154a1527532a62152103210) = box27773_10_gram61_run0 :=
  box27773_10_gram61_run0_eq

def box27773_10_gram61 : Tree 12 := .close 13 0xa182a152813282a1a2818271a2657154a1527532a62152103210
private theorem box27773_10_gram61_checked : box27773_10_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram61_run (by decide +kernel)

def box27773_10_gram59 : Tree 12 := .split 11 0x73a8a352a721a265a6216150a640a265405153105210 1 2 (48684975275178) box27773_10_gram60 box27773_10_gram61
private theorem box27773_10_gram59_checked : box27773_10_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram59_run box27773_10_gram59_left_eq box27773_10_gram59_right_eq box27773_10_gram60_checked box27773_10_gram61_checked

private def box27773_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram58_right.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a2818271327173a871547543a352a15275328132a2818271a721732173a871547543753282a1a72173a8a265a721a621a32143904350a2654051a621615053105210))).map Grid.toRows)
private def box27773_10_gram62_run0 : Option (Grid 12) := box27773_10_gram62_run0Rows.map Grid.ofRows
private theorem box27773_10_gram62_run0_eq : (box27773_10_gram58_right.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a2818271327173a871547543a352a15275328132a2818271a721732173a871547543753282a1a72173a8a265a721a621a32143904350a2654051a621615053105210)) = box27773_10_gram62_run0 := by decide +kernel

private def box27773_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram62_run0.bind (run row27773Orientation.signs 5 0x105353a2a38282a1a281))).map Grid.toRows)
private def box27773_10_gram62_run32 : Option (Grid 12) := box27773_10_gram62_run32Rows.map Grid.ofRows
private theorem box27773_10_gram62_run32_eq : (box27773_10_gram62_run0.bind (run row27773Orientation.signs 5 0x105353a2a38282a1a281)) = box27773_10_gram62_run32 := by decide +kernel

private theorem box27773_10_gram62_run : box27773_10_gram58_right.bind (run row27773Orientation.signs 37 0x105353a2a38282a1a2818271327173a871547543a352a15275328132a2818271a721732173a871547543753282a1a72173a8a265a721a621a32143904350a2654051a621615053105210) = box27773_10_gram62_run32 :=
  run_from_eq row27773Orientation.signs 32 5 0x105353a2a38282a1a2818271327173a871547543a352a15275328132a2818271a721732173a871547543753282a1a72173a8a265a721a621a32143904350a2654051a621615053105210 box27773_10_gram62_run0_eq (box27773_10_gram62_run32_eq)

def box27773_10_gram62 : Tree 12 := .close 37 0x105353a2a38282a1a2818271327173a871547543a352a15275328132a2818271a721732173a871547543753282a1a72173a8a265a721a621a32143904350a2654051a621615053105210
private theorem box27773_10_gram62_checked : box27773_10_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram62_run (by decide +kernel)

def box27773_10_gram58 : Tree 12 := .split 9 0xa265a640a065a0216052a281827152103210 0 5 (129428272864710) box27773_10_gram59 box27773_10_gram62
private theorem box27773_10_gram58_checked : box27773_10_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram58_run box27773_10_gram58_left_eq box27773_10_gram58_right_eq box27773_10_gram59_checked box27773_10_gram62_checked

def box27773_10_gram52 : Tree 12 := .split 4 0xa495954076424051 1 2 (40591889804869) box27773_10_gram53 box27773_10_gram58
private theorem box27773_10_gram52_checked : box27773_10_gram52.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram52_run box27773_10_gram52_left_eq box27773_10_gram52_right_eq box27773_10_gram53_checked box27773_10_gram58_checked

private def box27773_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram51_right.bind (run row27773Orientation.signs 32 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_10_gram63_run0 : Option (Grid 12) := box27773_10_gram63_run0Rows.map Grid.ofRows
private theorem box27773_10_gram63_run0_eq : (box27773_10_gram51_right.bind (run row27773Orientation.signs 32 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310)) = box27773_10_gram63_run0 := by decide +kernel

private def box27773_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram63_run0.bind (run row27773Orientation.signs 32 0x94104095509340939053905153415390439095404310509490539143405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094))).map Grid.toRows)
private def box27773_10_gram63_run32 : Option (Grid 12) := box27773_10_gram63_run32Rows.map Grid.ofRows
private theorem box27773_10_gram63_run32_eq : (box27773_10_gram63_run0.bind (run row27773Orientation.signs 32 0x94104095509340939053905153415390439095404310509490539143405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094)) = box27773_10_gram63_run32 := by decide +kernel

private def box27773_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram63_run32.bind (run row27773Orientation.signs 15 0x941040955093409390539051534153904390954043105094905391434051))).map Grid.toRows)
private def box27773_10_gram63_run64 : Option (Grid 12) := box27773_10_gram63_run64Rows.map Grid.ofRows
private theorem box27773_10_gram63_run64_eq : (box27773_10_gram63_run32.bind (run row27773Orientation.signs 15 0x941040955093409390539051534153904390954043105094905391434051)) = box27773_10_gram63_run64 := by decide +kernel

private theorem box27773_10_gram63_run : box27773_10_gram51_right.bind (run row27773Orientation.signs 79 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310) = box27773_10_gram63_run64 :=
  run_from_eq row27773Orientation.signs 32 47 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310 box27773_10_gram63_run0_eq (run_from_eq row27773Orientation.signs 32 15 0x94104095509340939053905153415390439095404310509490539143405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094 box27773_10_gram63_run32_eq (box27773_10_gram63_run64_eq))

def box27773_10_gram63 : Tree 12 := .close 79 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310
private theorem box27773_10_gram63_checked : box27773_10_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram63_run (by decide +kernel)

def box27773_10_gram51 : Tree 12 := .split 0 0x0 0 5 (140631616471862) box27773_10_gram52 box27773_10_gram63
theorem box27773_10_gram51_checked : box27773_10_gram51.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram51_run box27773_10_gram51_left_eq box27773_10_gram51_right_eq box27773_10_gram52_checked box27773_10_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
