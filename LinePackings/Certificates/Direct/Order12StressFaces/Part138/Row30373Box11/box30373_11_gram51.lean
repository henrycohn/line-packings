module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram43_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_11_gram51_run0 : Option (Grid 12) := box30373_11_gram51_run0Rows.map Grid.ofRows
private theorem box30373_11_gram51_run0_eq : (box30373_11_gram43_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_11_gram51_run0 := by decide +kernel

private theorem box30373_11_gram51_run : box30373_11_gram43_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_11_gram51_run0 :=
  box30373_11_gram51_run0_eq

private def box30373_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram51_run0 0 0 0 5 (120092705581941) false).map Grid.toRows)
private def box30373_11_gram51_left : Option (Grid 12) := box30373_11_gram51_leftRows.map Grid.ofRows
private theorem box30373_11_gram51_left_eq : splitChild? row30373Orientation.signs box30373_11_gram51_run0 0 0 0 5 (120092705581941) false = box30373_11_gram51_left := by decide +kernel

private def box30373_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram51_run0 0 0 0 5 (120092705581941) true).map Grid.toRows)
private def box30373_11_gram51_right : Option (Grid 12) := box30373_11_gram51_rightRows.map Grid.ofRows
private theorem box30373_11_gram51_right_eq : splitChild? row30373Orientation.signs box30373_11_gram51_run0 0 0 0 5 (120092705581941) true = box30373_11_gram51_right := by decide +kernel

private def box30373_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram51_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_11_gram52_run0 : Option (Grid 12) := box30373_11_gram52_run0Rows.map Grid.ofRows
private theorem box30373_11_gram52_run0_eq : (box30373_11_gram51_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_11_gram52_run0 := by decide +kernel

private theorem box30373_11_gram52_run : box30373_11_gram51_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_11_gram52_run0 :=
  box30373_11_gram52_run0_eq

private def box30373_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram52_run0 0 0 0 9 (197958895954157) false).map Grid.toRows)
private def box30373_11_gram52_left : Option (Grid 12) := box30373_11_gram52_leftRows.map Grid.ofRows
private theorem box30373_11_gram52_left_eq : splitChild? row30373Orientation.signs box30373_11_gram52_run0 0 0 0 9 (197958895954157) false = box30373_11_gram52_left := by decide +kernel

private def box30373_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram52_run0 0 0 0 9 (197958895954157) true).map Grid.toRows)
private def box30373_11_gram52_right : Option (Grid 12) := box30373_11_gram52_rightRows.map Grid.ofRows
private theorem box30373_11_gram52_right_eq : splitChild? row30373Orientation.signs box30373_11_gram52_run0 0 0 0 9 (197958895954157) true = box30373_11_gram52_right := by decide +kernel

private def box30373_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram52_left.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_11_gram53_run0 : Option (Grid 12) := box30373_11_gram53_run0Rows.map Grid.ofRows
private theorem box30373_11_gram53_run0_eq : (box30373_11_gram52_left.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_11_gram53_run0 := by decide +kernel

private theorem box30373_11_gram53_run : box30373_11_gram52_left.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_11_gram53_run0 :=
  box30373_11_gram53_run0_eq

def box30373_11_gram53 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_11_gram53_checked : box30373_11_gram53.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram53_run (by decide +kernel)

private def box30373_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram52_right.bind (run row30373Orientation.signs 4 0x9152987095109210))).map Grid.toRows)
private def box30373_11_gram54_run0 : Option (Grid 12) := box30373_11_gram54_run0Rows.map Grid.ofRows
private theorem box30373_11_gram54_run0_eq : (box30373_11_gram52_right.bind (run row30373Orientation.signs 4 0x9152987095109210)) = box30373_11_gram54_run0 := by decide +kernel

private theorem box30373_11_gram54_run : box30373_11_gram52_right.bind (run row30373Orientation.signs 4 0x9152987095109210) = box30373_11_gram54_run0 :=
  box30373_11_gram54_run0_eq

private def box30373_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram54_run0 0 0 0 5 (111664976204013) false).map Grid.toRows)
private def box30373_11_gram54_left : Option (Grid 12) := box30373_11_gram54_leftRows.map Grid.ofRows
private theorem box30373_11_gram54_left_eq : splitChild? row30373Orientation.signs box30373_11_gram54_run0 0 0 0 5 (111664976204013) false = box30373_11_gram54_left := by decide +kernel

private def box30373_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram54_run0 0 0 0 5 (111664976204013) true).map Grid.toRows)
private def box30373_11_gram54_right : Option (Grid 12) := box30373_11_gram54_rightRows.map Grid.ofRows
private theorem box30373_11_gram54_right_eq : splitChild? row30373Orientation.signs box30373_11_gram54_run0 0 0 0 5 (111664976204013) true = box30373_11_gram54_right := by decide +kernel

private def box30373_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram54_left.bind (run row30373Orientation.signs 1 0x9530))).map Grid.toRows)
private def box30373_11_gram55_run0 : Option (Grid 12) := box30373_11_gram55_run0Rows.map Grid.ofRows
private theorem box30373_11_gram55_run0_eq : (box30373_11_gram54_left.bind (run row30373Orientation.signs 1 0x9530)) = box30373_11_gram55_run0 := by decide +kernel

private theorem box30373_11_gram55_run : box30373_11_gram54_left.bind (run row30373Orientation.signs 1 0x9530) = box30373_11_gram55_run0 :=
  box30373_11_gram55_run0_eq

def box30373_11_gram55 : Tree 12 := .close 1 0x9530
private theorem box30373_11_gram55_checked : box30373_11_gram55.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram55_run (by decide +kernel)

private def box30373_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram54_right.bind (run row30373Orientation.signs 5 0x83508093985395309510))).map Grid.toRows)
private def box30373_11_gram56_run0 : Option (Grid 12) := box30373_11_gram56_run0Rows.map Grid.ofRows
private theorem box30373_11_gram56_run0_eq : (box30373_11_gram54_right.bind (run row30373Orientation.signs 5 0x83508093985395309510)) = box30373_11_gram56_run0 := by decide +kernel

private theorem box30373_11_gram56_run : box30373_11_gram54_right.bind (run row30373Orientation.signs 5 0x83508093985395309510) = box30373_11_gram56_run0 :=
  box30373_11_gram56_run0_eq

def box30373_11_gram56 : Tree 12 := .close 5 0x83508093985395309510
private theorem box30373_11_gram56_checked : box30373_11_gram56.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram56_run (by decide +kernel)

def box30373_11_gram54 : Tree 12 := .split 4 0x9152987095109210 0 5 (111664976204013) box30373_11_gram55 box30373_11_gram56
private theorem box30373_11_gram54_checked : box30373_11_gram54.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram54_run box30373_11_gram54_left_eq box30373_11_gram54_right_eq box30373_11_gram55_checked box30373_11_gram56_checked

def box30373_11_gram52 : Tree 12 := .split 1 0x2150 0 9 (197958895954157) box30373_11_gram53 box30373_11_gram54
private theorem box30373_11_gram52_checked : box30373_11_gram52.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram52_run box30373_11_gram52_left_eq box30373_11_gram52_right_eq box30373_11_gram53_checked box30373_11_gram54_checked

private def box30373_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram51_right.bind (run row30373Orientation.signs 10 0x9172921095839172987071209210705340512150))).map Grid.toRows)
private def box30373_11_gram57_run0 : Option (Grid 12) := box30373_11_gram57_run0Rows.map Grid.ofRows
private theorem box30373_11_gram57_run0_eq : (box30373_11_gram51_right.bind (run row30373Orientation.signs 10 0x9172921095839172987071209210705340512150)) = box30373_11_gram57_run0 := by decide +kernel

private theorem box30373_11_gram57_run : box30373_11_gram51_right.bind (run row30373Orientation.signs 10 0x9172921095839172987071209210705340512150) = box30373_11_gram57_run0 :=
  box30373_11_gram57_run0_eq

private def box30373_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram57_run0 0 0 0 9 (197958895954157) false).map Grid.toRows)
private def box30373_11_gram57_left : Option (Grid 12) := box30373_11_gram57_leftRows.map Grid.ofRows
private theorem box30373_11_gram57_left_eq : splitChild? row30373Orientation.signs box30373_11_gram57_run0 0 0 0 9 (197958895954157) false = box30373_11_gram57_left := by decide +kernel

private def box30373_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram57_run0 0 0 0 9 (197958895954157) true).map Grid.toRows)
private def box30373_11_gram57_right : Option (Grid 12) := box30373_11_gram57_rightRows.map Grid.ofRows
private theorem box30373_11_gram57_right_eq : splitChild? row30373Orientation.signs box30373_11_gram57_run0 0 0 0 9 (197958895954157) true = box30373_11_gram57_right := by decide +kernel

private def box30373_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram57_left.bind (run row30373Orientation.signs 17 0xa972b172a081b78082709210b297b197b097a1948093409343907190319091509510))).map Grid.toRows)
private def box30373_11_gram58_run0 : Option (Grid 12) := box30373_11_gram58_run0Rows.map Grid.ofRows
private theorem box30373_11_gram58_run0_eq : (box30373_11_gram57_left.bind (run row30373Orientation.signs 17 0xa972b172a081b78082709210b297b197b097a1948093409343907190319091509510)) = box30373_11_gram58_run0 := by decide +kernel

private theorem box30373_11_gram58_run : box30373_11_gram57_left.bind (run row30373Orientation.signs 17 0xa972b172a081b78082709210b297b197b097a1948093409343907190319091509510) = box30373_11_gram58_run0 :=
  box30373_11_gram58_run0_eq

private def box30373_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram58_run0 0 0 0 5 (128520434959868) false).map Grid.toRows)
private def box30373_11_gram58_left : Option (Grid 12) := box30373_11_gram58_leftRows.map Grid.ofRows
private theorem box30373_11_gram58_left_eq : splitChild? row30373Orientation.signs box30373_11_gram58_run0 0 0 0 5 (128520434959868) false = box30373_11_gram58_left := by decide +kernel

private def box30373_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram58_run0 0 0 0 5 (128520434959868) true).map Grid.toRows)
private def box30373_11_gram58_right : Option (Grid 12) := box30373_11_gram58_rightRows.map Grid.ofRows
private theorem box30373_11_gram58_right_eq : splitChild? row30373Orientation.signs box30373_11_gram58_run0 0 0 0 5 (128520434959868) true = box30373_11_gram58_right := by decide +kernel

private def box30373_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram58_left.bind (run row30373Orientation.signs 32 0x409343924231439242314392423143924231b78043924231b0974392a08142314390b7803120921042103210b097a19480939783985340913250915021509510))).map Grid.toRows)
private def box30373_11_gram59_run0 : Option (Grid 12) := box30373_11_gram59_run0Rows.map Grid.ofRows
private theorem box30373_11_gram59_run0_eq : (box30373_11_gram58_left.bind (run row30373Orientation.signs 32 0x409343924231439242314392423143924231b78043924231b0974392a08142314390b7803120921042103210b097a19480939783985340913250915021509510)) = box30373_11_gram59_run0 := by decide +kernel

private theorem box30373_11_gram59_run : box30373_11_gram58_left.bind (run row30373Orientation.signs 32 0x409343924231439242314392423143924231b78043924231b0974392a08142314390b7803120921042103210b097a19480939783985340913250915021509510) = box30373_11_gram59_run0 :=
  box30373_11_gram59_run0_eq

private def box30373_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram59_run0 0 0 0 9 (192827786920382) false).map Grid.toRows)
private def box30373_11_gram59_left : Option (Grid 12) := box30373_11_gram59_leftRows.map Grid.ofRows
private theorem box30373_11_gram59_left_eq : splitChild? row30373Orientation.signs box30373_11_gram59_run0 0 0 0 9 (192827786920382) false = box30373_11_gram59_left := by decide +kernel

private def box30373_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram59_run0 0 0 0 9 (192827786920382) true).map Grid.toRows)
private def box30373_11_gram59_right : Option (Grid 12) := box30373_11_gram59_rightRows.map Grid.ofRows
private theorem box30373_11_gram59_right_eq : splitChild? row30373Orientation.signs box30373_11_gram59_run0 0 0 0 9 (192827786920382) true = box30373_11_gram59_right := by decide +kernel

private def box30373_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram59_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9b097a072a081b431b780b180b097a2b67285a1944392a9724231ba80b780ba708250541092108210b398b397b297b097a0978093978398538153319091509510))).map Grid.toRows)
private def box30373_11_gram60_run0 : Option (Grid 12) := box30373_11_gram60_run0Rows.map Grid.ofRows
private theorem box30373_11_gram60_run0_eq : (box30373_11_gram59_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9b097a072a081b431b780b180b097a2b67285a1944392a9724231ba80b780ba708250541092108210b398b397b297b097a0978093978398538153319091509510)) = box30373_11_gram60_run0 := by decide +kernel

private def box30373_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram60_run0.bind (run row30373Orientation.signs 13 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9))).map Grid.toRows)
private def box30373_11_gram60_run32 : Option (Grid 12) := box30373_11_gram60_run32Rows.map Grid.ofRows
private theorem box30373_11_gram60_run32_eq : (box30373_11_gram60_run0.bind (run row30373Orientation.signs 13 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9)) = box30373_11_gram60_run32 := by decide +kernel

private theorem box30373_11_gram60_run : box30373_11_gram59_left.bind (run row30373Orientation.signs 45 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9b097a072a081b431b780b180b097a2b67285a1944392a9724231ba80b780ba708250541092108210b398b397b297b097a0978093978398538153319091509510) = box30373_11_gram60_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9b097a072a081b431b780b180b097a2b67285a1944392a9724231ba80b780ba708250541092108210b398b397b297b097a0978093978398538153319091509510 box30373_11_gram60_run0_eq (box30373_11_gram60_run32_eq)

def box30373_11_gram60 : Tree 12 := .close 45 0xa97497a274a27492a972a942423142a7a2b643955431ba7074b9b097a072a081b431b780b180b097a2b67285a1944392a9724231ba80b780ba708250541092108210b398b397b297b097a0978093978398538153319091509510
private theorem box30373_11_gram60_checked : box30373_11_gram60.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram60_run (by decide +kernel)

private def box30373_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram59_right.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780ba7084b9b097a2b6439584757453a081b4315431ba80b780b180ba70b398b297b097a09743957295a1948093978398538153a972543131909150951054109210))).map Grid.toRows)
private def box30373_11_gram61_run0 : Option (Grid 12) := box30373_11_gram61_run0Rows.map Grid.ofRows
private theorem box30373_11_gram61_run0_eq : (box30373_11_gram59_right.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780ba7084b9b097a2b6439584757453a081b4315431ba80b780b180ba70b398b297b097a09743957295a1948093978398538153a972543131909150951054109210)) = box30373_11_gram61_run0 := by decide +kernel

private def box30373_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram61_run0.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780))).map Grid.toRows)
private def box30373_11_gram61_run32 : Option (Grid 12) := box30373_11_gram61_run32Rows.map Grid.ofRows
private theorem box30373_11_gram61_run32_eq : (box30373_11_gram61_run0.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780)) = box30373_11_gram61_run32 := by decide +kernel

private def box30373_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram61_run32.bind (run row30373Orientation.signs 1 0x5241))).map Grid.toRows)
private def box30373_11_gram61_run64 : Option (Grid 12) := box30373_11_gram61_run64Rows.map Grid.ofRows
private theorem box30373_11_gram61_run64_eq : (box30373_11_gram61_run32.bind (run row30373Orientation.signs 1 0x5241)) = box30373_11_gram61_run64 := by decide +kernel

private theorem box30373_11_gram61_run : box30373_11_gram59_right.bind (run row30373Orientation.signs 65 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780ba7084b9b097a2b6439584757453a081b4315431ba80b780b180ba70b398b297b097a09743957295a1948093978398538153a972543131909150951054109210) = box30373_11_gram61_run64 :=
  run_from_eq row30373Orientation.signs 32 33 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780ba7084b9b097a2b6439584757453a081b4315431ba80b780b180ba70b398b297b097a09743957295a1948093978398538153a972543131909150951054109210 box30373_11_gram61_run0_eq (run_from_eq row30373Orientation.signs 32 1 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780 box30373_11_gram61_run32_eq (box30373_11_gram61_run64_eq))

def box30373_11_gram61 : Tree 12 := .close 65 0x5241423154213190915095a754a742a7a2b6a5924392a942ba7042a7b097a2b6a072ba7074b9a2b6a072ba80b780b480ba70b097a2b640958453a0724231ba80b780ba7084b9b097a2b6439584757453a081b4315431ba80b780b180ba70b398b297b097a09743957295a1948093978398538153a972543131909150951054109210
private theorem box30373_11_gram61_checked : box30373_11_gram61.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram61_run (by decide +kernel)

def box30373_11_gram59 : Tree 12 := .split 32 0x409343924231439242314392423143924231b78043924231b0974392a08142314390b7803120921042103210b097a19480939783985340913250915021509510 0 9 (192827786920382) box30373_11_gram60 box30373_11_gram61
private theorem box30373_11_gram59_checked : box30373_11_gram59.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram59_run box30373_11_gram59_left_eq box30373_11_gram59_right_eq box30373_11_gram60_checked box30373_11_gram61_checked

private def box30373_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram58_right.bind (run row30373Orientation.signs 32 0x21a7a2b671a4a19474a2a972a1724231ba709210b097a2b67285715374924392a081ba80b780ba7091307120312092108210b297b097a09772859783985382538053705342314390325091503150215095304210))).map Grid.toRows)
private def box30373_11_gram62_run0 : Option (Grid 12) := box30373_11_gram62_run0Rows.map Grid.ofRows
private theorem box30373_11_gram62_run0_eq : (box30373_11_gram58_right.bind (run row30373Orientation.signs 32 0x21a7a2b671a4a19474a2a972a1724231ba709210b097a2b67285715374924392a081ba80b780ba7091307120312092108210b297b097a09772859783985382538053705342314390325091503150215095304210)) = box30373_11_gram62_run0 := by decide +kernel

private def box30373_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram62_run0.bind (run row30373Orientation.signs 10 0x21a7a2b671a4a19474a2a972a1724231ba709210))).map Grid.toRows)
private def box30373_11_gram62_run32 : Option (Grid 12) := box30373_11_gram62_run32Rows.map Grid.ofRows
private theorem box30373_11_gram62_run32_eq : (box30373_11_gram62_run0.bind (run row30373Orientation.signs 10 0x21a7a2b671a4a19474a2a972a1724231ba709210)) = box30373_11_gram62_run32 := by decide +kernel

private theorem box30373_11_gram62_run : box30373_11_gram58_right.bind (run row30373Orientation.signs 42 0x21a7a2b671a4a19474a2a972a1724231ba709210b097a2b67285715374924392a081ba80b780ba7091307120312092108210b297b097a09772859783985382538053705342314390325091503150215095304210) = box30373_11_gram62_run32 :=
  run_from_eq row30373Orientation.signs 32 10 0x21a7a2b671a4a19474a2a972a1724231ba709210b097a2b67285715374924392a081ba80b780ba7091307120312092108210b297b097a09772859783985382538053705342314390325091503150215095304210 box30373_11_gram62_run0_eq (box30373_11_gram62_run32_eq)

def box30373_11_gram62 : Tree 12 := .close 42 0x21a7a2b671a4a19474a2a972a1724231ba709210b097a2b67285715374924392a081ba80b780ba7091307120312092108210b297b097a09772859783985382538053705342314390325091503150215095304210
private theorem box30373_11_gram62_checked : box30373_11_gram62.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram62_run (by decide +kernel)

def box30373_11_gram58 : Tree 12 := .split 17 0xa972b172a081b78082709210b297b197b097a1948093409343907190319091509510 0 5 (128520434959868) box30373_11_gram59 box30373_11_gram62
private theorem box30373_11_gram58_checked : box30373_11_gram58.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram58_run box30373_11_gram58_left_eq box30373_11_gram58_right_eq box30373_11_gram59_checked box30373_11_gram62_checked

private def box30373_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram57_right.bind (run row30373Orientation.signs 23 0xb297b09780934093978398534390b78095109210b09740939783985391724390b78095109210b097409343904093))).map Grid.toRows)
private def box30373_11_gram63_run0 : Option (Grid 12) := box30373_11_gram63_run0Rows.map Grid.ofRows
private theorem box30373_11_gram63_run0_eq : (box30373_11_gram57_right.bind (run row30373Orientation.signs 23 0xb297b09780934093978398534390b78095109210b09740939783985391724390b78095109210b097409343904093)) = box30373_11_gram63_run0 := by decide +kernel

private theorem box30373_11_gram63_run : box30373_11_gram57_right.bind (run row30373Orientation.signs 23 0xb297b09780934093978398534390b78095109210b09740939783985391724390b78095109210b097409343904093) = box30373_11_gram63_run0 :=
  box30373_11_gram63_run0_eq

private def box30373_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram63_run0 0 0 0 5 (128520434959868) false).map Grid.toRows)
private def box30373_11_gram63_left : Option (Grid 12) := box30373_11_gram63_leftRows.map Grid.ofRows
private theorem box30373_11_gram63_left_eq : splitChild? row30373Orientation.signs box30373_11_gram63_run0 0 0 0 5 (128520434959868) false = box30373_11_gram63_left := by decide +kernel

private def box30373_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram63_run0 0 0 0 5 (128520434959868) true).map Grid.toRows)
private def box30373_11_gram63_right : Option (Grid 12) := box30373_11_gram63_rightRows.map Grid.ofRows
private theorem box30373_11_gram63_right_eq : splitChild? row30373Orientation.signs box30373_11_gram63_run0 0 0 0 5 (128520434959868) true = box30373_11_gram63_right := by decide +kernel

private def box30373_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram63_left.bind (run row30373Orientation.signs 26 0x43957453543143924231b7805410409343924231439071203120921042103210809340939853a972439031903250915021509510))).map Grid.toRows)
private def box30373_11_gram64_run0 : Option (Grid 12) := box30373_11_gram64_run0Rows.map Grid.ofRows
private theorem box30373_11_gram64_run0_eq : (box30373_11_gram63_left.bind (run row30373Orientation.signs 26 0x43957453543143924231b7805410409343924231439071203120921042103210809340939853a972439031903250915021509510)) = box30373_11_gram64_run0 := by decide +kernel

private theorem box30373_11_gram64_run : box30373_11_gram63_left.bind (run row30373Orientation.signs 26 0x43957453543143924231b7805410409343924231439071203120921042103210809340939853a972439031903250915021509510) = box30373_11_gram64_run0 :=
  box30373_11_gram64_run0_eq

private def box30373_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram64_run0 0 0 0 9 (203090004987932) false).map Grid.toRows)
private def box30373_11_gram64_left : Option (Grid 12) := box30373_11_gram64_leftRows.map Grid.ofRows
private theorem box30373_11_gram64_left_eq : splitChild? row30373Orientation.signs box30373_11_gram64_run0 0 0 0 9 (203090004987932) false = box30373_11_gram64_left := by decide +kernel

private def box30373_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram64_run0 0 0 0 9 (203090004987932) true).map Grid.toRows)
private def box30373_11_gram64_right : Option (Grid 12) := box30373_11_gram64_rightRows.map Grid.ofRows
private theorem box30373_11_gram64_right_eq : splitChild? row30373Orientation.signs box30373_11_gram64_run0 0 0 0 9 (203090004987932) true = box30373_11_gram64_right := by decide +kernel

private def box30373_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram64_left.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba703120321084b9b297b0974395729540958453a0815431b780b480921084b9b097a097439540958475a19480939783985374538153b47254314231319091509510))).map Grid.toRows)
private def box30373_11_gram65_run0 : Option (Grid 12) := box30373_11_gram65_run0Rows.map Grid.ofRows
private theorem box30373_11_gram65_run0_eq : (box30373_11_gram64_left.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba703120321084b9b297b0974395729540958453a0815431b780b480921084b9b097a097439540958475a19480939783985374538153b47254314231319091509510)) = box30373_11_gram65_run0 := by decide +kernel

private def box30373_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram65_run0.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba70))).map Grid.toRows)
private def box30373_11_gram65_run32 : Option (Grid 12) := box30373_11_gram65_run32Rows.map Grid.ofRows
private theorem box30373_11_gram65_run32_eq : (box30373_11_gram65_run0.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba70)) = box30373_11_gram65_run32 := by decide +kernel

private def box30373_11_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram65_run32.bind (run row30373Orientation.signs 4 0x42a7a2b6b2a64231))).map Grid.toRows)
private def box30373_11_gram65_run64 : Option (Grid 12) := box30373_11_gram65_run64Rows.map Grid.ofRows
private theorem box30373_11_gram65_run64_eq : (box30373_11_gram65_run32.bind (run row30373Orientation.signs 4 0x42a7a2b6b2a64231)) = box30373_11_gram65_run64 := by decide +kernel

private theorem box30373_11_gram65_run : box30373_11_gram64_left.bind (run row30373Orientation.signs 68 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba703120321084b9b297b0974395729540958453a0815431b780b480921084b9b097a097439540958475a19480939783985374538153b47254314231319091509510) = box30373_11_gram65_run64 :=
  run_from_eq row30373Orientation.signs 32 36 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba703120321084b9b297b0974395729540958453a0815431b780b480921084b9b097a097439540958475a19480939783985374538153b47254314231319091509510 box30373_11_gram65_run0_eq (run_from_eq row30373Orientation.signs 32 4 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba70 box30373_11_gram65_run32_eq (box30373_11_gram65_run64_eq))

def box30373_11_gram65 : Tree 12 := .close 68 0x42a7a2b6b2a6423174b9ba97b297a2974392a9424231b78042a7b097a2b643924231b780ba7074b942a7b097a2b64395a0725431ba80b78074b9b297b097a2b6ba80b780b480ba703120321084b9b297b0974395729540958453a0815431b780b480921084b9b097a097439540958475a19480939783985374538153b47254314231319091509510
private theorem box30373_11_gram65_checked : box30373_11_gram65.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram65_run (by decide +kernel)

private def box30373_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram64_right.bind (run row30373Orientation.signs 32 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80b780b48084b9b297b0974095728540938453a08184315431b78092108210b097a097439584758175a1948093978398537153b472543142317190319091509510))).map Grid.toRows)
private def box30373_11_gram66_run0 : Option (Grid 12) := box30373_11_gram66_run0Rows.map Grid.ofRows
private theorem box30373_11_gram66_run0_eq : (box30373_11_gram64_right.bind (run row30373Orientation.signs 32 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80b780b48084b9b297b0974095728540938453a08184315431b78092108210b097a097439584758175a1948093978398537153b472543142317190319091509510)) = box30373_11_gram66_run0 := by decide +kernel

private def box30373_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram66_run0.bind (run row30373Orientation.signs 31 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80))).map Grid.toRows)
private def box30373_11_gram66_run32 : Option (Grid 12) := box30373_11_gram66_run32Rows.map Grid.ofRows
private theorem box30373_11_gram66_run32_eq : (box30373_11_gram66_run0.bind (run row30373Orientation.signs 31 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80)) = box30373_11_gram66_run32 := by decide +kernel

private theorem box30373_11_gram66_run : box30373_11_gram64_right.bind (run row30373Orientation.signs 63 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80b780b48084b9b297b0974095728540938453a08184315431b78092108210b097a097439584758175a1948093978398537153b472543142317190319091509510) = box30373_11_gram66_run32 :=
  run_from_eq row30373Orientation.signs 32 31 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80b780b48084b9b297b0974095728540938453a08184315431b78092108210b097a097439584758175a1948093978398537153b472543142317190319091509510 box30373_11_gram66_run0_eq (box30373_11_gram66_run32_eq)

def box30373_11_gram66 : Tree 12 := .close 63 0x7421712072a942a7a2b6b2a6a27474a2a942421074b942a7ba97a2b640934392a942ba70421042a7a2b6a0724081ba80b78084b974b9b297b097a2b6ba80b780b48084b9b297b0974095728540938453a08184315431b78092108210b097a097439584758175a1948093978398537153b472543142317190319091509510
private theorem box30373_11_gram66_checked : box30373_11_gram66.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram66_run (by decide +kernel)

def box30373_11_gram64 : Tree 12 := .split 26 0x43957453543143924231b7805410409343924231439071203120921042103210809340939853a972439031903250915021509510 0 9 (203090004987932) box30373_11_gram65 box30373_11_gram66
private theorem box30373_11_gram64_checked : box30373_11_gram64.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram64_run box30373_11_gram64_left_eq box30373_11_gram64_right_eq box30373_11_gram65_checked box30373_11_gram66_checked

private def box30373_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram63_right.bind (run row30373Orientation.signs 32 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a09772858175809397839853825371534392b47242314390b780712031209510921082107253805370537492b172405142314390b190b780325091503150215095304210))).map Grid.toRows)
private def box30373_11_gram67_run0 : Option (Grid 12) := box30373_11_gram67_run0Rows.map Grid.ofRows
private theorem box30373_11_gram67_run0_eq : (box30373_11_gram63_right.bind (run row30373Orientation.signs 32 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a09772858175809397839853825371534392b47242314390b780712031209510921082107253805370537492b172405142314390b190b780325091503150215095304210)) = box30373_11_gram67_run0 := by decide +kernel

private def box30373_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram67_run0.bind (run row30373Orientation.signs 13 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a0977285))).map Grid.toRows)
private def box30373_11_gram67_run32 : Option (Grid 12) := box30373_11_gram67_run32Rows.map Grid.ofRows
private theorem box30373_11_gram67_run32_eq : (box30373_11_gram67_run0.bind (run row30373Orientation.signs 13 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a0977285)) = box30373_11_gram67_run32 := by decide +kernel

private theorem box30373_11_gram67_run : box30373_11_gram63_right.bind (run row30373Orientation.signs 45 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a09772858175809397839853825371534392b47242314390b780712031209510921082107253805370537492b172405142314390b190b780325091503150215095304210) = box30373_11_gram67_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a09772858175809397839853825371534392b47242314390b780712031209510921082107253805370537492b172405142314390b190b780325091503150215095304210 box30373_11_gram67_run0_eq (box30373_11_gram67_run32_eq)

def box30373_11_gram67 : Tree 12 := .close 45 0x74a274b9a2b6b4314231b180ba70b398b397b297b097a09772858175809397839853825371534392b47242314390b780712031209510921082107253805370537492b172405142314390b190b780325091503150215095304210
private theorem box30373_11_gram67_checked : box30373_11_gram67.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram67_run (by decide +kernel)

def box30373_11_gram63 : Tree 12 := .split 23 0xb297b09780934093978398534390b78095109210b09740939783985391724390b78095109210b097409343904093 0 5 (128520434959868) box30373_11_gram64 box30373_11_gram67
private theorem box30373_11_gram63_checked : box30373_11_gram63.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram63_run box30373_11_gram63_left_eq box30373_11_gram63_right_eq box30373_11_gram64_checked box30373_11_gram67_checked

def box30373_11_gram57 : Tree 12 := .split 10 0x9172921095839172987071209210705340512150 0 9 (197958895954157) box30373_11_gram58 box30373_11_gram63
private theorem box30373_11_gram57_checked : box30373_11_gram57.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram57_run box30373_11_gram57_left_eq box30373_11_gram57_right_eq box30373_11_gram58_checked box30373_11_gram63_checked

def box30373_11_gram51 : Tree 12 := .split 1 0x9130 0 5 (120092705581941) box30373_11_gram52 box30373_11_gram57
theorem box30373_11_gram51_checked : box30373_11_gram51.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram51_run box30373_11_gram51_left_eq box30373_11_gram51_right_eq box30373_11_gram52_checked box30373_11_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
