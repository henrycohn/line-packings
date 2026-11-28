module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.Bounds

/-! # Gram checks for row 8145 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_4_gram30_run : box8145_4_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram0_right

private def box8145_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram0_right 0 0 4 5 (111770001300543) false).map Grid.toRows)
private def box8145_4_gram30_left : Option (Grid 12) := box8145_4_gram30_leftRows.map Grid.ofRows
private theorem box8145_4_gram30_left_eq : splitChild? row8145Orientation.signs box8145_4_gram0_right 0 0 4 5 (111770001300543) false = box8145_4_gram30_left := by decide +kernel

private def box8145_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram0_right 0 0 4 5 (111770001300543) true).map Grid.toRows)
private def box8145_4_gram30_right : Option (Grid 12) := box8145_4_gram30_rightRows.map Grid.ofRows
private theorem box8145_4_gram30_right_eq : splitChild? row8145Orientation.signs box8145_4_gram0_right 0 0 4 5 (111770001300543) true = box8145_4_gram30_right := by decide +kernel

private theorem box8145_4_gram31_run : box8145_4_gram30_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram30_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram30_left

private def box8145_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram30_left 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box8145_4_gram31_left : Option (Grid 12) := box8145_4_gram31_leftRows.map Grid.ofRows
private theorem box8145_4_gram31_left_eq : splitChild? row8145Orientation.signs box8145_4_gram30_left 0 0 5 6 (111770001300543) false = box8145_4_gram31_left := by decide +kernel

private def box8145_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram30_left 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box8145_4_gram31_right : Option (Grid 12) := box8145_4_gram31_rightRows.map Grid.ofRows
private theorem box8145_4_gram31_right_eq : splitChild? row8145Orientation.signs box8145_4_gram30_left 0 0 5 6 (111770001300543) true = box8145_4_gram31_right := by decide +kernel

private theorem box8145_4_gram32_run : box8145_4_gram31_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram31_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram31_left

private def box8145_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram31_left 0 0 1 5 (129687539653020) false).map Grid.toRows)
private def box8145_4_gram32_left : Option (Grid 12) := box8145_4_gram32_leftRows.map Grid.ofRows
private theorem box8145_4_gram32_left_eq : splitChild? row8145Orientation.signs box8145_4_gram31_left 0 0 1 5 (129687539653020) false = box8145_4_gram32_left := by decide +kernel

private def box8145_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram31_left 0 0 1 5 (129687539653020) true).map Grid.toRows)
private def box8145_4_gram32_right : Option (Grid 12) := box8145_4_gram32_rightRows.map Grid.ofRows
private theorem box8145_4_gram32_right_eq : splitChild? row8145Orientation.signs box8145_4_gram31_left 0 0 1 5 (129687539653020) true = box8145_4_gram32_right := by decide +kernel

private theorem box8145_4_gram33_run : box8145_4_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram32_left

private def box8145_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram32_left 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram33_left : Option (Grid 12) := box8145_4_gram33_leftRows.map Grid.ofRows
private theorem box8145_4_gram33_left_eq : splitChild? row8145Orientation.signs box8145_4_gram32_left 0 0 4 5 (64837470614226) false = box8145_4_gram33_left := by decide +kernel

private def box8145_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram32_left 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram33_right : Option (Grid 12) := box8145_4_gram33_rightRows.map Grid.ofRows
private theorem box8145_4_gram33_right_eq : splitChild? row8145Orientation.signs box8145_4_gram32_left 0 0 4 5 (64837470614226) true = box8145_4_gram33_right := by decide +kernel

private def box8145_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram33_left.bind (run row8145Orientation.signs 3 0x213032102154))).map Grid.toRows)
private def box8145_4_gram34_run0 : Option (Grid 12) := box8145_4_gram34_run0Rows.map Grid.ofRows
private theorem box8145_4_gram34_run0_eq : (box8145_4_gram33_left.bind (run row8145Orientation.signs 3 0x213032102154)) = box8145_4_gram34_run0 := by decide +kernel

private theorem box8145_4_gram34_run : box8145_4_gram33_left.bind (run row8145Orientation.signs 3 0x213032102154) = box8145_4_gram34_run0 :=
  box8145_4_gram34_run0_eq

private def box8145_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram34_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram34_left : Option (Grid 12) := box8145_4_gram34_leftRows.map Grid.ofRows
private theorem box8145_4_gram34_left_eq : splitChild? row8145Orientation.signs box8145_4_gram34_run0 0 0 5 6 (64837470614226) false = box8145_4_gram34_left := by decide +kernel

private def box8145_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram34_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram34_right : Option (Grid 12) := box8145_4_gram34_rightRows.map Grid.ofRows
private theorem box8145_4_gram34_right_eq : splitChild? row8145Orientation.signs box8145_4_gram34_run0 0 0 5 6 (64837470614226) true = box8145_4_gram34_right := by decide +kernel

private def box8145_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram34_left.bind (run row8145Orientation.signs 32 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642514282412130321082a642a6a465a2658165216586a48654615465a251422130321042a6a465a265216565a251422130321042a6a465a265216565a2a452a265))).map Grid.toRows)
private def box8145_4_gram35_run0 : Option (Grid 12) := box8145_4_gram35_run0Rows.map Grid.ofRows
private theorem box8145_4_gram35_run0_eq : (box8145_4_gram34_left.bind (run row8145Orientation.signs 32 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642514282412130321082a642a6a465a2658165216586a48654615465a251422130321042a6a465a265216565a251422130321042a6a465a265216565a2a452a265)) = box8145_4_gram35_run0 := by decide +kernel

private def box8145_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram35_run0.bind (run row8145Orientation.signs 21 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642))).map Grid.toRows)
private def box8145_4_gram35_run32 : Option (Grid 12) := box8145_4_gram35_run32Rows.map Grid.ofRows
private theorem box8145_4_gram35_run32_eq : (box8145_4_gram35_run0.bind (run row8145Orientation.signs 21 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642)) = box8145_4_gram35_run32 := by decide +kernel

private theorem box8145_4_gram35_run : box8145_4_gram34_left.bind (run row8145Orientation.signs 53 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642514282412130321082a642a6a465a2658165216586a48654615465a251422130321042a6a465a265216565a251422130321042a6a465a265216565a2a452a265) = box8145_4_gram35_run32 :=
  run_from_eq row8145Orientation.signs 32 21 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642514282412130321082a642a6a465a2658165216586a48654615465a251422130321042a6a465a265216565a251422130321042a6a465a265216565a2a452a265 box8145_4_gram35_run0_eq (box8145_4_gram35_run32_eq)

def box8145_4_gram35 : Tree 12 := .close 53 0x85a28541824154212130321082a642a681a6a465a1658165216586a45164615465a25162a15261528642514282412130321082a642a6a465a2658165216586a48654615465a251422130321042a6a465a265216565a251422130321042a6a465a265216565a2a452a265
private theorem box8145_4_gram35_checked : box8145_4_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram35_run (by decide +kernel)

private theorem box8145_4_gram36_run : box8145_4_gram34_right.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram34_right :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram34_right

private def box8145_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram34_right 0 0 1 5 (91713778142942) false).map Grid.toRows)
private def box8145_4_gram36_left : Option (Grid 12) := box8145_4_gram36_leftRows.map Grid.ofRows
private theorem box8145_4_gram36_left_eq : splitChild? row8145Orientation.signs box8145_4_gram34_right 0 0 1 5 (91713778142942) false = box8145_4_gram36_left := by decide +kernel

private def box8145_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram34_right 0 0 1 5 (91713778142942) true).map Grid.toRows)
private def box8145_4_gram36_right : Option (Grid 12) := box8145_4_gram36_rightRows.map Grid.ofRows
private theorem box8145_4_gram36_right_eq : splitChild? row8145Orientation.signs box8145_4_gram34_right 0 0 1 5 (91713778142942) true = box8145_4_gram36_right := by decide +kernel

private def box8145_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_4_gram37_run0 : Option (Grid 12) := box8145_4_gram37_run0Rows.map Grid.ofRows
private theorem box8145_4_gram37_run0_eq : (box8145_4_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_4_gram37_run0 := by decide +kernel

private theorem box8145_4_gram37_run : box8145_4_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_4_gram37_run0 :=
  box8145_4_gram37_run0_eq

private def box8145_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram37_run0 0 0 5 6 (88303735957384) false).map Grid.toRows)
private def box8145_4_gram37_left : Option (Grid 12) := box8145_4_gram37_leftRows.map Grid.ofRows
private theorem box8145_4_gram37_left_eq : splitChild? row8145Orientation.signs box8145_4_gram37_run0 0 0 5 6 (88303735957384) false = box8145_4_gram37_left := by decide +kernel

private def box8145_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram37_run0 0 0 5 6 (88303735957384) true).map Grid.toRows)
private def box8145_4_gram37_right : Option (Grid 12) := box8145_4_gram37_rightRows.map Grid.ofRows
private theorem box8145_4_gram37_right_eq : splitChild? row8145Orientation.signs box8145_4_gram37_run0 0 0 5 6 (88303735957384) true = box8145_4_gram37_right := by decide +kernel

private def box8145_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram37_left.bind (run row8145Orientation.signs 13 0x6152213032102165516221303210a452a15221303210a2652165))).map Grid.toRows)
private def box8145_4_gram38_run0 : Option (Grid 12) := box8145_4_gram38_run0Rows.map Grid.ofRows
private theorem box8145_4_gram38_run0_eq : (box8145_4_gram37_left.bind (run row8145Orientation.signs 13 0x6152213032102165516221303210a452a15221303210a2652165)) = box8145_4_gram38_run0 := by decide +kernel

private theorem box8145_4_gram38_run : box8145_4_gram37_left.bind (run row8145Orientation.signs 13 0x6152213032102165516221303210a452a15221303210a2652165) = box8145_4_gram38_run0 :=
  box8145_4_gram38_run0_eq

private def box8145_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram38_run0 0 0 4 5 (41371205271068) false).map Grid.toRows)
private def box8145_4_gram38_left : Option (Grid 12) := box8145_4_gram38_leftRows.map Grid.ofRows
private theorem box8145_4_gram38_left_eq : splitChild? row8145Orientation.signs box8145_4_gram38_run0 0 0 4 5 (41371205271068) false = box8145_4_gram38_left := by decide +kernel

private def box8145_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram38_run0 0 0 4 5 (41371205271068) true).map Grid.toRows)
private def box8145_4_gram38_right : Option (Grid 12) := box8145_4_gram38_rightRows.map Grid.ofRows
private theorem box8145_4_gram38_right_eq : splitChild? row8145Orientation.signs box8145_4_gram38_run0 0 0 4 5 (41371205271068) true = box8145_4_gram38_right := by decide +kernel

private def box8145_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram38_left.bind (run row8145Orientation.signs 3 0x516461526541))).map Grid.toRows)
private def box8145_4_gram39_run0 : Option (Grid 12) := box8145_4_gram39_run0Rows.map Grid.ofRows
private theorem box8145_4_gram39_run0_eq : (box8145_4_gram38_left.bind (run row8145Orientation.signs 3 0x516461526541)) = box8145_4_gram39_run0 := by decide +kernel

private theorem box8145_4_gram39_run : box8145_4_gram38_left.bind (run row8145Orientation.signs 3 0x516461526541) = box8145_4_gram39_run0 :=
  box8145_4_gram39_run0_eq

def box8145_4_gram39 : Tree 12 := .close 3 0x516461526541
private theorem box8145_4_gram39_checked : box8145_4_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram39_run (by decide +kernel)

private def box8145_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram38_right.bind (run row8145Orientation.signs 12 0xa6212130321021a6a1848192824182a6a465865492549154))).map Grid.toRows)
private def box8145_4_gram40_run0 : Option (Grid 12) := box8145_4_gram40_run0Rows.map Grid.ofRows
private theorem box8145_4_gram40_run0_eq : (box8145_4_gram38_right.bind (run row8145Orientation.signs 12 0xa6212130321021a6a1848192824182a6a465865492549154)) = box8145_4_gram40_run0 := by decide +kernel

private theorem box8145_4_gram40_run : box8145_4_gram38_right.bind (run row8145Orientation.signs 12 0xa6212130321021a6a1848192824182a6a465865492549154) = box8145_4_gram40_run0 :=
  box8145_4_gram40_run0_eq

def box8145_4_gram40 : Tree 12 := .close 12 0xa6212130321021a6a1848192824182a6a465865492549154
private theorem box8145_4_gram40_checked : box8145_4_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram40_run (by decide +kernel)

def box8145_4_gram38 : Tree 12 := .split 13 0x6152213032102165516221303210a452a15221303210a2652165 4 5 (41371205271068) box8145_4_gram39 box8145_4_gram40
private theorem box8145_4_gram38_checked : box8145_4_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram38_run box8145_4_gram38_left_eq box8145_4_gram38_right_eq box8145_4_gram39_checked box8145_4_gram40_checked

private def box8145_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram37_right.bind (run row8145Orientation.signs 6 0x652121303210216551626152))).map Grid.toRows)
private def box8145_4_gram41_run0 : Option (Grid 12) := box8145_4_gram41_run0Rows.map Grid.ofRows
private theorem box8145_4_gram41_run0_eq : (box8145_4_gram37_right.bind (run row8145Orientation.signs 6 0x652121303210216551626152)) = box8145_4_gram41_run0 := by decide +kernel

private theorem box8145_4_gram41_run : box8145_4_gram37_right.bind (run row8145Orientation.signs 6 0x652121303210216551626152) = box8145_4_gram41_run0 :=
  box8145_4_gram41_run0_eq

def box8145_4_gram41 : Tree 12 := .close 6 0x652121303210216551626152
private theorem box8145_4_gram41_checked : box8145_4_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram41_run (by decide +kernel)

def box8145_4_gram37 : Tree 12 := .split 5 0x21303210213032102154 5 6 (88303735957384) box8145_4_gram38 box8145_4_gram41
private theorem box8145_4_gram37_checked : box8145_4_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram37_run box8145_4_gram37_left_eq box8145_4_gram37_right_eq box8145_4_gram38_checked box8145_4_gram41_checked

private def box8145_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram36_right.bind (run row8145Orientation.signs 8 0x51646152514265212130321021546152))).map Grid.toRows)
private def box8145_4_gram42_run0 : Option (Grid 12) := box8145_4_gram42_run0Rows.map Grid.ofRows
private theorem box8145_4_gram42_run0_eq : (box8145_4_gram36_right.bind (run row8145Orientation.signs 8 0x51646152514265212130321021546152)) = box8145_4_gram42_run0 := by decide +kernel

private theorem box8145_4_gram42_run : box8145_4_gram36_right.bind (run row8145Orientation.signs 8 0x51646152514265212130321021546152) = box8145_4_gram42_run0 :=
  box8145_4_gram42_run0_eq

def box8145_4_gram42 : Tree 12 := .close 8 0x51646152514265212130321021546152
private theorem box8145_4_gram42_checked : box8145_4_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram42_run (by decide +kernel)

def box8145_4_gram36 : Tree 12 := .split 0 0x0 1 5 (91713778142942) box8145_4_gram37 box8145_4_gram42
private theorem box8145_4_gram36_checked : box8145_4_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram36_run box8145_4_gram36_left_eq box8145_4_gram36_right_eq box8145_4_gram37_checked box8145_4_gram42_checked

def box8145_4_gram34 : Tree 12 := .split 3 0x213032102154 5 6 (64837470614226) box8145_4_gram35 box8145_4_gram36
private theorem box8145_4_gram34_checked : box8145_4_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram34_run box8145_4_gram34_left_eq box8145_4_gram34_right_eq box8145_4_gram35_checked box8145_4_gram36_checked

private def box8145_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452))).map Grid.toRows)
private def box8145_4_gram43_run0 : Option (Grid 12) := box8145_4_gram43_run0Rows.map Grid.ofRows
private theorem box8145_4_gram43_run0_eq : (box8145_4_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452)) = box8145_4_gram43_run0 := by decide +kernel

private theorem box8145_4_gram43_run : box8145_4_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452) = box8145_4_gram43_run0 :=
  box8145_4_gram43_run0_eq

private def box8145_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram43_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram43_left : Option (Grid 12) := box8145_4_gram43_leftRows.map Grid.ofRows
private theorem box8145_4_gram43_left_eq : splitChild? row8145Orientation.signs box8145_4_gram43_run0 0 0 5 6 (64837470614226) false = box8145_4_gram43_left := by decide +kernel

private def box8145_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram43_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram43_right : Option (Grid 12) := box8145_4_gram43_rightRows.map Grid.ofRows
private theorem box8145_4_gram43_right_eq : splitChild? row8145Orientation.signs box8145_4_gram43_run0 0 0 5 6 (64837470614226) true = box8145_4_gram43_right := by decide +kernel

private def box8145_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram43_left.bind (run row8145Orientation.signs 32 0x85b685a686a265a28642824121303210a2654265216565a251622130321082a681a6a2652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265a165216565a2a265))).map Grid.toRows)
private def box8145_4_gram44_run0 : Option (Grid 12) := box8145_4_gram44_run0Rows.map Grid.ofRows
private theorem box8145_4_gram44_run0_eq : (box8145_4_gram43_left.bind (run row8145Orientation.signs 32 0x85b685a686a265a28642824121303210a2654265216565a251622130321082a681a6a2652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265a165216565a2a265)) = box8145_4_gram44_run0 := by decide +kernel

private def box8145_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram44_run0.bind (run row8145Orientation.signs 7 0x85b685a686a265a2864282412130))).map Grid.toRows)
private def box8145_4_gram44_run32 : Option (Grid 12) := box8145_4_gram44_run32Rows.map Grid.ofRows
private theorem box8145_4_gram44_run32_eq : (box8145_4_gram44_run0.bind (run row8145Orientation.signs 7 0x85b685a686a265a2864282412130)) = box8145_4_gram44_run32 := by decide +kernel

private theorem box8145_4_gram44_run : box8145_4_gram43_left.bind (run row8145Orientation.signs 39 0x85b685a686a265a28642824121303210a2654265216565a251622130321082a681a6a2652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265a165216565a2a265) = box8145_4_gram44_run32 :=
  run_from_eq row8145Orientation.signs 32 7 0x85b685a686a265a28642824121303210a2654265216565a251622130321082a681a6a2652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265a165216565a2a265 box8145_4_gram44_run0_eq (box8145_4_gram44_run32_eq)

def box8145_4_gram44 : Tree 12 := .close 39 0x85b685a686a265a28642824121303210a2654265216565a251622130321082a681a6a2652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265a165216565a2a265
private theorem box8145_4_gram44_checked : box8145_4_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram44_run (by decide +kernel)

private def box8145_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram43_right.bind (run row8145Orientation.signs 3 0x82a6a2658654))).map Grid.toRows)
private def box8145_4_gram45_run0 : Option (Grid 12) := box8145_4_gram45_run0Rows.map Grid.ofRows
private theorem box8145_4_gram45_run0_eq : (box8145_4_gram43_right.bind (run row8145Orientation.signs 3 0x82a6a2658654)) = box8145_4_gram45_run0 := by decide +kernel

private theorem box8145_4_gram45_run : box8145_4_gram43_right.bind (run row8145Orientation.signs 3 0x82a6a2658654) = box8145_4_gram45_run0 :=
  box8145_4_gram45_run0_eq

private def box8145_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram45_run0 0 0 1 5 (91713778142942) false).map Grid.toRows)
private def box8145_4_gram45_left : Option (Grid 12) := box8145_4_gram45_leftRows.map Grid.ofRows
private theorem box8145_4_gram45_left_eq : splitChild? row8145Orientation.signs box8145_4_gram45_run0 0 0 1 5 (91713778142942) false = box8145_4_gram45_left := by decide +kernel

private def box8145_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram45_run0 0 0 1 5 (91713778142942) true).map Grid.toRows)
private def box8145_4_gram45_right : Option (Grid 12) := box8145_4_gram45_rightRows.map Grid.ofRows
private theorem box8145_4_gram45_right_eq : splitChild? row8145Orientation.signs box8145_4_gram45_run0 0 0 1 5 (91713778142942) true = box8145_4_gram45_right := by decide +kernel

private def box8145_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram45_left.bind (run row8145Orientation.signs 32 0x21303210a1848192a46192518241a184a1626152a46121303210a162a1526152213032102184819292512130321021848192914282919251824121303210a16521659154))).map Grid.toRows)
private def box8145_4_gram46_run0 : Option (Grid 12) := box8145_4_gram46_run0Rows.map Grid.ofRows
private theorem box8145_4_gram46_run0_eq : (box8145_4_gram45_left.bind (run row8145Orientation.signs 32 0x21303210a1848192a46192518241a184a1626152a46121303210a162a1526152213032102184819292512130321021848192914282919251824121303210a16521659154)) = box8145_4_gram46_run0 := by decide +kernel

private def box8145_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram46_run0.bind (run row8145Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box8145_4_gram46_run32 : Option (Grid 12) := box8145_4_gram46_run32Rows.map Grid.ofRows
private theorem box8145_4_gram46_run32_eq : (box8145_4_gram46_run0.bind (run row8145Orientation.signs 2 0x21303210)) = box8145_4_gram46_run32 := by decide +kernel

private theorem box8145_4_gram46_run : box8145_4_gram45_left.bind (run row8145Orientation.signs 34 0x21303210a1848192a46192518241a184a1626152a46121303210a162a1526152213032102184819292512130321021848192914282919251824121303210a16521659154) = box8145_4_gram46_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x21303210a1848192a46192518241a184a1626152a46121303210a162a1526152213032102184819292512130321021848192914282919251824121303210a16521659154 box8145_4_gram46_run0_eq (box8145_4_gram46_run32_eq)

private def box8145_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram46_run32 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box8145_4_gram46_left : Option (Grid 12) := box8145_4_gram46_leftRows.map Grid.ofRows
private theorem box8145_4_gram46_left_eq : splitChild? row8145Orientation.signs box8145_4_gram46_run32 0 0 4 5 (88303735957384) false = box8145_4_gram46_left := by decide +kernel

private def box8145_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram46_run32 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box8145_4_gram46_right : Option (Grid 12) := box8145_4_gram46_rightRows.map Grid.ofRows
private theorem box8145_4_gram46_right_eq : splitChild? row8145Orientation.signs box8145_4_gram46_run32 0 0 4 5 (88303735957384) true = box8145_4_gram46_right := by decide +kernel

private def box8145_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram46_left.bind (run row8145Orientation.signs 26 0x982121303210219882a686a586548541652121303210218485428142829121303210219882a681a6a184865492549154a4618541))).map Grid.toRows)
private def box8145_4_gram47_run0 : Option (Grid 12) := box8145_4_gram47_run0Rows.map Grid.ofRows
private theorem box8145_4_gram47_run0_eq : (box8145_4_gram46_left.bind (run row8145Orientation.signs 26 0x982121303210219882a686a586548541652121303210218485428142829121303210219882a681a6a184865492549154a4618541)) = box8145_4_gram47_run0 := by decide +kernel

private theorem box8145_4_gram47_run : box8145_4_gram46_left.bind (run row8145Orientation.signs 26 0x982121303210219882a686a586548541652121303210218485428142829121303210219882a681a6a184865492549154a4618541) = box8145_4_gram47_run0 :=
  box8145_4_gram47_run0_eq

def box8145_4_gram47 : Tree 12 := .close 26 0x982121303210219882a686a586548541652121303210218485428142829121303210219882a681a6a184865492549154a4618541
private theorem box8145_4_gram47_checked : box8145_4_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram47_run (by decide +kernel)

private def box8145_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram46_right.bind (run row8145Orientation.signs 32 0x7031713071a970a9a9b8a7b897b8a198a184b86490548192a982a0625062865285428291a461a26192519051605140516521502121303210219882a681a6b465a18491649654865492549154a45260525042))).map Grid.toRows)
private def box8145_4_gram48_run0 : Option (Grid 12) := box8145_4_gram48_run0Rows.map Grid.ofRows
private theorem box8145_4_gram48_run0_eq : (box8145_4_gram46_right.bind (run row8145Orientation.signs 32 0x7031713071a970a9a9b8a7b897b8a198a184b86490548192a982a0625062865285428291a461a26192519051605140516521502121303210219882a681a6b465a18491649654865492549154a45260525042)) = box8145_4_gram48_run0 := by decide +kernel

private def box8145_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram48_run0.bind (run row8145Orientation.signs 9 0x7031713071a970a9a9b8a7b897b8a198a184))).map Grid.toRows)
private def box8145_4_gram48_run32 : Option (Grid 12) := box8145_4_gram48_run32Rows.map Grid.ofRows
private theorem box8145_4_gram48_run32_eq : (box8145_4_gram48_run0.bind (run row8145Orientation.signs 9 0x7031713071a970a9a9b8a7b897b8a198a184)) = box8145_4_gram48_run32 := by decide +kernel

private theorem box8145_4_gram48_run : box8145_4_gram46_right.bind (run row8145Orientation.signs 41 0x7031713071a970a9a9b8a7b897b8a198a184b86490548192a982a0625062865285428291a461a26192519051605140516521502121303210219882a681a6b465a18491649654865492549154a45260525042) = box8145_4_gram48_run32 :=
  run_from_eq row8145Orientation.signs 32 9 0x7031713071a970a9a9b8a7b897b8a198a184b86490548192a982a0625062865285428291a461a26192519051605140516521502121303210219882a681a6b465a18491649654865492549154a45260525042 box8145_4_gram48_run0_eq (box8145_4_gram48_run32_eq)

def box8145_4_gram48 : Tree 12 := .close 41 0x7031713071a970a9a9b8a7b897b8a198a184b86490548192a982a0625062865285428291a461a26192519051605140516521502121303210219882a681a6b465a18491649654865492549154a45260525042
private theorem box8145_4_gram48_checked : box8145_4_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram48_run (by decide +kernel)

def box8145_4_gram46 : Tree 12 := .split 34 0x21303210a1848192a46192518241a184a1626152a46121303210a162a1526152213032102184819292512130321021848192914282919251824121303210a16521659154 4 5 (88303735957384) box8145_4_gram47 box8145_4_gram48
private theorem box8145_4_gram46_checked : box8145_4_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram46_run box8145_4_gram46_left_eq box8145_4_gram46_right_eq box8145_4_gram47_checked box8145_4_gram48_checked

private theorem box8145_4_gram49_run : box8145_4_gram45_right.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram45_right :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram45_right

private def box8145_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram45_right 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box8145_4_gram49_left : Option (Grid 12) := box8145_4_gram49_leftRows.map Grid.ofRows
private theorem box8145_4_gram49_left_eq : splitChild? row8145Orientation.signs box8145_4_gram45_right 0 0 4 5 (88303735957384) false = box8145_4_gram49_left := by decide +kernel

private def box8145_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram45_right 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box8145_4_gram49_right : Option (Grid 12) := box8145_4_gram49_rightRows.map Grid.ofRows
private theorem box8145_4_gram49_right_eq : splitChild? row8145Orientation.signs box8145_4_gram45_right 0 0 4 5 (88303735957384) true = box8145_4_gram49_right := by decide +kernel

private def box8145_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram49_left.bind (run row8145Orientation.signs 30 0x83212130321082a686a5216581648654516261528342425185418241652143212130321021658192516261522130321082a621658654925491542154))).map Grid.toRows)
private def box8145_4_gram50_run0 : Option (Grid 12) := box8145_4_gram50_run0Rows.map Grid.ofRows
private theorem box8145_4_gram50_run0_eq : (box8145_4_gram49_left.bind (run row8145Orientation.signs 30 0x83212130321082a686a5216581648654516261528342425185418241652143212130321021658192516261522130321082a621658654925491542154)) = box8145_4_gram50_run0 := by decide +kernel

private theorem box8145_4_gram50_run : box8145_4_gram49_left.bind (run row8145Orientation.signs 30 0x83212130321082a686a5216581648654516261528342425185418241652143212130321021658192516261522130321082a621658654925491542154) = box8145_4_gram50_run0 :=
  box8145_4_gram50_run0_eq

def box8145_4_gram50 : Tree 12 := .close 30 0x83212130321082a686a5216581648654516261528342425185418241652143212130321021658192516261522130321082a621658654925491542154
private theorem box8145_4_gram50_checked : box8145_4_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram50_run (by decide +kernel)

private def box8145_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram49_right.bind (run row8145Orientation.signs 13 0x5162213032102184819282412130321082a62165819486542154))).map Grid.toRows)
private def box8145_4_gram51_run0 : Option (Grid 12) := box8145_4_gram51_run0Rows.map Grid.ofRows
private theorem box8145_4_gram51_run0_eq : (box8145_4_gram49_right.bind (run row8145Orientation.signs 13 0x5162213032102184819282412130321082a62165819486542154)) = box8145_4_gram51_run0 := by decide +kernel

private theorem box8145_4_gram51_run : box8145_4_gram49_right.bind (run row8145Orientation.signs 13 0x5162213032102184819282412130321082a62165819486542154) = box8145_4_gram51_run0 :=
  box8145_4_gram51_run0_eq

def box8145_4_gram51 : Tree 12 := .close 13 0x5162213032102184819282412130321082a62165819486542154
private theorem box8145_4_gram51_checked : box8145_4_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram51_run (by decide +kernel)

def box8145_4_gram49 : Tree 12 := .split 0 0x0 4 5 (88303735957384) box8145_4_gram50 box8145_4_gram51
private theorem box8145_4_gram49_checked : box8145_4_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram49_run box8145_4_gram49_left_eq box8145_4_gram49_right_eq box8145_4_gram50_checked box8145_4_gram51_checked

def box8145_4_gram45 : Tree 12 := .split 3 0x82a6a2658654 1 5 (91713778142942) box8145_4_gram46 box8145_4_gram49
private theorem box8145_4_gram45_checked : box8145_4_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram43_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram45_run box8145_4_gram45_left_eq box8145_4_gram45_right_eq box8145_4_gram46_checked box8145_4_gram49_checked

def box8145_4_gram43 : Tree 12 := .split 3 0x92549154a452 5 6 (64837470614226) box8145_4_gram44 box8145_4_gram45
private theorem box8145_4_gram43_checked : box8145_4_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram43_run box8145_4_gram43_left_eq box8145_4_gram43_right_eq box8145_4_gram44_checked box8145_4_gram45_checked

def box8145_4_gram33 : Tree 12 := .split 0 0x0 4 5 (64837470614226) box8145_4_gram34 box8145_4_gram43
private theorem box8145_4_gram33_checked : box8145_4_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram33_run box8145_4_gram33_left_eq box8145_4_gram33_right_eq box8145_4_gram34_checked box8145_4_gram43_checked

private theorem box8145_4_gram52_run : box8145_4_gram32_right.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram32_right :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram32_right

private def box8145_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram32_right 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram52_left : Option (Grid 12) := box8145_4_gram52_leftRows.map Grid.ofRows
private theorem box8145_4_gram52_left_eq : splitChild? row8145Orientation.signs box8145_4_gram32_right 0 0 4 5 (64837470614226) false = box8145_4_gram52_left := by decide +kernel

private def box8145_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram32_right 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram52_right : Option (Grid 12) := box8145_4_gram52_rightRows.map Grid.ofRows
private theorem box8145_4_gram52_right_eq : splitChild? row8145Orientation.signs box8145_4_gram32_right 0 0 4 5 (64837470614226) true = box8145_4_gram52_right := by decide +kernel

private def box8145_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram52_left.bind (run row8145Orientation.signs 9 0x421021544052514250412140405251425041))).map Grid.toRows)
private def box8145_4_gram53_run0 : Option (Grid 12) := box8145_4_gram53_run0Rows.map Grid.ofRows
private theorem box8145_4_gram53_run0_eq : (box8145_4_gram52_left.bind (run row8145Orientation.signs 9 0x421021544052514250412140405251425041)) = box8145_4_gram53_run0 := by decide +kernel

private theorem box8145_4_gram53_run : box8145_4_gram52_left.bind (run row8145Orientation.signs 9 0x421021544052514250412140405251425041) = box8145_4_gram53_run0 :=
  box8145_4_gram53_run0_eq

def box8145_4_gram53 : Tree 12 := .close 9 0x421021544052514250412140405251425041
private theorem box8145_4_gram53_checked : box8145_4_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram53_run (by decide +kernel)

private def box8145_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram52_right.bind (run row8145Orientation.signs 1 0xa452))).map Grid.toRows)
private def box8145_4_gram54_run0 : Option (Grid 12) := box8145_4_gram54_run0Rows.map Grid.ofRows
private theorem box8145_4_gram54_run0_eq : (box8145_4_gram52_right.bind (run row8145Orientation.signs 1 0xa452)) = box8145_4_gram54_run0 := by decide +kernel

private theorem box8145_4_gram54_run : box8145_4_gram52_right.bind (run row8145Orientation.signs 1 0xa452) = box8145_4_gram54_run0 :=
  box8145_4_gram54_run0_eq

private def box8145_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram54_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram54_left : Option (Grid 12) := box8145_4_gram54_leftRows.map Grid.ofRows
private theorem box8145_4_gram54_left_eq : splitChild? row8145Orientation.signs box8145_4_gram54_run0 0 0 5 6 (64837470614226) false = box8145_4_gram54_left := by decide +kernel

private def box8145_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram54_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram54_right : Option (Grid 12) := box8145_4_gram54_rightRows.map Grid.ofRows
private theorem box8145_4_gram54_right_eq : splitChild? row8145Orientation.signs box8145_4_gram54_run0 0 0 5 6 (64837470614226) true = box8145_4_gram54_right := by decide +kernel

private def box8145_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram54_left.bind (run row8145Orientation.signs 32 0x3120216551422130321021a665a2a152514221303210a2654265a165215465a2514221303210a2654265215465a221303210a2654265215465a2a265426565a2a26565a2a265))).map Grid.toRows)
private def box8145_4_gram55_run0 : Option (Grid 12) := box8145_4_gram55_run0Rows.map Grid.ofRows
private theorem box8145_4_gram55_run0_eq : (box8145_4_gram54_left.bind (run row8145Orientation.signs 32 0x3120216551422130321021a665a2a152514221303210a2654265a165215465a2514221303210a2654265215465a221303210a2654265215465a2a265426565a2a26565a2a265)) = box8145_4_gram55_run0 := by decide +kernel

private def box8145_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram55_run0.bind (run row8145Orientation.signs 3 0x312021655142))).map Grid.toRows)
private def box8145_4_gram55_run32 : Option (Grid 12) := box8145_4_gram55_run32Rows.map Grid.ofRows
private theorem box8145_4_gram55_run32_eq : (box8145_4_gram55_run0.bind (run row8145Orientation.signs 3 0x312021655142)) = box8145_4_gram55_run32 := by decide +kernel

private theorem box8145_4_gram55_run : box8145_4_gram54_left.bind (run row8145Orientation.signs 35 0x3120216551422130321021a665a2a152514221303210a2654265a165215465a2514221303210a2654265215465a221303210a2654265215465a2a265426565a2a26565a2a265) = box8145_4_gram55_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x3120216551422130321021a665a2a152514221303210a2654265a165215465a2514221303210a2654265215465a221303210a2654265215465a2a265426565a2a26565a2a265 box8145_4_gram55_run0_eq (box8145_4_gram55_run32_eq)

def box8145_4_gram55 : Tree 12 := .close 35 0x3120216551422130321021a665a2a152514221303210a2654265a165215465a2514221303210a2654265215465a221303210a2654265215465a2a265426565a2a26565a2a265
private theorem box8145_4_gram55_checked : box8145_4_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram55_run (by decide +kernel)

private def box8145_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram54_right.bind (run row8145Orientation.signs 3 0x82a6a2658654))).map Grid.toRows)
private def box8145_4_gram56_run0 : Option (Grid 12) := box8145_4_gram56_run0Rows.map Grid.ofRows
private theorem box8145_4_gram56_run0_eq : (box8145_4_gram54_right.bind (run row8145Orientation.signs 3 0x82a6a2658654)) = box8145_4_gram56_run0 := by decide +kernel

private theorem box8145_4_gram56_run : box8145_4_gram54_right.bind (run row8145Orientation.signs 3 0x82a6a2658654) = box8145_4_gram56_run0 :=
  box8145_4_gram56_run0_eq

private def box8145_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram56_run0 0 0 1 5 (167661301163098) false).map Grid.toRows)
private def box8145_4_gram56_left : Option (Grid 12) := box8145_4_gram56_leftRows.map Grid.ofRows
private theorem box8145_4_gram56_left_eq : splitChild? row8145Orientation.signs box8145_4_gram56_run0 0 0 1 5 (167661301163098) false = box8145_4_gram56_left := by decide +kernel

private def box8145_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram56_run0 0 0 1 5 (167661301163098) true).map Grid.toRows)
private def box8145_4_gram56_right : Option (Grid 12) := box8145_4_gram56_rightRows.map Grid.ofRows
private theorem box8145_4_gram56_right_eq : splitChild? row8145Orientation.signs box8145_4_gram56_run0 0 0 1 5 (167661301163098) true = box8145_4_gram56_right := by decide +kernel

private theorem box8145_4_gram57_run : box8145_4_gram56_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram56_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram56_left

private def box8145_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram56_left 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box8145_4_gram57_left : Option (Grid 12) := box8145_4_gram57_leftRows.map Grid.ofRows
private theorem box8145_4_gram57_left_eq : splitChild? row8145Orientation.signs box8145_4_gram56_left 0 0 4 5 (88303735957384) false = box8145_4_gram57_left := by decide +kernel

private def box8145_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram56_left 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box8145_4_gram57_right : Option (Grid 12) := box8145_4_gram57_rightRows.map Grid.ofRows
private theorem box8145_4_gram57_right_eq : splitChild? row8145Orientation.signs box8145_4_gram56_left 0 0 4 5 (88303735957384) true = box8145_4_gram57_right := by decide +kernel

private def box8145_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram57_left.bind (run row8145Orientation.signs 6 0x516261525142213032102154))).map Grid.toRows)
private def box8145_4_gram58_run0 : Option (Grid 12) := box8145_4_gram58_run0Rows.map Grid.ofRows
private theorem box8145_4_gram58_run0_eq : (box8145_4_gram57_left.bind (run row8145Orientation.signs 6 0x516261525142213032102154)) = box8145_4_gram58_run0 := by decide +kernel

private theorem box8145_4_gram58_run : box8145_4_gram57_left.bind (run row8145Orientation.signs 6 0x516261525142213032102154) = box8145_4_gram58_run0 :=
  box8145_4_gram58_run0_eq

def box8145_4_gram58 : Tree 12 := .close 6 0x516261525142213032102154
private theorem box8145_4_gram58_checked : box8145_4_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram58_run (by decide +kernel)

private def box8145_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram57_right.bind (run row8145Orientation.signs 15 0x516261526521213032102184819282912130321082a68654925491542154))).map Grid.toRows)
private def box8145_4_gram59_run0 : Option (Grid 12) := box8145_4_gram59_run0Rows.map Grid.ofRows
private theorem box8145_4_gram59_run0_eq : (box8145_4_gram57_right.bind (run row8145Orientation.signs 15 0x516261526521213032102184819282912130321082a68654925491542154)) = box8145_4_gram59_run0 := by decide +kernel

private theorem box8145_4_gram59_run : box8145_4_gram57_right.bind (run row8145Orientation.signs 15 0x516261526521213032102184819282912130321082a68654925491542154) = box8145_4_gram59_run0 :=
  box8145_4_gram59_run0_eq

def box8145_4_gram59 : Tree 12 := .close 15 0x516261526521213032102184819282912130321082a68654925491542154
private theorem box8145_4_gram59_checked : box8145_4_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram59_run (by decide +kernel)

def box8145_4_gram57 : Tree 12 := .split 0 0x0 4 5 (88303735957384) box8145_4_gram58 box8145_4_gram59
private theorem box8145_4_gram57_checked : box8145_4_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram57_run box8145_4_gram57_left_eq box8145_4_gram57_right_eq box8145_4_gram58_checked box8145_4_gram59_checked

private def box8145_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram56_right.bind (run row8145Orientation.signs 32 0x8074806474a3748380734073a46374637063a3528342534243616341603143212130631053103210a3872154a362605283425142634182415041432121306320431032102154605240515041))).map Grid.toRows)
private def box8145_4_gram60_run0 : Option (Grid 12) := box8145_4_gram60_run0Rows.map Grid.ofRows
private theorem box8145_4_gram60_run0_eq : (box8145_4_gram56_right.bind (run row8145Orientation.signs 32 0x8074806474a3748380734073a46374637063a3528342534243616341603143212130631053103210a3872154a362605283425142634182415041432121306320431032102154605240515041)) = box8145_4_gram60_run0 := by decide +kernel

private def box8145_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram60_run0.bind (run row8145Orientation.signs 6 0x8074806474a3748380734073))).map Grid.toRows)
private def box8145_4_gram60_run32 : Option (Grid 12) := box8145_4_gram60_run32Rows.map Grid.ofRows
private theorem box8145_4_gram60_run32_eq : (box8145_4_gram60_run0.bind (run row8145Orientation.signs 6 0x8074806474a3748380734073)) = box8145_4_gram60_run32 := by decide +kernel

private theorem box8145_4_gram60_run : box8145_4_gram56_right.bind (run row8145Orientation.signs 38 0x8074806474a3748380734073a46374637063a3528342534243616341603143212130631053103210a3872154a362605283425142634182415041432121306320431032102154605240515041) = box8145_4_gram60_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0x8074806474a3748380734073a46374637063a3528342534243616341603143212130631053103210a3872154a362605283425142634182415041432121306320431032102154605240515041 box8145_4_gram60_run0_eq (box8145_4_gram60_run32_eq)

def box8145_4_gram60 : Tree 12 := .close 38 0x8074806474a3748380734073a46374637063a3528342534243616341603143212130631053103210a3872154a362605283425142634182415041432121306320431032102154605240515041
private theorem box8145_4_gram60_checked : box8145_4_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram60_run (by decide +kernel)

def box8145_4_gram56 : Tree 12 := .split 3 0x82a6a2658654 1 5 (167661301163098) box8145_4_gram57 box8145_4_gram60
private theorem box8145_4_gram56_checked : box8145_4_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram56_run box8145_4_gram56_left_eq box8145_4_gram56_right_eq box8145_4_gram57_checked box8145_4_gram60_checked

def box8145_4_gram54 : Tree 12 := .split 1 0xa452 5 6 (64837470614226) box8145_4_gram55 box8145_4_gram56
private theorem box8145_4_gram54_checked : box8145_4_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram52_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram54_run box8145_4_gram54_left_eq box8145_4_gram54_right_eq box8145_4_gram55_checked box8145_4_gram56_checked

def box8145_4_gram52 : Tree 12 := .split 0 0x0 4 5 (64837470614226) box8145_4_gram53 box8145_4_gram54
private theorem box8145_4_gram52_checked : box8145_4_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram52_run box8145_4_gram52_left_eq box8145_4_gram52_right_eq box8145_4_gram53_checked box8145_4_gram54_checked

def box8145_4_gram32 : Tree 12 := .split 0 0x0 1 5 (129687539653020) box8145_4_gram33 box8145_4_gram52
private theorem box8145_4_gram32_checked : box8145_4_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram32_run box8145_4_gram32_left_eq box8145_4_gram32_right_eq box8145_4_gram33_checked box8145_4_gram52_checked

private def box8145_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062))).map Grid.toRows)
private def box8145_4_gram61_run0 : Option (Grid 12) := box8145_4_gram61_run0Rows.map Grid.ofRows
private theorem box8145_4_gram61_run0_eq : (box8145_4_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062)) = box8145_4_gram61_run0 := by decide +kernel

private theorem box8145_4_gram61_run : box8145_4_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062) = box8145_4_gram61_run0 :=
  box8145_4_gram61_run0_eq

private def box8145_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram61_run0 0 0 1 5 (129687539653020) false).map Grid.toRows)
private def box8145_4_gram61_left : Option (Grid 12) := box8145_4_gram61_leftRows.map Grid.ofRows
private theorem box8145_4_gram61_left_eq : splitChild? row8145Orientation.signs box8145_4_gram61_run0 0 0 1 5 (129687539653020) false = box8145_4_gram61_left := by decide +kernel

private def box8145_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram61_run0 0 0 1 5 (129687539653020) true).map Grid.toRows)
private def box8145_4_gram61_right : Option (Grid 12) := box8145_4_gram61_rightRows.map Grid.ofRows
private theorem box8145_4_gram61_right_eq : splitChild? row8145Orientation.signs box8145_4_gram61_run0 0 0 1 5 (129687539653020) true = box8145_4_gram61_right := by decide +kernel

private theorem box8145_4_gram62_run : box8145_4_gram61_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram61_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram61_left

private def box8145_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram61_left 0 0 5 6 (158702531986860) false).map Grid.toRows)
private def box8145_4_gram62_left : Option (Grid 12) := box8145_4_gram62_leftRows.map Grid.ofRows
private theorem box8145_4_gram62_left_eq : splitChild? row8145Orientation.signs box8145_4_gram61_left 0 0 5 6 (158702531986860) false = box8145_4_gram62_left := by decide +kernel

private def box8145_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram61_left 0 0 5 6 (158702531986860) true).map Grid.toRows)
private def box8145_4_gram62_right : Option (Grid 12) := box8145_4_gram62_rightRows.map Grid.ofRows
private theorem box8145_4_gram62_right_eq : splitChild? row8145Orientation.signs box8145_4_gram61_left 0 0 5 6 (158702531986860) true = box8145_4_gram62_right := by decide +kernel

private def box8145_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram62_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_4_gram63_run0 : Option (Grid 12) := box8145_4_gram63_run0Rows.map Grid.ofRows
private theorem box8145_4_gram63_run0_eq : (box8145_4_gram62_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_4_gram63_run0 := by decide +kernel

private theorem box8145_4_gram63_run : box8145_4_gram62_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_4_gram63_run0 :=
  box8145_4_gram63_run0_eq

private def box8145_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram63_run0 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram63_left : Option (Grid 12) := box8145_4_gram63_leftRows.map Grid.ofRows
private theorem box8145_4_gram63_left_eq : splitChild? row8145Orientation.signs box8145_4_gram63_run0 0 0 4 5 (64837470614226) false = box8145_4_gram63_left := by decide +kernel

private def box8145_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram63_run0 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram63_right : Option (Grid 12) := box8145_4_gram63_rightRows.map Grid.ofRows
private theorem box8145_4_gram63_right_eq : splitChild? row8145Orientation.signs box8145_4_gram63_run0 0 0 4 5 (64837470614226) true = box8145_4_gram63_right := by decide +kernel

private def box8145_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram63_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_4_gram64_run0 : Option (Grid 12) := box8145_4_gram64_run0Rows.map Grid.ofRows
private theorem box8145_4_gram64_run0_eq : (box8145_4_gram63_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_4_gram64_run0 := by decide +kernel

private theorem box8145_4_gram64_run : box8145_4_gram63_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_4_gram64_run0 :=
  box8145_4_gram64_run0_eq

private def box8145_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram64_run0 0 0 1 5 (91713778142942) false).map Grid.toRows)
private def box8145_4_gram64_left : Option (Grid 12) := box8145_4_gram64_leftRows.map Grid.ofRows
private theorem box8145_4_gram64_left_eq : splitChild? row8145Orientation.signs box8145_4_gram64_run0 0 0 1 5 (91713778142942) false = box8145_4_gram64_left := by decide +kernel

private def box8145_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram64_run0 0 0 1 5 (91713778142942) true).map Grid.toRows)
private def box8145_4_gram64_right : Option (Grid 12) := box8145_4_gram64_rightRows.map Grid.ofRows
private theorem box8145_4_gram64_right_eq : splitChild? row8145Orientation.signs box8145_4_gram64_run0 0 0 1 5 (91713778142942) true = box8145_4_gram64_right := by decide +kernel

private def box8145_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram64_left.bind (run row8145Orientation.signs 5 0x65212130321021656152))).map Grid.toRows)
private def box8145_4_gram65_run0 : Option (Grid 12) := box8145_4_gram65_run0Rows.map Grid.ofRows
private theorem box8145_4_gram65_run0_eq : (box8145_4_gram64_left.bind (run row8145Orientation.signs 5 0x65212130321021656152)) = box8145_4_gram65_run0 := by decide +kernel

private theorem box8145_4_gram65_run : box8145_4_gram64_left.bind (run row8145Orientation.signs 5 0x65212130321021656152) = box8145_4_gram65_run0 :=
  box8145_4_gram65_run0_eq

def box8145_4_gram65 : Tree 12 := .close 5 0x65212130321021656152
private theorem box8145_4_gram65_checked : box8145_4_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram64_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram65_run (by decide +kernel)

private def box8145_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram64_right.bind (run row8145Orientation.signs 6 0x526165212130321021546152))).map Grid.toRows)
private def box8145_4_gram66_run0 : Option (Grid 12) := box8145_4_gram66_run0Rows.map Grid.ofRows
private theorem box8145_4_gram66_run0_eq : (box8145_4_gram64_right.bind (run row8145Orientation.signs 6 0x526165212130321021546152)) = box8145_4_gram66_run0 := by decide +kernel

private theorem box8145_4_gram66_run : box8145_4_gram64_right.bind (run row8145Orientation.signs 6 0x526165212130321021546152) = box8145_4_gram66_run0 :=
  box8145_4_gram66_run0_eq

def box8145_4_gram66 : Tree 12 := .close 6 0x526165212130321021546152
private theorem box8145_4_gram66_checked : box8145_4_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram64_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram66_run (by decide +kernel)

def box8145_4_gram64 : Tree 12 := .split 5 0x21303210213032102154 1 5 (91713778142942) box8145_4_gram65 box8145_4_gram66
private theorem box8145_4_gram64_checked : box8145_4_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram64_run box8145_4_gram64_left_eq box8145_4_gram64_right_eq box8145_4_gram65_checked box8145_4_gram66_checked

private def box8145_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram63_right.bind (run row8145Orientation.signs 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452))).map Grid.toRows)
private def box8145_4_gram67_run0 : Option (Grid 12) := box8145_4_gram67_run0Rows.map Grid.ofRows
private theorem box8145_4_gram67_run0_eq : (box8145_4_gram63_right.bind (run row8145Orientation.signs 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452)) = box8145_4_gram67_run0 := by decide +kernel

private theorem box8145_4_gram67_run : box8145_4_gram63_right.bind (run row8145Orientation.signs 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452) = box8145_4_gram67_run0 :=
  box8145_4_gram67_run0_eq

def box8145_4_gram67 : Tree 12 := .close 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452
private theorem box8145_4_gram67_checked : box8145_4_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram67_run (by decide +kernel)

def box8145_4_gram63 : Tree 12 := .split 1 0xa265 4 5 (64837470614226) box8145_4_gram64 box8145_4_gram67
private theorem box8145_4_gram63_checked : box8145_4_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram63_run box8145_4_gram63_left_eq box8145_4_gram63_right_eq box8145_4_gram64_checked box8145_4_gram67_checked

private def box8145_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram62_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_4_gram68_run0 : Option (Grid 12) := box8145_4_gram68_run0Rows.map Grid.ofRows
private theorem box8145_4_gram68_run0_eq : (box8145_4_gram62_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_4_gram68_run0 := by decide +kernel

private theorem box8145_4_gram68_run : box8145_4_gram62_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_4_gram68_run0 :=
  box8145_4_gram68_run0_eq

def box8145_4_gram68 : Tree 12 := .close 1 0xb465
private theorem box8145_4_gram68_checked : box8145_4_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram68_run (by decide +kernel)

def box8145_4_gram62 : Tree 12 := .split 0 0x0 5 6 (158702531986860) box8145_4_gram63 box8145_4_gram68
private theorem box8145_4_gram62_checked : box8145_4_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram61_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram62_run box8145_4_gram62_left_eq box8145_4_gram62_right_eq box8145_4_gram63_checked box8145_4_gram68_checked

private theorem box8145_4_gram69_run : box8145_4_gram61_right.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram61_right :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram61_right

private def box8145_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram61_right 0 0 5 6 (158702531986860) false).map Grid.toRows)
private def box8145_4_gram69_left : Option (Grid 12) := box8145_4_gram69_leftRows.map Grid.ofRows
private theorem box8145_4_gram69_left_eq : splitChild? row8145Orientation.signs box8145_4_gram61_right 0 0 5 6 (158702531986860) false = box8145_4_gram69_left := by decide +kernel

private def box8145_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram61_right 0 0 5 6 (158702531986860) true).map Grid.toRows)
private def box8145_4_gram69_right : Option (Grid 12) := box8145_4_gram69_rightRows.map Grid.ofRows
private theorem box8145_4_gram69_right_eq : splitChild? row8145Orientation.signs box8145_4_gram61_right 0 0 5 6 (158702531986860) true = box8145_4_gram69_right := by decide +kernel

private def box8145_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram69_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_4_gram70_run0 : Option (Grid 12) := box8145_4_gram70_run0Rows.map Grid.ofRows
private theorem box8145_4_gram70_run0_eq : (box8145_4_gram69_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_4_gram70_run0 := by decide +kernel

private theorem box8145_4_gram70_run : box8145_4_gram69_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_4_gram70_run0 :=
  box8145_4_gram70_run0_eq

private def box8145_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram70_run0 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box8145_4_gram70_left : Option (Grid 12) := box8145_4_gram70_leftRows.map Grid.ofRows
private theorem box8145_4_gram70_left_eq : splitChild? row8145Orientation.signs box8145_4_gram70_run0 0 0 4 5 (64837470614226) false = box8145_4_gram70_left := by decide +kernel

private def box8145_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram70_run0 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box8145_4_gram70_right : Option (Grid 12) := box8145_4_gram70_rightRows.map Grid.ofRows
private theorem box8145_4_gram70_right_eq : splitChild? row8145Orientation.signs box8145_4_gram70_run0 0 0 4 5 (64837470614226) true = box8145_4_gram70_right := by decide +kernel

private def box8145_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram70_left.bind (run row8145Orientation.signs 7 0x5042405150415410405251425041))).map Grid.toRows)
private def box8145_4_gram71_run0 : Option (Grid 12) := box8145_4_gram71_run0Rows.map Grid.ofRows
private theorem box8145_4_gram71_run0_eq : (box8145_4_gram70_left.bind (run row8145Orientation.signs 7 0x5042405150415410405251425041)) = box8145_4_gram71_run0 := by decide +kernel

private theorem box8145_4_gram71_run : box8145_4_gram70_left.bind (run row8145Orientation.signs 7 0x5042405150415410405251425041) = box8145_4_gram71_run0 :=
  box8145_4_gram71_run0_eq

def box8145_4_gram71 : Tree 12 := .close 7 0x5042405150415410405251425041
private theorem box8145_4_gram71_checked : box8145_4_gram71.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram71_run (by decide +kernel)

private def box8145_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram70_right.bind (run row8145Orientation.signs 13 0x4210215440525142504154a642a6a254a4b8b465b8648654a452))).map Grid.toRows)
private def box8145_4_gram72_run0 : Option (Grid 12) := box8145_4_gram72_run0Rows.map Grid.ofRows
private theorem box8145_4_gram72_run0_eq : (box8145_4_gram70_right.bind (run row8145Orientation.signs 13 0x4210215440525142504154a642a6a254a4b8b465b8648654a452)) = box8145_4_gram72_run0 := by decide +kernel

private theorem box8145_4_gram72_run : box8145_4_gram70_right.bind (run row8145Orientation.signs 13 0x4210215440525142504154a642a6a254a4b8b465b8648654a452) = box8145_4_gram72_run0 :=
  box8145_4_gram72_run0_eq

def box8145_4_gram72 : Tree 12 := .close 13 0x4210215440525142504154a642a6a254a4b8b465b8648654a452
private theorem box8145_4_gram72_checked : box8145_4_gram72.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram72_run (by decide +kernel)

def box8145_4_gram70 : Tree 12 := .split 1 0xa265 4 5 (64837470614226) box8145_4_gram71 box8145_4_gram72
private theorem box8145_4_gram70_checked : box8145_4_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram70_run box8145_4_gram70_left_eq box8145_4_gram70_right_eq box8145_4_gram71_checked box8145_4_gram72_checked

private def box8145_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram69_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_4_gram73_run0 : Option (Grid 12) := box8145_4_gram73_run0Rows.map Grid.ofRows
private theorem box8145_4_gram73_run0_eq : (box8145_4_gram69_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_4_gram73_run0 := by decide +kernel

private theorem box8145_4_gram73_run : box8145_4_gram69_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_4_gram73_run0 :=
  box8145_4_gram73_run0_eq

def box8145_4_gram73 : Tree 12 := .close 1 0xb465
private theorem box8145_4_gram73_checked : box8145_4_gram73.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram73_run (by decide +kernel)

def box8145_4_gram69 : Tree 12 := .split 0 0x0 5 6 (158702531986860) box8145_4_gram70 box8145_4_gram73
private theorem box8145_4_gram69_checked : box8145_4_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram69_run box8145_4_gram69_left_eq box8145_4_gram69_right_eq box8145_4_gram70_checked box8145_4_gram73_checked

def box8145_4_gram61 : Tree 12 := .split 2 0xb4655062 1 5 (129687539653020) box8145_4_gram62 box8145_4_gram69
private theorem box8145_4_gram61_checked : box8145_4_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram61_run box8145_4_gram61_left_eq box8145_4_gram61_right_eq box8145_4_gram62_checked box8145_4_gram69_checked

def box8145_4_gram31 : Tree 12 := .split 0 0x0 5 6 (111770001300543) box8145_4_gram32 box8145_4_gram61
private theorem box8145_4_gram31_checked : box8145_4_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram31_run box8145_4_gram31_left_eq box8145_4_gram31_right_eq box8145_4_gram32_checked box8145_4_gram61_checked

private def box8145_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram30_right.bind (run row8145Orientation.signs 32 0x21737143438283427432432172302130321021848192213032102184915454928192914292857264854292b882a6a26586a4b2a4a4526542b4a842958254a452))).map Grid.toRows)
private def box8145_4_gram74_run0 : Option (Grid 12) := box8145_4_gram74_run0Rows.map Grid.ofRows
private theorem box8145_4_gram74_run0_eq : (box8145_4_gram30_right.bind (run row8145Orientation.signs 32 0x21737143438283427432432172302130321021848192213032102184915454928192914292857264854292b882a6a26586a4b2a4a4526542b4a842958254a452)) = box8145_4_gram74_run0 := by decide +kernel

private theorem box8145_4_gram74_run : box8145_4_gram30_right.bind (run row8145Orientation.signs 32 0x21737143438283427432432172302130321021848192213032102184915454928192914292857264854292b882a6a26586a4b2a4a4526542b4a842958254a452) = box8145_4_gram74_run0 :=
  box8145_4_gram74_run0_eq

def box8145_4_gram74 : Tree 12 := .close 32 0x21737143438283427432432172302130321021848192213032102184915454928192914292857264854292b882a6a26586a4b2a4a4526542b4a842958254a452
private theorem box8145_4_gram74_checked : box8145_4_gram74.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram74_run (by decide +kernel)

def box8145_4_gram30 : Tree 12 := .split 0 0x0 4 5 (111770001300543) box8145_4_gram31 box8145_4_gram74
theorem box8145_4_gram30_checked : box8145_4_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram30_run box8145_4_gram30_left_eq box8145_4_gram30_right_eq box8145_4_gram31_checked box8145_4_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
