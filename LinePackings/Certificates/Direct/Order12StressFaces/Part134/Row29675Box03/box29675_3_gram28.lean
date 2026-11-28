module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds

/-! # Gram checks for row 29675 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram6_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_3_gram28_run0 : Option (Grid 12) := box29675_3_gram28_run0Rows.map Grid.ofRows
private theorem box29675_3_gram28_run0_eq : (box29675_3_gram6_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_3_gram28_run0 := by decide +kernel

private theorem box29675_3_gram28_run : box29675_3_gram6_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_3_gram28_run0 :=
  box29675_3_gram28_run0_eq

private def box29675_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram28_run0 0 0 1 8 (-63937605559043) false).map Grid.toRows)
private def box29675_3_gram28_left : Option (Grid 12) := box29675_3_gram28_leftRows.map Grid.ofRows
private theorem box29675_3_gram28_left_eq : splitChild? row29675Orientation.signs box29675_3_gram28_run0 0 0 1 8 (-63937605559043) false = box29675_3_gram28_left := by decide +kernel

private def box29675_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram28_run0 0 0 1 8 (-63937605559043) true).map Grid.toRows)
private def box29675_3_gram28_right : Option (Grid 12) := box29675_3_gram28_rightRows.map Grid.ofRows
private theorem box29675_3_gram28_right_eq : splitChild? row29675Orientation.signs box29675_3_gram28_run0 0 0 1 8 (-63937605559043) true = box29675_3_gram28_right := by decide +kernel

private def box29675_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram28_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481))).map Grid.toRows)
private def box29675_3_gram29_run0 : Option (Grid 12) := box29675_3_gram29_run0Rows.map Grid.ofRows
private theorem box29675_3_gram29_run0_eq : (box29675_3_gram28_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481)) = box29675_3_gram29_run0 := by decide +kernel

private theorem box29675_3_gram29_run : box29675_3_gram28_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481) = box29675_3_gram29_run0 :=
  box29675_3_gram29_run0_eq

private def box29675_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram29_run0 0 0 0 8 (159321850168625) false).map Grid.toRows)
private def box29675_3_gram29_left : Option (Grid 12) := box29675_3_gram29_leftRows.map Grid.ofRows
private theorem box29675_3_gram29_left_eq : splitChild? row29675Orientation.signs box29675_3_gram29_run0 0 0 0 8 (159321850168625) false = box29675_3_gram29_left := by decide +kernel

private def box29675_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram29_run0 0 0 0 8 (159321850168625) true).map Grid.toRows)
private def box29675_3_gram29_right : Option (Grid 12) := box29675_3_gram29_rightRows.map Grid.ofRows
private theorem box29675_3_gram29_right_eq : splitChild? row29675Orientation.signs box29675_3_gram29_run0 0 0 0 8 (159321850168625) true = box29675_3_gram29_right := by decide +kernel

private theorem box29675_3_gram30_run : box29675_3_gram29_left.bind (run row29675Orientation.signs 0 0x0) = box29675_3_gram29_left :=
  run_from_zero row29675Orientation.signs 0 box29675_3_gram29_left

private def box29675_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram29_left 0 0 1 8 (-87492275760244) false).map Grid.toRows)
private def box29675_3_gram30_left : Option (Grid 12) := box29675_3_gram30_leftRows.map Grid.ofRows
private theorem box29675_3_gram30_left_eq : splitChild? row29675Orientation.signs box29675_3_gram29_left 0 0 1 8 (-87492275760244) false = box29675_3_gram30_left := by decide +kernel

private def box29675_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram29_left 0 0 1 8 (-87492275760244) true).map Grid.toRows)
private def box29675_3_gram30_right : Option (Grid 12) := box29675_3_gram30_rightRows.map Grid.ofRows
private theorem box29675_3_gram30_right_eq : splitChild? row29675Orientation.signs box29675_3_gram29_left 0 0 1 8 (-87492275760244) true = box29675_3_gram30_right := by decide +kernel

private def box29675_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram30_left.bind (run row29675Orientation.signs 4 0x4350b89190815081))).map Grid.toRows)
private def box29675_3_gram31_run0 : Option (Grid 12) := box29675_3_gram31_run0Rows.map Grid.ofRows
private theorem box29675_3_gram31_run0_eq : (box29675_3_gram30_left.bind (run row29675Orientation.signs 4 0x4350b89190815081)) = box29675_3_gram31_run0 := by decide +kernel

private theorem box29675_3_gram31_run : box29675_3_gram30_left.bind (run row29675Orientation.signs 4 0x4350b89190815081) = box29675_3_gram31_run0 :=
  box29675_3_gram31_run0_eq

private def box29675_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram31_run0 0 0 0 8 (136112151178274) false).map Grid.toRows)
private def box29675_3_gram31_left : Option (Grid 12) := box29675_3_gram31_leftRows.map Grid.ofRows
private theorem box29675_3_gram31_left_eq : splitChild? row29675Orientation.signs box29675_3_gram31_run0 0 0 0 8 (136112151178274) false = box29675_3_gram31_left := by decide +kernel

private def box29675_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram31_run0 0 0 0 8 (136112151178274) true).map Grid.toRows)
private def box29675_3_gram31_right : Option (Grid 12) := box29675_3_gram31_rightRows.map Grid.ofRows
private theorem box29675_3_gram31_right_eq : splitChild? row29675Orientation.signs box29675_3_gram31_run0 0 0 0 8 (136112151178274) true = box29675_3_gram31_right := by decide +kernel

private def box29675_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram31_left.bind (run row29675Orientation.signs 3 0x608232808310))).map Grid.toRows)
private def box29675_3_gram32_run0 : Option (Grid 12) := box29675_3_gram32_run0Rows.map Grid.ofRows
private theorem box29675_3_gram32_run0_eq : (box29675_3_gram31_left.bind (run row29675Orientation.signs 3 0x608232808310)) = box29675_3_gram32_run0 := by decide +kernel

private theorem box29675_3_gram32_run : box29675_3_gram31_left.bind (run row29675Orientation.signs 3 0x608232808310) = box29675_3_gram32_run0 :=
  box29675_3_gram32_run0_eq

private def box29675_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram32_run0 0 0 1 8 (-99269610860844) false).map Grid.toRows)
private def box29675_3_gram32_left : Option (Grid 12) := box29675_3_gram32_leftRows.map Grid.ofRows
private theorem box29675_3_gram32_left_eq : splitChild? row29675Orientation.signs box29675_3_gram32_run0 0 0 1 8 (-99269610860844) false = box29675_3_gram32_left := by decide +kernel

private def box29675_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram32_run0 0 0 1 8 (-99269610860844) true).map Grid.toRows)
private def box29675_3_gram32_right : Option (Grid 12) := box29675_3_gram32_rightRows.map Grid.ofRows
private theorem box29675_3_gram32_right_eq : splitChild? row29675Orientation.signs box29675_3_gram32_run0 0 0 1 8 (-99269610860844) true = box29675_3_gram32_right := by decide +kernel

private def box29675_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram32_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_3_gram33_run0 : Option (Grid 12) := box29675_3_gram33_run0Rows.map Grid.ofRows
private theorem box29675_3_gram33_run0_eq : (box29675_3_gram32_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_3_gram33_run0 := by decide +kernel

private theorem box29675_3_gram33_run : box29675_3_gram32_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_3_gram33_run0 :=
  box29675_3_gram33_run0_eq

def box29675_3_gram33 : Tree 12 := .close 1 0x8210
private theorem box29675_3_gram33_checked : box29675_3_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram33_run (by decide +kernel)

private def box29675_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram32_right.bind (run row29675Orientation.signs 14 0xba40a54075405031a470b094528353414031b4857584548143815081))).map Grid.toRows)
private def box29675_3_gram34_run0 : Option (Grid 12) := box29675_3_gram34_run0Rows.map Grid.ofRows
private theorem box29675_3_gram34_run0_eq : (box29675_3_gram32_right.bind (run row29675Orientation.signs 14 0xba40a54075405031a470b094528353414031b4857584548143815081)) = box29675_3_gram34_run0 := by decide +kernel

private theorem box29675_3_gram34_run : box29675_3_gram32_right.bind (run row29675Orientation.signs 14 0xba40a54075405031a470b094528353414031b4857584548143815081) = box29675_3_gram34_run0 :=
  box29675_3_gram34_run0_eq

private def box29675_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram34_run0 0 0 0 8 (124745112374639) false).map Grid.toRows)
private def box29675_3_gram34_left : Option (Grid 12) := box29675_3_gram34_leftRows.map Grid.ofRows
private theorem box29675_3_gram34_left_eq : splitChild? row29675Orientation.signs box29675_3_gram34_run0 0 0 0 8 (124745112374639) false = box29675_3_gram34_left := by decide +kernel

private def box29675_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram34_run0 0 0 0 8 (124745112374639) true).map Grid.toRows)
private def box29675_3_gram34_right : Option (Grid 12) := box29675_3_gram34_rightRows.map Grid.ofRows
private theorem box29675_3_gram34_right_eq : splitChild? row29675Orientation.signs box29675_3_gram34_run0 0 0 0 8 (124745112374639) true = box29675_3_gram34_right := by decide +kernel

private def box29675_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram34_left.bind (run row29675Orientation.signs 27 0xb45242b0b4a04280b25050a7a5b6b0756572b0527681423175a06187a5b6b7a671845283618321836572653276803280618087408310))).map Grid.toRows)
private def box29675_3_gram35_run0 : Option (Grid 12) := box29675_3_gram35_run0Rows.map Grid.ofRows
private theorem box29675_3_gram35_run0_eq : (box29675_3_gram34_left.bind (run row29675Orientation.signs 27 0xb45242b0b4a04280b25050a7a5b6b0756572b0527681423175a06187a5b6b7a671845283618321836572653276803280618087408310)) = box29675_3_gram35_run0 := by decide +kernel

private theorem box29675_3_gram35_run : box29675_3_gram34_left.bind (run row29675Orientation.signs 27 0xb45242b0b4a04280b25050a7a5b6b0756572b0527681423175a06187a5b6b7a671845283618321836572653276803280618087408310) = box29675_3_gram35_run0 :=
  box29675_3_gram35_run0_eq

def box29675_3_gram35 : Tree 12 := .close 27 0xb45242b0b4a04280b25050a7a5b6b0756572b0527681423175a06187a5b6b7a671845283618321836572653276803280618087408310
private theorem box29675_3_gram35_checked : box29675_3_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram35_run (by decide +kernel)

private def box29675_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram34_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_3_gram36_run0 : Option (Grid 12) := box29675_3_gram36_run0Rows.map Grid.ofRows
private theorem box29675_3_gram36_run0_eq : (box29675_3_gram34_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_3_gram36_run0 := by decide +kernel

private theorem box29675_3_gram36_run : box29675_3_gram34_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_3_gram36_run0 :=
  box29675_3_gram36_run0_eq

def box29675_3_gram36 : Tree 12 := .close 1 0x8210
private theorem box29675_3_gram36_checked : box29675_3_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram36_run (by decide +kernel)

def box29675_3_gram34 : Tree 12 := .split 14 0xba40a54075405031a470b094528353414031b4857584548143815081 0 8 (124745112374639) box29675_3_gram35 box29675_3_gram36
private theorem box29675_3_gram34_checked : box29675_3_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram34_run box29675_3_gram34_left_eq box29675_3_gram34_right_eq box29675_3_gram35_checked box29675_3_gram36_checked

def box29675_3_gram32 : Tree 12 := .split 3 0x608232808310 1 8 (-99269610860844) box29675_3_gram33 box29675_3_gram34
private theorem box29675_3_gram32_checked : box29675_3_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram32_run box29675_3_gram32_left_eq box29675_3_gram32_right_eq box29675_3_gram33_checked box29675_3_gram34_checked

private def box29675_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram31_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_3_gram37_run0 : Option (Grid 12) := box29675_3_gram37_run0Rows.map Grid.ofRows
private theorem box29675_3_gram37_run0_eq : (box29675_3_gram31_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_3_gram37_run0 := by decide +kernel

private theorem box29675_3_gram37_run : box29675_3_gram31_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_3_gram37_run0 :=
  box29675_3_gram37_run0_eq

def box29675_3_gram37 : Tree 12 := .close 1 0x8210
private theorem box29675_3_gram37_checked : box29675_3_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram37_run (by decide +kernel)

def box29675_3_gram31 : Tree 12 := .split 4 0x4350b89190815081 0 8 (136112151178274) box29675_3_gram32 box29675_3_gram37
private theorem box29675_3_gram31_checked : box29675_3_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram31_run box29675_3_gram31_left_eq box29675_3_gram31_right_eq box29675_3_gram32_checked box29675_3_gram37_checked

private def box29675_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram30_right.bind (run row29675Orientation.signs 4 0x9541b48554814381))).map Grid.toRows)
private def box29675_3_gram38_run0 : Option (Grid 12) := box29675_3_gram38_run0Rows.map Grid.ofRows
private theorem box29675_3_gram38_run0_eq : (box29675_3_gram30_right.bind (run row29675Orientation.signs 4 0x9541b48554814381)) = box29675_3_gram38_run0 := by decide +kernel

private theorem box29675_3_gram38_run : box29675_3_gram30_right.bind (run row29675Orientation.signs 4 0x9541b48554814381) = box29675_3_gram38_run0 :=
  box29675_3_gram38_run0_eq

private def box29675_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram38_run0 0 0 0 8 (136349961869815) false).map Grid.toRows)
private def box29675_3_gram38_left : Option (Grid 12) := box29675_3_gram38_leftRows.map Grid.ofRows
private theorem box29675_3_gram38_left_eq : splitChild? row29675Orientation.signs box29675_3_gram38_run0 0 0 0 8 (136349961869815) false = box29675_3_gram38_left := by decide +kernel

private def box29675_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram38_run0 0 0 0 8 (136349961869815) true).map Grid.toRows)
private def box29675_3_gram38_right : Option (Grid 12) := box29675_3_gram38_rightRows.map Grid.ofRows
private theorem box29675_3_gram38_right_eq : splitChild? row29675Orientation.signs box29675_3_gram38_run0 0 0 0 8 (136349961869815) true = box29675_3_gram38_right := by decide +kernel

private def box29675_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram38_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_3_gram39_run0 : Option (Grid 12) := box29675_3_gram39_run0Rows.map Grid.ofRows
private theorem box29675_3_gram39_run0_eq : (box29675_3_gram38_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_3_gram39_run0 := by decide +kernel

private theorem box29675_3_gram39_run : box29675_3_gram38_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_3_gram39_run0 :=
  box29675_3_gram39_run0_eq

private def box29675_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram39_run0 0 0 1 8 (-75714940659644) false).map Grid.toRows)
private def box29675_3_gram39_left : Option (Grid 12) := box29675_3_gram39_leftRows.map Grid.ofRows
private theorem box29675_3_gram39_left_eq : splitChild? row29675Orientation.signs box29675_3_gram39_run0 0 0 1 8 (-75714940659644) false = box29675_3_gram39_left := by decide +kernel

private def box29675_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram39_run0 0 0 1 8 (-75714940659644) true).map Grid.toRows)
private def box29675_3_gram39_right : Option (Grid 12) := box29675_3_gram39_rightRows.map Grid.ofRows
private theorem box29675_3_gram39_right_eq : splitChild? row29675Orientation.signs box29675_3_gram39_run0 0 0 1 8 (-75714940659644) true = box29675_3_gram39_right := by decide +kernel

private def box29675_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram39_left.bind (run row29675Orientation.signs 6 0x4350b185b891548190815081))).map Grid.toRows)
private def box29675_3_gram40_run0 : Option (Grid 12) := box29675_3_gram40_run0Rows.map Grid.ofRows
private theorem box29675_3_gram40_run0_eq : (box29675_3_gram39_left.bind (run row29675Orientation.signs 6 0x4350b185b891548190815081)) = box29675_3_gram40_run0 := by decide +kernel

private theorem box29675_3_gram40_run : box29675_3_gram39_left.bind (run row29675Orientation.signs 6 0x4350b185b891548190815081) = box29675_3_gram40_run0 :=
  box29675_3_gram40_run0_eq

private def box29675_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram40_run0 0 0 0 8 (124864017720410) false).map Grid.toRows)
private def box29675_3_gram40_left : Option (Grid 12) := box29675_3_gram40_leftRows.map Grid.ofRows
private theorem box29675_3_gram40_left_eq : splitChild? row29675Orientation.signs box29675_3_gram40_run0 0 0 0 8 (124864017720410) false = box29675_3_gram40_left := by decide +kernel

private def box29675_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram40_run0 0 0 0 8 (124864017720410) true).map Grid.toRows)
private def box29675_3_gram40_right : Option (Grid 12) := box29675_3_gram40_rightRows.map Grid.ofRows
private theorem box29675_3_gram40_right_eq : splitChild? row29675Orientation.signs box29675_3_gram40_run0 0 0 0 8 (124864017720410) true = box29675_3_gram40_right := by decide +kernel

private def box29675_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram40_left.bind (run row29675Orientation.signs 6 0x618360826532328021808310))).map Grid.toRows)
private def box29675_3_gram41_run0 : Option (Grid 12) := box29675_3_gram41_run0Rows.map Grid.ofRows
private theorem box29675_3_gram41_run0_eq : (box29675_3_gram40_left.bind (run row29675Orientation.signs 6 0x618360826532328021808310)) = box29675_3_gram41_run0 := by decide +kernel

private theorem box29675_3_gram41_run : box29675_3_gram40_left.bind (run row29675Orientation.signs 6 0x618360826532328021808310) = box29675_3_gram41_run0 :=
  box29675_3_gram41_run0_eq

private def box29675_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram41_run0 0 0 1 8 (-81603608209944) false).map Grid.toRows)
private def box29675_3_gram41_left : Option (Grid 12) := box29675_3_gram41_leftRows.map Grid.ofRows
private theorem box29675_3_gram41_left_eq : splitChild? row29675Orientation.signs box29675_3_gram41_run0 0 0 1 8 (-81603608209944) false = box29675_3_gram41_left := by decide +kernel

private def box29675_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram41_run0 0 0 1 8 (-81603608209944) true).map Grid.toRows)
private def box29675_3_gram41_right : Option (Grid 12) := box29675_3_gram41_rightRows.map Grid.ofRows
private theorem box29675_3_gram41_right_eq : splitChild? row29675Orientation.signs box29675_3_gram41_run0 0 0 1 8 (-81603608209944) true = box29675_3_gram41_right := by decide +kernel

private def box29675_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram41_left.bind (run row29675Orientation.signs 32 0x905195b797a37352b7819781b87175a07540a5b6b7a6718497a36572503176807350ba40a940874053414031a5407540b895b485b185b0947584b89195815481438150818310))).map Grid.toRows)
private def box29675_3_gram42_run0 : Option (Grid 12) := box29675_3_gram42_run0Rows.map Grid.ofRows
private theorem box29675_3_gram42_run0_eq : (box29675_3_gram41_left.bind (run row29675Orientation.signs 32 0x905195b797a37352b7819781b87175a07540a5b6b7a6718497a36572503176807350ba40a940874053414031a5407540b895b485b185b0947584b89195815481438150818310)) = box29675_3_gram42_run0 := by decide +kernel

private def box29675_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram42_run0.bind (run row29675Orientation.signs 3 0x905195b797a3))).map Grid.toRows)
private def box29675_3_gram42_run32 : Option (Grid 12) := box29675_3_gram42_run32Rows.map Grid.ofRows
private theorem box29675_3_gram42_run32_eq : (box29675_3_gram42_run0.bind (run row29675Orientation.signs 3 0x905195b797a3)) = box29675_3_gram42_run32 := by decide +kernel

private theorem box29675_3_gram42_run : box29675_3_gram41_left.bind (run row29675Orientation.signs 35 0x905195b797a37352b7819781b87175a07540a5b6b7a6718497a36572503176807350ba40a940874053414031a5407540b895b485b185b0947584b89195815481438150818310) = box29675_3_gram42_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x905195b797a37352b7819781b87175a07540a5b6b7a6718497a36572503176807350ba40a940874053414031a5407540b895b485b185b0947584b89195815481438150818310 box29675_3_gram42_run0_eq (box29675_3_gram42_run32_eq)

def box29675_3_gram42 : Tree 12 := .close 35 0x905195b797a37352b7819781b87175a07540a5b6b7a6718497a36572503176807350ba40a940874053414031a5407540b895b485b185b0947584b89195815481438150818310
private theorem box29675_3_gram42_checked : box29675_3_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram42_run (by decide +kernel)

private def box29675_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram41_right.bind (run row29675Orientation.signs 32 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572a15275a0a450ba40a540a5b66572b78175a0a5b6b7a6b0947184b75465727680a470ba4087407540b485a25353414031a540b895b09475849581548143815081))).map Grid.toRows)
private def box29675_3_gram43_run0 : Option (Grid 12) := box29675_3_gram43_run0Rows.map Grid.ofRows
private theorem box29675_3_gram43_run0_eq : (box29675_3_gram41_right.bind (run row29675Orientation.signs 32 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572a15275a0a450ba40a540a5b66572b78175a0a5b6b7a6b0947184b75465727680a470ba4087407540b485a25353414031a540b895b09475849581548143815081)) = box29675_3_gram43_run0 := by decide +kernel

private def box29675_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram43_run0.bind (run row29675Orientation.signs 23 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572))).map Grid.toRows)
private def box29675_3_gram43_run32 : Option (Grid 12) := box29675_3_gram43_run32Rows.map Grid.ofRows
private theorem box29675_3_gram43_run32_eq : (box29675_3_gram43_run0.bind (run row29675Orientation.signs 23 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572)) = box29675_3_gram43_run32 := by decide +kernel

private theorem box29675_3_gram43_run : box29675_3_gram41_right.bind (run row29675Orientation.signs 55 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572a15275a0a450ba40a540a5b66572b78175a0a5b6b7a6b0947184b75465727680a470ba4087407540b485a25353414031a540b895b09475849581548143815081) = box29675_3_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 23 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572a15275a0a450ba40a540a5b66572b78175a0a5b6b7a6b0947184b75465727680a470ba4087407540b485a25353414031a540b895b09475849581548143815081 box29675_3_gram43_run0_eq (box29675_3_gram43_run32_eq)

def box29675_3_gram43 : Tree 12 := .close 55 0x21b6b2a6b2a5a275b175618475a3a25364a27352b152615221a04280a450425065a764a7a5b652b6b2a5a2756572a15275a0a450ba40a540a5b66572b78175a0a5b6b7a6b0947184b75465727680a470ba4087407540b485a25353414031a540b895b09475849581548143815081
private theorem box29675_3_gram43_checked : box29675_3_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram43_run (by decide +kernel)

def box29675_3_gram41 : Tree 12 := .split 6 0x618360826532328021808310 1 8 (-81603608209944) box29675_3_gram42 box29675_3_gram43
private theorem box29675_3_gram41_checked : box29675_3_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram41_run box29675_3_gram41_left_eq box29675_3_gram41_right_eq box29675_3_gram42_checked box29675_3_gram43_checked

private def box29675_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram40_right.bind (run row29675Orientation.signs 32 0xa183a841b7a0ba408740a540b7a6a18387537632a841a4707350a150ba40a5407540b485b09452835341403175847184a89361837082438190815081328087408310))).map Grid.toRows)
private def box29675_3_gram44_run0 : Option (Grid 12) := box29675_3_gram44_run0Rows.map Grid.ofRows
private theorem box29675_3_gram44_run0_eq : (box29675_3_gram40_right.bind (run row29675Orientation.signs 32 0xa183a841b7a0ba408740a540b7a6a18387537632a841a4707350a150ba40a5407540b485b09452835341403175847184a89361837082438190815081328087408310)) = box29675_3_gram44_run0 := by decide +kernel

private def box29675_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram44_run0.bind (run row29675Orientation.signs 1 0xa183))).map Grid.toRows)
private def box29675_3_gram44_run32 : Option (Grid 12) := box29675_3_gram44_run32Rows.map Grid.ofRows
private theorem box29675_3_gram44_run32_eq : (box29675_3_gram44_run0.bind (run row29675Orientation.signs 1 0xa183)) = box29675_3_gram44_run32 := by decide +kernel

private theorem box29675_3_gram44_run : box29675_3_gram40_right.bind (run row29675Orientation.signs 33 0xa183a841b7a0ba408740a540b7a6a18387537632a841a4707350a150ba40a5407540b485b09452835341403175847184a89361837082438190815081328087408310) = box29675_3_gram44_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0xa183a841b7a0ba408740a540b7a6a18387537632a841a4707350a150ba40a5407540b485b09452835341403175847184a89361837082438190815081328087408310 box29675_3_gram44_run0_eq (box29675_3_gram44_run32_eq)

private def box29675_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram44_run32 0 0 1 8 (-81603608209944) false).map Grid.toRows)
private def box29675_3_gram44_left : Option (Grid 12) := box29675_3_gram44_leftRows.map Grid.ofRows
private theorem box29675_3_gram44_left_eq : splitChild? row29675Orientation.signs box29675_3_gram44_run32 0 0 1 8 (-81603608209944) false = box29675_3_gram44_left := by decide +kernel

private def box29675_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram44_run32 0 0 1 8 (-81603608209944) true).map Grid.toRows)
private def box29675_3_gram44_right : Option (Grid 12) := box29675_3_gram44_rightRows.map Grid.ofRows
private theorem box29675_3_gram44_right_eq : splitChild? row29675Orientation.signs box29675_3_gram44_run32 0 0 1 8 (-81603608209944) true = box29675_3_gram44_right := by decide +kernel

private def box29675_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram44_left.bind (run row29675Orientation.signs 15 0xa0b5b075b094a0839083b05250814081a841a521a280a1802180a8108310))).map Grid.toRows)
private def box29675_3_gram45_run0 : Option (Grid 12) := box29675_3_gram45_run0Rows.map Grid.ofRows
private theorem box29675_3_gram45_run0_eq : (box29675_3_gram44_left.bind (run row29675Orientation.signs 15 0xa0b5b075b094a0839083b05250814081a841a521a280a1802180a8108310)) = box29675_3_gram45_run0 := by decide +kernel

private theorem box29675_3_gram45_run : box29675_3_gram44_left.bind (run row29675Orientation.signs 15 0xa0b5b075b094a0839083b05250814081a841a521a280a1802180a8108310) = box29675_3_gram45_run0 :=
  box29675_3_gram45_run0_eq

def box29675_3_gram45 : Tree 12 := .close 15 0xa0b5b075b094a0839083b05250814081a841a521a280a1802180a8108310
private theorem box29675_3_gram45_checked : box29675_3_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram45_run (by decide +kernel)

private def box29675_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram44_right.bind (run row29675Orientation.signs 31 0xb0a4b0747082b470a470b750b450a4508740a5b6b7a6b0946572b78176814031b4a075406187b7a6b895b485b09476819581948154814381508171a06180))).map Grid.toRows)
private def box29675_3_gram46_run0 : Option (Grid 12) := box29675_3_gram46_run0Rows.map Grid.ofRows
private theorem box29675_3_gram46_run0_eq : (box29675_3_gram44_right.bind (run row29675Orientation.signs 31 0xb0a4b0747082b470a470b750b450a4508740a5b6b7a6b0946572b78176814031b4a075406187b7a6b895b485b09476819581948154814381508171a06180)) = box29675_3_gram46_run0 := by decide +kernel

private theorem box29675_3_gram46_run : box29675_3_gram44_right.bind (run row29675Orientation.signs 31 0xb0a4b0747082b470a470b750b450a4508740a5b6b7a6b0946572b78176814031b4a075406187b7a6b895b485b09476819581948154814381508171a06180) = box29675_3_gram46_run0 :=
  box29675_3_gram46_run0_eq

def box29675_3_gram46 : Tree 12 := .close 31 0xb0a4b0747082b470a470b750b450a4508740a5b6b7a6b0946572b78176814031b4a075406187b7a6b895b485b09476819581948154814381508171a06180
private theorem box29675_3_gram46_checked : box29675_3_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram46_run (by decide +kernel)

def box29675_3_gram44 : Tree 12 := .split 33 0xa183a841b7a0ba408740a540b7a6a18387537632a841a4707350a150ba40a5407540b485b09452835341403175847184a89361837082438190815081328087408310 1 8 (-81603608209944) box29675_3_gram45 box29675_3_gram46
private theorem box29675_3_gram44_checked : box29675_3_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram44_run box29675_3_gram44_left_eq box29675_3_gram44_right_eq box29675_3_gram45_checked box29675_3_gram46_checked

def box29675_3_gram40 : Tree 12 := .split 6 0x4350b185b891548190815081 0 8 (124864017720410) box29675_3_gram41 box29675_3_gram44
private theorem box29675_3_gram40_checked : box29675_3_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram40_run box29675_3_gram40_left_eq box29675_3_gram40_right_eq box29675_3_gram41_checked box29675_3_gram44_checked

private def box29675_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram39_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081))).map Grid.toRows)
private def box29675_3_gram47_run0 : Option (Grid 12) := box29675_3_gram47_run0Rows.map Grid.ofRows
private theorem box29675_3_gram47_run0_eq : (box29675_3_gram39_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081)) = box29675_3_gram47_run0 := by decide +kernel

private theorem box29675_3_gram47_run : box29675_3_gram39_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081) = box29675_3_gram47_run0 :=
  box29675_3_gram47_run0_eq

private def box29675_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram47_run0 0 0 0 8 (124864017720410) false).map Grid.toRows)
private def box29675_3_gram47_left : Option (Grid 12) := box29675_3_gram47_leftRows.map Grid.ofRows
private theorem box29675_3_gram47_left_eq : splitChild? row29675Orientation.signs box29675_3_gram47_run0 0 0 0 8 (124864017720410) false = box29675_3_gram47_left := by decide +kernel

private def box29675_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram47_run0 0 0 0 8 (124864017720410) true).map Grid.toRows)
private def box29675_3_gram47_right : Option (Grid 12) := box29675_3_gram47_rightRows.map Grid.ofRows
private theorem box29675_3_gram47_right_eq : splitChild? row29675Orientation.signs box29675_3_gram47_run0 0 0 0 8 (124864017720410) true = box29675_3_gram47_right := by decide +kernel

private def box29675_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram47_left.bind (run row29675Orientation.signs 22 0xb7a67680ba40a940a84060a890a4718487a0a470a8408740a893a8534031a9402130b0949083438132808310))).map Grid.toRows)
private def box29675_3_gram48_run0 : Option (Grid 12) := box29675_3_gram48_run0Rows.map Grid.ofRows
private theorem box29675_3_gram48_run0_eq : (box29675_3_gram47_left.bind (run row29675Orientation.signs 22 0xb7a67680ba40a940a84060a890a4718487a0a470a8408740a893a8534031a9402130b0949083438132808310)) = box29675_3_gram48_run0 := by decide +kernel

private theorem box29675_3_gram48_run : box29675_3_gram47_left.bind (run row29675Orientation.signs 22 0xb7a67680ba40a940a84060a890a4718487a0a470a8408740a893a8534031a9402130b0949083438132808310) = box29675_3_gram48_run0 :=
  box29675_3_gram48_run0_eq

private def box29675_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram48_run0 0 0 1 8 (-69826273109344) false).map Grid.toRows)
private def box29675_3_gram48_left : Option (Grid 12) := box29675_3_gram48_leftRows.map Grid.ofRows
private theorem box29675_3_gram48_left_eq : splitChild? row29675Orientation.signs box29675_3_gram48_run0 0 0 1 8 (-69826273109344) false = box29675_3_gram48_left := by decide +kernel

private def box29675_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram48_run0 0 0 1 8 (-69826273109344) true).map Grid.toRows)
private def box29675_3_gram48_right : Option (Grid 12) := box29675_3_gram48_rightRows.map Grid.ofRows
private theorem box29675_3_gram48_right_eq : splitChild? row29675Orientation.signs box29675_3_gram48_run0 0 0 1 8 (-69826273109344) true = box29675_3_gram48_right := by decide +kernel

private def box29675_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram48_left.bind (run row29675Orientation.signs 30 0x70b5b075b0a4b09475847082b781b7a087a0a470b450ba408740b895b485b18590a4b0945084a893a0939083b8919581948154819081508140818310))).map Grid.toRows)
private def box29675_3_gram49_run0 : Option (Grid 12) := box29675_3_gram49_run0Rows.map Grid.ofRows
private theorem box29675_3_gram49_run0_eq : (box29675_3_gram48_left.bind (run row29675Orientation.signs 30 0x70b5b075b0a4b09475847082b781b7a087a0a470b450ba408740b895b485b18590a4b0945084a893a0939083b8919581948154819081508140818310)) = box29675_3_gram49_run0 := by decide +kernel

private theorem box29675_3_gram49_run : box29675_3_gram48_left.bind (run row29675Orientation.signs 30 0x70b5b075b0a4b09475847082b781b7a087a0a470b450ba408740b895b485b18590a4b0945084a893a0939083b8919581948154819081508140818310) = box29675_3_gram49_run0 :=
  box29675_3_gram49_run0_eq

def box29675_3_gram49 : Tree 12 := .close 30 0x70b5b075b0a4b09475847082b781b7a087a0a470b450ba408740b895b485b18590a4b0945084a893a0939083b8919581948154819081508140818310
private theorem box29675_3_gram49_checked : box29675_3_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram49_run (by decide +kernel)

private def box29675_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram48_right.bind (run row29675Orientation.signs 12 0x8074708287a070a8a094a893908370824081872121808310))).map Grid.toRows)
private def box29675_3_gram50_run0 : Option (Grid 12) := box29675_3_gram50_run0Rows.map Grid.ofRows
private theorem box29675_3_gram50_run0_eq : (box29675_3_gram48_right.bind (run row29675Orientation.signs 12 0x8074708287a070a8a094a893908370824081872121808310)) = box29675_3_gram50_run0 := by decide +kernel

private theorem box29675_3_gram50_run : box29675_3_gram48_right.bind (run row29675Orientation.signs 12 0x8074708287a070a8a094a893908370824081872121808310) = box29675_3_gram50_run0 :=
  box29675_3_gram50_run0_eq

def box29675_3_gram50 : Tree 12 := .close 12 0x8074708287a070a8a094a893908370824081872121808310
private theorem box29675_3_gram50_checked : box29675_3_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram50_run (by decide +kernel)

def box29675_3_gram48 : Tree 12 := .split 22 0xb7a67680ba40a940a84060a890a4718487a0a470a8408740a893a8534031a9402130b0949083438132808310 1 8 (-69826273109344) box29675_3_gram49 box29675_3_gram50
private theorem box29675_3_gram48_checked : box29675_3_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram48_run box29675_3_gram48_left_eq box29675_3_gram48_right_eq box29675_3_gram49_checked box29675_3_gram50_checked

private def box29675_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram47_right.bind (run row29675Orientation.signs 2 0x70828740))).map Grid.toRows)
private def box29675_3_gram51_run0 : Option (Grid 12) := box29675_3_gram51_run0Rows.map Grid.ofRows
private theorem box29675_3_gram51_run0_eq : (box29675_3_gram47_right.bind (run row29675Orientation.signs 2 0x70828740)) = box29675_3_gram51_run0 := by decide +kernel

private theorem box29675_3_gram51_run : box29675_3_gram47_right.bind (run row29675Orientation.signs 2 0x70828740) = box29675_3_gram51_run0 :=
  box29675_3_gram51_run0_eq

private def box29675_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram51_run0 0 0 1 8 (-69826273109344) false).map Grid.toRows)
private def box29675_3_gram51_left : Option (Grid 12) := box29675_3_gram51_leftRows.map Grid.ofRows
private theorem box29675_3_gram51_left_eq : splitChild? row29675Orientation.signs box29675_3_gram51_run0 0 0 1 8 (-69826273109344) false = box29675_3_gram51_left := by decide +kernel

private def box29675_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram51_run0 0 0 1 8 (-69826273109344) true).map Grid.toRows)
private def box29675_3_gram51_right : Option (Grid 12) := box29675_3_gram51_rightRows.map Grid.ofRows
private theorem box29675_3_gram51_right_eq : splitChild? row29675Orientation.signs box29675_3_gram51_run0 0 0 1 8 (-69826273109344) true = box29675_3_gram51_right := by decide +kernel

private def box29675_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram51_left.bind (run row29675Orientation.signs 18 0xa253ba40a540b094a4707540b48553414031b895b8919581948154814381908150818310))).map Grid.toRows)
private def box29675_3_gram52_run0 : Option (Grid 12) := box29675_3_gram52_run0Rows.map Grid.ofRows
private theorem box29675_3_gram52_run0_eq : (box29675_3_gram51_left.bind (run row29675Orientation.signs 18 0xa253ba40a540b094a4707540b48553414031b895b8919581948154814381908150818310)) = box29675_3_gram52_run0 := by decide +kernel

private theorem box29675_3_gram52_run : box29675_3_gram51_left.bind (run row29675Orientation.signs 18 0xa253ba40a540b094a4707540b48553414031b895b8919581948154814381908150818310) = box29675_3_gram52_run0 :=
  box29675_3_gram52_run0_eq

private def box29675_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram52_run0 0 0 0 8 (130606989795112) false).map Grid.toRows)
private def box29675_3_gram52_left : Option (Grid 12) := box29675_3_gram52_leftRows.map Grid.ofRows
private theorem box29675_3_gram52_left_eq : splitChild? row29675Orientation.signs box29675_3_gram52_run0 0 0 0 8 (130606989795112) false = box29675_3_gram52_left := by decide +kernel

private def box29675_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram52_run0 0 0 0 8 (130606989795112) true).map Grid.toRows)
private def box29675_3_gram52_right : Option (Grid 12) := box29675_3_gram52_rightRows.map Grid.ofRows
private theorem box29675_3_gram52_right_eq : splitChild? row29675Orientation.signs box29675_3_gram52_run0 0 0 0 8 (130606989795112) true = box29675_3_gram52_right := by decide +kernel

private def box29675_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram52_left.bind (run row29675Orientation.signs 27 0x75a353a2735275a0a2503250754050a7a5b652b673a5b2a5a27565725341403175a07680a5b660826572653243817680328087408310))).map Grid.toRows)
private def box29675_3_gram53_run0 : Option (Grid 12) := box29675_3_gram53_run0Rows.map Grid.ofRows
private theorem box29675_3_gram53_run0_eq : (box29675_3_gram52_left.bind (run row29675Orientation.signs 27 0x75a353a2735275a0a2503250754050a7a5b652b673a5b2a5a27565725341403175a07680a5b660826572653243817680328087408310)) = box29675_3_gram53_run0 := by decide +kernel

private theorem box29675_3_gram53_run : box29675_3_gram52_left.bind (run row29675Orientation.signs 27 0x75a353a2735275a0a2503250754050a7a5b652b673a5b2a5a27565725341403175a07680a5b660826572653243817680328087408310) = box29675_3_gram53_run0 :=
  box29675_3_gram53_run0_eq

def box29675_3_gram53 : Tree 12 := .close 27 0x75a353a2735275a0a2503250754050a7a5b652b673a5b2a5a27565725341403175a07680a5b660826572653243817680328087408310
private theorem box29675_3_gram53_checked : box29675_3_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram53_run (by decide +kernel)

private def box29675_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram52_right.bind (run row29675Orientation.signs 21 0x70547082875175a050a7a5b6657276818740754061877184528361837082653250813280618087408310))).map Grid.toRows)
private def box29675_3_gram54_run0 : Option (Grid 12) := box29675_3_gram54_run0Rows.map Grid.ofRows
private theorem box29675_3_gram54_run0_eq : (box29675_3_gram52_right.bind (run row29675Orientation.signs 21 0x70547082875175a050a7a5b6657276818740754061877184528361837082653250813280618087408310)) = box29675_3_gram54_run0 := by decide +kernel

private theorem box29675_3_gram54_run : box29675_3_gram52_right.bind (run row29675Orientation.signs 21 0x70547082875175a050a7a5b6657276818740754061877184528361837082653250813280618087408310) = box29675_3_gram54_run0 :=
  box29675_3_gram54_run0_eq

def box29675_3_gram54 : Tree 12 := .close 21 0x70547082875175a050a7a5b6657276818740754061877184528361837082653250813280618087408310
private theorem box29675_3_gram54_checked : box29675_3_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram54_run (by decide +kernel)

def box29675_3_gram52 : Tree 12 := .split 18 0xa253ba40a540b094a4707540b48553414031b895b8919581948154814381908150818310 0 8 (130606989795112) box29675_3_gram53 box29675_3_gram54
private theorem box29675_3_gram52_checked : box29675_3_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram52_run box29675_3_gram52_left_eq box29675_3_gram52_right_eq box29675_3_gram53_checked box29675_3_gram54_checked

private def box29675_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram51_right.bind (run row29675Orientation.signs 11 0xa8414031a4704350a150534140314350548143815081))).map Grid.toRows)
private def box29675_3_gram55_run0 : Option (Grid 12) := box29675_3_gram55_run0Rows.map Grid.ofRows
private theorem box29675_3_gram55_run0_eq : (box29675_3_gram51_right.bind (run row29675Orientation.signs 11 0xa8414031a4704350a150534140314350548143815081)) = box29675_3_gram55_run0 := by decide +kernel

private theorem box29675_3_gram55_run : box29675_3_gram51_right.bind (run row29675Orientation.signs 11 0xa8414031a4704350a150534140314350548143815081) = box29675_3_gram55_run0 :=
  box29675_3_gram55_run0_eq

private def box29675_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram55_run0 0 0 0 8 (130606989795112) false).map Grid.toRows)
private def box29675_3_gram55_left : Option (Grid 12) := box29675_3_gram55_leftRows.map Grid.ofRows
private theorem box29675_3_gram55_left_eq : splitChild? row29675Orientation.signs box29675_3_gram55_run0 0 0 0 8 (130606989795112) false = box29675_3_gram55_left := by decide +kernel

private def box29675_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram55_run0 0 0 0 8 (130606989795112) true).map Grid.toRows)
private def box29675_3_gram55_right : Option (Grid 12) := box29675_3_gram55_rightRows.map Grid.ofRows
private theorem box29675_3_gram55_right_eq : splitChild? row29675Orientation.signs box29675_3_gram55_run0 0 0 0 8 (130606989795112) true = box29675_3_gram55_right := by decide +kernel

private def box29675_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram55_left.bind (run row29675Orientation.signs 15 0xa074a093708290a1a981a481403187a0a184a8939083a1434381a8408310))).map Grid.toRows)
private def box29675_3_gram56_run0 : Option (Grid 12) := box29675_3_gram56_run0Rows.map Grid.ofRows
private theorem box29675_3_gram56_run0_eq : (box29675_3_gram55_left.bind (run row29675Orientation.signs 15 0xa074a093708290a1a981a481403187a0a184a8939083a1434381a8408310)) = box29675_3_gram56_run0 := by decide +kernel

private theorem box29675_3_gram56_run : box29675_3_gram55_left.bind (run row29675Orientation.signs 15 0xa074a093708290a1a981a481403187a0a184a8939083a1434381a8408310) = box29675_3_gram56_run0 :=
  box29675_3_gram56_run0_eq

def box29675_3_gram56 : Tree 12 := .close 15 0xa074a093708290a1a981a481403187a0a184a8939083a1434381a8408310
private theorem box29675_3_gram56_checked : box29675_3_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram56_run (by decide +kernel)

private def box29675_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram55_right.bind (run row29675Orientation.signs 24 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba4087407540b094403170826532438190815081328087408310))).map Grid.toRows)
private def box29675_3_gram57_run0 : Option (Grid 12) := box29675_3_gram57_run0Rows.map Grid.ofRows
private theorem box29675_3_gram57_run0_eq : (box29675_3_gram55_right.bind (run row29675Orientation.signs 24 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba4087407540b094403170826532438190815081328087408310)) = box29675_3_gram57_run0 := by decide +kernel

private theorem box29675_3_gram57_run : box29675_3_gram55_right.bind (run row29675Orientation.signs 24 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba4087407540b094403170826532438190815081328087408310) = box29675_3_gram57_run0 :=
  box29675_3_gram57_run0_eq

def box29675_3_gram57 : Tree 12 := .close 24 0x52b6b2a5a275a253657275a0a540a5b665727680a470ba4087407540b094403170826532438190815081328087408310
private theorem box29675_3_gram57_checked : box29675_3_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram57_run (by decide +kernel)

def box29675_3_gram55 : Tree 12 := .split 11 0xa8414031a4704350a150534140314350548143815081 0 8 (130606989795112) box29675_3_gram56 box29675_3_gram57
private theorem box29675_3_gram55_checked : box29675_3_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram55_run box29675_3_gram55_left_eq box29675_3_gram55_right_eq box29675_3_gram56_checked box29675_3_gram57_checked

def box29675_3_gram51 : Tree 12 := .split 2 0x70828740 1 8 (-69826273109344) box29675_3_gram52 box29675_3_gram55
private theorem box29675_3_gram51_checked : box29675_3_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram47_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram51_run box29675_3_gram51_left_eq box29675_3_gram51_right_eq box29675_3_gram52_checked box29675_3_gram55_checked

def box29675_3_gram47 : Tree 12 := .split 5 0x4350a540b48554815081 0 8 (124864017720410) box29675_3_gram48 box29675_3_gram51
private theorem box29675_3_gram47_checked : box29675_3_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram47_run box29675_3_gram47_left_eq box29675_3_gram47_right_eq box29675_3_gram48_checked box29675_3_gram51_checked

def box29675_3_gram39 : Tree 12 := .split 1 0x6082 1 8 (-75714940659644) box29675_3_gram40 box29675_3_gram47
private theorem box29675_3_gram39_checked : box29675_3_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram39_run box29675_3_gram39_left_eq box29675_3_gram39_right_eq box29675_3_gram40_checked box29675_3_gram47_checked

private def box29675_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram38_right.bind (run row29675Orientation.signs 32 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a18440a1a891a9819581a481a84181a0a280a470ba40b094a18440a1a891a491a941a841a17071a0a470a1504031a57043507540758471847082908150818740a810))).map Grid.toRows)
private def box29675_3_gram58_run0 : Option (Grid 12) := box29675_3_gram58_run0Rows.map Grid.ofRows
private theorem box29675_3_gram58_run0_eq : (box29675_3_gram38_right.bind (run row29675Orientation.signs 32 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a18440a1a891a9819581a481a84181a0a280a470ba40b094a18440a1a891a491a941a841a17071a0a470a1504031a57043507540758471847082908150818740a810)) = box29675_3_gram58_run0 := by decide +kernel

private def box29675_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram58_run0.bind (run row29675Orientation.signs 28 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a184))).map Grid.toRows)
private def box29675_3_gram58_run32 : Option (Grid 12) := box29675_3_gram58_run32Rows.map Grid.ofRows
private theorem box29675_3_gram58_run32_eq : (box29675_3_gram58_run0.bind (run row29675Orientation.signs 28 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a184)) = box29675_3_gram58_run32 := by decide +kernel

private theorem box29675_3_gram58_run : box29675_3_gram38_right.bind (run row29675Orientation.signs 60 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a18440a1a891a9819581a481a84181a0a280a470ba40b094a18440a1a891a491a941a841a17071a0a470a1504031a57043507540758471847082908150818740a810) = box29675_3_gram58_run32 :=
  run_from_eq row29675Orientation.signs 32 28 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a18440a1a891a9819581a481a84181a0a280a470ba40b094a18440a1a891a491a941a841a17071a0a470a1504031a57043507540758471847082908150818740a810 box29675_3_gram58_run0_eq (box29675_3_gram58_run32_eq)

def box29675_3_gram58 : Tree 12 := .close 60 0xa15454a1a451a470a5b995a8a5b6a18465b27082657287a140a1a891a9817681a8418741a54175a081a071a0a470a5b961a861a7b2a6a18440a1a891a9819581a481a84181a0a280a470ba40b094a18440a1a891a491a941a841a17071a0a470a1504031a57043507540758471847082908150818740a810
private theorem box29675_3_gram58_checked : box29675_3_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram58_run (by decide +kernel)

def box29675_3_gram38 : Tree 12 := .split 4 0x9541b48554814381 0 8 (136349961869815) box29675_3_gram39 box29675_3_gram58
private theorem box29675_3_gram38_checked : box29675_3_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram38_run box29675_3_gram38_left_eq box29675_3_gram38_right_eq box29675_3_gram39_checked box29675_3_gram58_checked

def box29675_3_gram30 : Tree 12 := .split 0 0x0 1 8 (-87492275760244) box29675_3_gram31 box29675_3_gram38
private theorem box29675_3_gram30_checked : box29675_3_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram30_run box29675_3_gram30_left_eq box29675_3_gram30_right_eq box29675_3_gram31_checked box29675_3_gram38_checked

private def box29675_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram29_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_3_gram59_run0 : Option (Grid 12) := box29675_3_gram59_run0Rows.map Grid.ofRows
private theorem box29675_3_gram59_run0_eq : (box29675_3_gram29_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_3_gram59_run0 := by decide +kernel

private theorem box29675_3_gram59_run : box29675_3_gram29_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_3_gram59_run0 :=
  box29675_3_gram59_run0_eq

def box29675_3_gram59 : Tree 12 := .close 1 0x8210
private theorem box29675_3_gram59_checked : box29675_3_gram59.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram59_run (by decide +kernel)

def box29675_3_gram29 : Tree 12 := .split 5 0xa541a1747184b8915481 0 8 (159321850168625) box29675_3_gram30 box29675_3_gram59
private theorem box29675_3_gram29_checked : box29675_3_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram29_run box29675_3_gram29_left_eq box29675_3_gram29_right_eq box29675_3_gram30_checked box29675_3_gram59_checked

private def box29675_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram28_right.bind (run row29675Orientation.signs 11 0x8154548181545481a574815454819541758481545481))).map Grid.toRows)
private def box29675_3_gram60_run0 : Option (Grid 12) := box29675_3_gram60_run0Rows.map Grid.ofRows
private theorem box29675_3_gram60_run0_eq : (box29675_3_gram28_right.bind (run row29675Orientation.signs 11 0x8154548181545481a574815454819541758481545481)) = box29675_3_gram60_run0 := by decide +kernel

private theorem box29675_3_gram60_run : box29675_3_gram28_right.bind (run row29675Orientation.signs 11 0x8154548181545481a574815454819541758481545481) = box29675_3_gram60_run0 :=
  box29675_3_gram60_run0_eq

private def box29675_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram60_run0 0 0 0 8 (145266721539541) false).map Grid.toRows)
private def box29675_3_gram60_left : Option (Grid 12) := box29675_3_gram60_leftRows.map Grid.ofRows
private theorem box29675_3_gram60_left_eq : splitChild? row29675Orientation.signs box29675_3_gram60_run0 0 0 0 8 (145266721539541) false = box29675_3_gram60_left := by decide +kernel

private def box29675_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram60_run0 0 0 0 8 (145266721539541) true).map Grid.toRows)
private def box29675_3_gram60_right : Option (Grid 12) := box29675_3_gram60_rightRows.map Grid.ofRows
private theorem box29675_3_gram60_right_eq : splitChild? row29675Orientation.signs box29675_3_gram60_run0 0 0 0 8 (145266721539541) true = box29675_3_gram60_right := by decide +kernel

private def box29675_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram60_left.bind (run row29675Orientation.signs 27 0xb4858154548153418154b89154814031a4704350a940a540b895b1858154958154814381508140314350b89581549581548143815081))).map Grid.toRows)
private def box29675_3_gram61_run0 : Option (Grid 12) := box29675_3_gram61_run0Rows.map Grid.ofRows
private theorem box29675_3_gram61_run0_eq : (box29675_3_gram60_left.bind (run row29675Orientation.signs 27 0xb4858154548153418154b89154814031a4704350a940a540b895b1858154958154814381508140314350b89581549581548143815081)) = box29675_3_gram61_run0 := by decide +kernel

private theorem box29675_3_gram61_run : box29675_3_gram60_left.bind (run row29675Orientation.signs 27 0xb4858154548153418154b89154814031a4704350a940a540b895b1858154958154814381508140314350b89581549581548143815081) = box29675_3_gram61_run0 :=
  box29675_3_gram61_run0_eq

private def box29675_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram61_run0 0 0 0 8 (129322397555273) false).map Grid.toRows)
private def box29675_3_gram61_left : Option (Grid 12) := box29675_3_gram61_leftRows.map Grid.ofRows
private theorem box29675_3_gram61_left_eq : splitChild? row29675Orientation.signs box29675_3_gram61_run0 0 0 0 8 (129322397555273) false = box29675_3_gram61_left := by decide +kernel

private def box29675_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram61_run0 0 0 0 8 (129322397555273) true).map Grid.toRows)
private def box29675_3_gram61_right : Option (Grid 12) := box29675_3_gram61_rightRows.map Grid.ofRows
private theorem box29675_3_gram61_right_eq : splitChild? row29675Orientation.signs box29675_3_gram61_run0 0 0 0 8 (129322397555273) true = box29675_3_gram61_right := by decide +kernel

private def box29675_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram61_left.bind (run row29675Orientation.signs 14 0xa084a074a893708287a0a480a470a940a094a8939083a85340818310))).map Grid.toRows)
private def box29675_3_gram62_run0 : Option (Grid 12) := box29675_3_gram62_run0Rows.map Grid.ofRows
private theorem box29675_3_gram62_run0_eq : (box29675_3_gram61_left.bind (run row29675Orientation.signs 14 0xa084a074a893708287a0a480a470a940a094a8939083a85340818310)) = box29675_3_gram62_run0 := by decide +kernel

private theorem box29675_3_gram62_run : box29675_3_gram61_left.bind (run row29675Orientation.signs 14 0xa084a074a893708287a0a480a470a940a094a8939083a85340818310) = box29675_3_gram62_run0 :=
  box29675_3_gram62_run0_eq

def box29675_3_gram62 : Tree 12 := .close 14 0xa084a074a893708287a0a480a470a940a094a8939083a85340818310
private theorem box29675_3_gram62_checked : box29675_3_gram62.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram61_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram62_run (by decide +kernel)

private def box29675_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram61_right.bind (run row29675Orientation.signs 32 0xb062605265b0b25050b750b6b7a660b5b075b0a4b09465727632b470b75073507540b0a7b7a690a4b094763265324031a470b750735043503250ba407540b094b7545341403143507540758470824381908150818740))).map Grid.toRows)
private def box29675_3_gram63_run0 : Option (Grid 12) := box29675_3_gram63_run0Rows.map Grid.ofRows
private theorem box29675_3_gram63_run0_eq : (box29675_3_gram61_right.bind (run row29675Orientation.signs 32 0xb062605265b0b25050b750b6b7a660b5b075b0a4b09465727632b470b75073507540b0a7b7a690a4b094763265324031a470b750735043503250ba407540b094b7545341403143507540758470824381908150818740)) = box29675_3_gram63_run0 := by decide +kernel

private def box29675_3_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram63_run0.bind (run row29675Orientation.signs 11 0xb062605265b0b25050b750b6b7a660b5b075b0a4b094))).map Grid.toRows)
private def box29675_3_gram63_run32 : Option (Grid 12) := box29675_3_gram63_run32Rows.map Grid.ofRows
private theorem box29675_3_gram63_run32_eq : (box29675_3_gram63_run0.bind (run row29675Orientation.signs 11 0xb062605265b0b25050b750b6b7a660b5b075b0a4b094)) = box29675_3_gram63_run32 := by decide +kernel

private theorem box29675_3_gram63_run : box29675_3_gram61_right.bind (run row29675Orientation.signs 43 0xb062605265b0b25050b750b6b7a660b5b075b0a4b09465727632b470b75073507540b0a7b7a690a4b094763265324031a470b750735043503250ba407540b094b7545341403143507540758470824381908150818740) = box29675_3_gram63_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0xb062605265b0b25050b750b6b7a660b5b075b0a4b09465727632b470b75073507540b0a7b7a690a4b094763265324031a470b750735043503250ba407540b094b7545341403143507540758470824381908150818740 box29675_3_gram63_run0_eq (box29675_3_gram63_run32_eq)

def box29675_3_gram63 : Tree 12 := .close 43 0xb062605265b0b25050b750b6b7a660b5b075b0a4b09465727632b470b75073507540b0a7b7a690a4b094763265324031a470b750735043503250ba407540b094b7545341403143507540758470824381908150818740
private theorem box29675_3_gram63_checked : box29675_3_gram63.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram63_run (by decide +kernel)

def box29675_3_gram61 : Tree 12 := .split 27 0xb4858154548153418154b89154814031a4704350a940a540b895b1858154958154814381508140314350b89581549581548143815081 0 8 (129322397555273) box29675_3_gram62 box29675_3_gram63
private theorem box29675_3_gram61_checked : box29675_3_gram61.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram60_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram61_run box29675_3_gram61_left_eq box29675_3_gram61_right_eq box29675_3_gram62_checked box29675_3_gram63_checked

private def box29675_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram60_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_3_gram64_run0 : Option (Grid 12) := box29675_3_gram64_run0Rows.map Grid.ofRows
private theorem box29675_3_gram64_run0_eq : (box29675_3_gram60_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_3_gram64_run0 := by decide +kernel

private theorem box29675_3_gram64_run : box29675_3_gram60_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_3_gram64_run0 :=
  box29675_3_gram64_run0_eq

def box29675_3_gram64 : Tree 12 := .close 1 0x8210
private theorem box29675_3_gram64_checked : box29675_3_gram64.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram64_run (by decide +kernel)

def box29675_3_gram60 : Tree 12 := .split 11 0x8154548181545481a574815454819541758481545481 0 8 (145266721539541) box29675_3_gram61 box29675_3_gram64
private theorem box29675_3_gram60_checked : box29675_3_gram60.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram60_run box29675_3_gram60_left_eq box29675_3_gram60_right_eq box29675_3_gram61_checked box29675_3_gram64_checked

def box29675_3_gram28 : Tree 12 := .split 1 0x8740 1 8 (-63937605559043) box29675_3_gram29 box29675_3_gram60
theorem box29675_3_gram28_checked : box29675_3_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram28_run box29675_3_gram28_left_eq box29675_3_gram28_right_eq box29675_3_gram29_checked box29675_3_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
