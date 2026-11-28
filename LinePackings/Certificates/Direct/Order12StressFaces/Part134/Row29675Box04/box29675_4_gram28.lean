module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04.Bounds

/-! # Gram checks for row 29675 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram4_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_4_gram28_run0 : Option (Grid 12) := box29675_4_gram28_run0Rows.map Grid.ofRows
private theorem box29675_4_gram28_run0_eq : (box29675_4_gram4_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_4_gram28_run0 := by decide +kernel

private theorem box29675_4_gram28_run : box29675_4_gram4_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_4_gram28_run0 :=
  box29675_4_gram28_run0_eq

private def box29675_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram28_run0 0 0 1 8 (-64837470614227) false).map Grid.toRows)
private def box29675_4_gram28_left : Option (Grid 12) := box29675_4_gram28_leftRows.map Grid.ofRows
private theorem box29675_4_gram28_left_eq : splitChild? row29675Orientation.signs box29675_4_gram28_run0 0 0 1 8 (-64837470614227) false = box29675_4_gram28_left := by decide +kernel

private def box29675_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram28_run0 0 0 1 8 (-64837470614227) true).map Grid.toRows)
private def box29675_4_gram28_right : Option (Grid 12) := box29675_4_gram28_rightRows.map Grid.ofRows
private theorem box29675_4_gram28_right_eq : splitChild? row29675Orientation.signs box29675_4_gram28_run0 0 0 1 8 (-64837470614227) true = box29675_4_gram28_right := by decide +kernel

private def box29675_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram28_left.bind (run row29675Orientation.signs 7 0xa541a174b1857184b89154819081))).map Grid.toRows)
private def box29675_4_gram29_run0 : Option (Grid 12) := box29675_4_gram29_run0Rows.map Grid.ofRows
private theorem box29675_4_gram29_run0_eq : (box29675_4_gram28_left.bind (run row29675Orientation.signs 7 0xa541a174b1857184b89154819081)) = box29675_4_gram29_run0 := by decide +kernel

private theorem box29675_4_gram29_run : box29675_4_gram28_left.bind (run row29675Orientation.signs 7 0xa541a174b1857184b89154819081) = box29675_4_gram29_run0 :=
  box29675_4_gram29_run0_eq

private def box29675_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram29_run0 0 0 0 8 (159850790940001) false).map Grid.toRows)
private def box29675_4_gram29_left : Option (Grid 12) := box29675_4_gram29_leftRows.map Grid.ofRows
private theorem box29675_4_gram29_left_eq : splitChild? row29675Orientation.signs box29675_4_gram29_run0 0 0 0 8 (159850790940001) false = box29675_4_gram29_left := by decide +kernel

private def box29675_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram29_run0 0 0 0 8 (159850790940001) true).map Grid.toRows)
private def box29675_4_gram29_right : Option (Grid 12) := box29675_4_gram29_rightRows.map Grid.ofRows
private theorem box29675_4_gram29_right_eq : splitChild? row29675Orientation.signs box29675_4_gram29_run0 0 0 0 8 (159850790940001) true = box29675_4_gram29_right := by decide +kernel

private theorem box29675_4_gram30_run : box29675_4_gram29_left.bind (run row29675Orientation.signs 0 0x0) = box29675_4_gram29_left :=
  run_from_zero row29675Orientation.signs 0 box29675_4_gram29_left

private def box29675_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram29_left 0 0 1 8 (-88303735957386) false).map Grid.toRows)
private def box29675_4_gram30_left : Option (Grid 12) := box29675_4_gram30_leftRows.map Grid.ofRows
private theorem box29675_4_gram30_left_eq : splitChild? row29675Orientation.signs box29675_4_gram29_left 0 0 1 8 (-88303735957386) false = box29675_4_gram30_left := by decide +kernel

private def box29675_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram29_left 0 0 1 8 (-88303735957386) true).map Grid.toRows)
private def box29675_4_gram30_right : Option (Grid 12) := box29675_4_gram30_rightRows.map Grid.ofRows
private theorem box29675_4_gram30_right_eq : splitChild? row29675Orientation.signs box29675_4_gram29_left 0 0 1 8 (-88303735957386) true = box29675_4_gram30_right := by decide +kernel

private def box29675_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram30_left.bind (run row29675Orientation.signs 5 0x43507184b89190815081))).map Grid.toRows)
private def box29675_4_gram31_run0 : Option (Grid 12) := box29675_4_gram31_run0Rows.map Grid.ofRows
private theorem box29675_4_gram31_run0_eq : (box29675_4_gram30_left.bind (run row29675Orientation.signs 5 0x43507184b89190815081)) = box29675_4_gram31_run0 := by decide +kernel

private theorem box29675_4_gram31_run : box29675_4_gram30_left.bind (run row29675Orientation.signs 5 0x43507184b89190815081) = box29675_4_gram31_run0 :=
  box29675_4_gram31_run0_eq

private def box29675_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram31_run0 0 0 0 8 (132801723469625) false).map Grid.toRows)
private def box29675_4_gram31_left : Option (Grid 12) := box29675_4_gram31_leftRows.map Grid.ofRows
private theorem box29675_4_gram31_left_eq : splitChild? row29675Orientation.signs box29675_4_gram31_run0 0 0 0 8 (132801723469625) false = box29675_4_gram31_left := by decide +kernel

private def box29675_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram31_run0 0 0 0 8 (132801723469625) true).map Grid.toRows)
private def box29675_4_gram31_right : Option (Grid 12) := box29675_4_gram31_rightRows.map Grid.ofRows
private theorem box29675_4_gram31_right_eq : splitChild? row29675Orientation.signs box29675_4_gram31_run0 0 0 0 8 (132801723469625) true = box29675_4_gram31_right := by decide +kernel

private def box29675_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram31_left.bind (run row29675Orientation.signs 3 0x618360828310))).map Grid.toRows)
private def box29675_4_gram32_run0 : Option (Grid 12) := box29675_4_gram32_run0Rows.map Grid.ofRows
private theorem box29675_4_gram32_run0_eq : (box29675_4_gram31_left.bind (run row29675Orientation.signs 3 0x618360828310)) = box29675_4_gram32_run0 := by decide +kernel

private theorem box29675_4_gram32_run : box29675_4_gram31_left.bind (run row29675Orientation.signs 3 0x618360828310) = box29675_4_gram32_run0 :=
  box29675_4_gram32_run0_eq

private def box29675_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram32_run0 0 0 1 8 (-99142903291977) false).map Grid.toRows)
private def box29675_4_gram32_left : Option (Grid 12) := box29675_4_gram32_leftRows.map Grid.ofRows
private theorem box29675_4_gram32_left_eq : splitChild? row29675Orientation.signs box29675_4_gram32_run0 0 0 1 8 (-99142903291977) false = box29675_4_gram32_left := by decide +kernel

private def box29675_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram32_run0 0 0 1 8 (-99142903291977) true).map Grid.toRows)
private def box29675_4_gram32_right : Option (Grid 12) := box29675_4_gram32_rightRows.map Grid.ofRows
private theorem box29675_4_gram32_right_eq : splitChild? row29675Orientation.signs box29675_4_gram32_run0 0 0 1 8 (-99142903291977) true = box29675_4_gram32_right := by decide +kernel

private def box29675_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram32_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_4_gram33_run0 : Option (Grid 12) := box29675_4_gram33_run0Rows.map Grid.ofRows
private theorem box29675_4_gram33_run0_eq : (box29675_4_gram32_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_4_gram33_run0 := by decide +kernel

private theorem box29675_4_gram33_run : box29675_4_gram32_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_4_gram33_run0 :=
  box29675_4_gram33_run0_eq

def box29675_4_gram33 : Tree 12 := .close 1 0x8210
private theorem box29675_4_gram33_checked : box29675_4_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram33_run (by decide +kernel)

private def box29675_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram32_right.bind (run row29675Orientation.signs 20 0xb0a4b094b054b470b450b740b7a6b0947681b4a0a470ba408740b09450414031b485548143816180))).map Grid.toRows)
private def box29675_4_gram34_run0 : Option (Grid 12) := box29675_4_gram34_run0Rows.map Grid.ofRows
private theorem box29675_4_gram34_run0_eq : (box29675_4_gram32_right.bind (run row29675Orientation.signs 20 0xb0a4b094b054b470b450b740b7a6b0947681b4a0a470ba408740b09450414031b485548143816180)) = box29675_4_gram34_run0 := by decide +kernel

private theorem box29675_4_gram34_run : box29675_4_gram32_right.bind (run row29675Orientation.signs 20 0xb0a4b094b054b470b450b740b7a6b0947681b4a0a470ba408740b09450414031b485548143816180) = box29675_4_gram34_run0 :=
  box29675_4_gram34_run0_eq

def box29675_4_gram34 : Tree 12 := .close 20 0xb0a4b094b054b470b450b740b7a6b0947681b4a0a470ba408740b09450414031b485548143816180
private theorem box29675_4_gram34_checked : box29675_4_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram34_run (by decide +kernel)

def box29675_4_gram32 : Tree 12 := .split 3 0x618360828310 1 8 (-99142903291977) box29675_4_gram33 box29675_4_gram34
private theorem box29675_4_gram32_checked : box29675_4_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram32_run box29675_4_gram32_left_eq box29675_4_gram32_right_eq box29675_4_gram33_checked box29675_4_gram34_checked

private def box29675_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram31_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_4_gram35_run0 : Option (Grid 12) := box29675_4_gram35_run0Rows.map Grid.ofRows
private theorem box29675_4_gram35_run0_eq : (box29675_4_gram31_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_4_gram35_run0 := by decide +kernel

private theorem box29675_4_gram35_run : box29675_4_gram31_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_4_gram35_run0 :=
  box29675_4_gram35_run0_eq

def box29675_4_gram35 : Tree 12 := .close 1 0x8210
private theorem box29675_4_gram35_checked : box29675_4_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram35_run (by decide +kernel)

def box29675_4_gram31 : Tree 12 := .split 5 0x43507184b89190815081 0 8 (132801723469625) box29675_4_gram32 box29675_4_gram35
private theorem box29675_4_gram31_checked : box29675_4_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram31_run box29675_4_gram31_left_eq box29675_4_gram31_right_eq box29675_4_gram32_checked box29675_4_gram35_checked

private def box29675_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram30_right.bind (run row29675Orientation.signs 3 0x9541b4855481))).map Grid.toRows)
private def box29675_4_gram36_run0 : Option (Grid 12) := box29675_4_gram36_run0Rows.map Grid.ofRows
private theorem box29675_4_gram36_run0_eq : (box29675_4_gram30_right.bind (run row29675Orientation.signs 3 0x9541b4855481)) = box29675_4_gram36_run0 := by decide +kernel

private theorem box29675_4_gram36_run : box29675_4_gram30_right.bind (run row29675Orientation.signs 3 0x9541b4855481) = box29675_4_gram36_run0 :=
  box29675_4_gram36_run0_eq

private def box29675_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram36_run0 0 0 0 8 (136958655073413) false).map Grid.toRows)
private def box29675_4_gram36_left : Option (Grid 12) := box29675_4_gram36_leftRows.map Grid.ofRows
private theorem box29675_4_gram36_left_eq : splitChild? row29675Orientation.signs box29675_4_gram36_run0 0 0 0 8 (136958655073413) false = box29675_4_gram36_left := by decide +kernel

private def box29675_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram36_run0 0 0 0 8 (136958655073413) true).map Grid.toRows)
private def box29675_4_gram36_right : Option (Grid 12) := box29675_4_gram36_rightRows.map Grid.ofRows
private theorem box29675_4_gram36_right_eq : splitChild? row29675Orientation.signs box29675_4_gram36_run0 0 0 0 8 (136958655073413) true = box29675_4_gram36_right := by decide +kernel

private def box29675_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram36_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_4_gram37_run0 : Option (Grid 12) := box29675_4_gram37_run0Rows.map Grid.ofRows
private theorem box29675_4_gram37_run0_eq : (box29675_4_gram36_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_4_gram37_run0 := by decide +kernel

private theorem box29675_4_gram37_run : box29675_4_gram36_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_4_gram37_run0 :=
  box29675_4_gram37_run0_eq

private def box29675_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram37_run0 0 0 1 8 (-76570603285807) false).map Grid.toRows)
private def box29675_4_gram37_left : Option (Grid 12) := box29675_4_gram37_leftRows.map Grid.ofRows
private theorem box29675_4_gram37_left_eq : splitChild? row29675Orientation.signs box29675_4_gram37_run0 0 0 1 8 (-76570603285807) false = box29675_4_gram37_left := by decide +kernel

private def box29675_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram37_run0 0 0 1 8 (-76570603285807) true).map Grid.toRows)
private def box29675_4_gram37_right : Option (Grid 12) := box29675_4_gram37_rightRows.map Grid.ofRows
private theorem box29675_4_gram37_right_eq : splitChild? row29675Orientation.signs box29675_4_gram37_run0 0 0 1 8 (-76570603285807) true = box29675_4_gram37_right := by decide +kernel

private def box29675_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram37_left.bind (run row29675Orientation.signs 8 0x534140314350b4855481438190815081))).map Grid.toRows)
private def box29675_4_gram38_run0 : Option (Grid 12) := box29675_4_gram38_run0Rows.map Grid.ofRows
private theorem box29675_4_gram38_run0_eq : (box29675_4_gram37_left.bind (run row29675Orientation.signs 8 0x534140314350b4855481438190815081)) = box29675_4_gram38_run0 := by decide +kernel

private theorem box29675_4_gram38_run : box29675_4_gram37_left.bind (run row29675Orientation.signs 8 0x534140314350b4855481438190815081) = box29675_4_gram38_run0 :=
  box29675_4_gram38_run0_eq

private def box29675_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram38_run0 0 0 0 8 (125512587140119) false).map Grid.toRows)
private def box29675_4_gram38_left : Option (Grid 12) := box29675_4_gram38_leftRows.map Grid.ofRows
private theorem box29675_4_gram38_left_eq : splitChild? row29675Orientation.signs box29675_4_gram38_run0 0 0 0 8 (125512587140119) false = box29675_4_gram38_left := by decide +kernel

private def box29675_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram38_run0 0 0 0 8 (125512587140119) true).map Grid.toRows)
private def box29675_4_gram38_right : Option (Grid 12) := box29675_4_gram38_rightRows.map Grid.ofRows
private theorem box29675_4_gram38_right_eq : splitChild? row29675Orientation.signs box29675_4_gram38_run0 0 0 0 8 (125512587140119) true = box29675_4_gram38_right := by decide +kernel

private def box29675_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram38_left.bind (run row29675Orientation.signs 4 0x6082653232808310))).map Grid.toRows)
private def box29675_4_gram39_run0 : Option (Grid 12) := box29675_4_gram39_run0Rows.map Grid.ofRows
private theorem box29675_4_gram39_run0_eq : (box29675_4_gram38_left.bind (run row29675Orientation.signs 4 0x6082653232808310)) = box29675_4_gram39_run0 := by decide +kernel

private theorem box29675_4_gram39_run : box29675_4_gram38_left.bind (run row29675Orientation.signs 4 0x6082653232808310) = box29675_4_gram39_run0 :=
  box29675_4_gram39_run0_eq

private def box29675_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram39_run0 0 0 1 8 (-82437169621597) false).map Grid.toRows)
private def box29675_4_gram39_left : Option (Grid 12) := box29675_4_gram39_leftRows.map Grid.ofRows
private theorem box29675_4_gram39_left_eq : splitChild? row29675Orientation.signs box29675_4_gram39_run0 0 0 1 8 (-82437169621597) false = box29675_4_gram39_left := by decide +kernel

private def box29675_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram39_run0 0 0 1 8 (-82437169621597) true).map Grid.toRows)
private def box29675_4_gram39_right : Option (Grid 12) := box29675_4_gram39_rightRows.map Grid.ofRows
private theorem box29675_4_gram39_right_eq : splitChild? row29675Orientation.signs box29675_4_gram39_run0 0 0 1 8 (-82437169621597) true = box29675_4_gram39_right := by decide +kernel

private def box29675_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram39_left.bind (run row29675Orientation.signs 26 0x52b6b2a5a275a253657275a0ba40a540a5b665727680a470ba4087407540b485b094528353415041403154814381508132808310))).map Grid.toRows)
private def box29675_4_gram40_run0 : Option (Grid 12) := box29675_4_gram40_run0Rows.map Grid.ofRows
private theorem box29675_4_gram40_run0_eq : (box29675_4_gram39_left.bind (run row29675Orientation.signs 26 0x52b6b2a5a275a253657275a0ba40a540a5b665727680a470ba4087407540b485b094528353415041403154814381508132808310)) = box29675_4_gram40_run0 := by decide +kernel

private theorem box29675_4_gram40_run : box29675_4_gram39_left.bind (run row29675Orientation.signs 26 0x52b6b2a5a275a253657275a0ba40a540a5b665727680a470ba4087407540b485b094528353415041403154814381508132808310) = box29675_4_gram40_run0 :=
  box29675_4_gram40_run0_eq

def box29675_4_gram40 : Tree 12 := .close 26 0x52b6b2a5a275a253657275a0ba40a540a5b665727680a470ba4087407540b485b094528353415041403154814381508132808310
private theorem box29675_4_gram40_checked : box29675_4_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram40_run (by decide +kernel)

private def box29675_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram39_right.bind (run row29675Orientation.signs 32 0xa07575845074875475a387527352705275a0a5b652b673a5b2a5a275657275a0a540a5b6657275a0a450ba40a5b6657275a0a5b6b09465727680a470ba4087407540b485b094a25353414031a5407584548143815081))).map Grid.toRows)
private def box29675_4_gram41_run0 : Option (Grid 12) := box29675_4_gram41_run0Rows.map Grid.ofRows
private theorem box29675_4_gram41_run0_eq : (box29675_4_gram39_right.bind (run row29675Orientation.signs 32 0xa07575845074875475a387527352705275a0a5b652b673a5b2a5a275657275a0a540a5b6657275a0a450ba40a5b6657275a0a5b6b09465727680a470ba4087407540b485b094a25353414031a5407584548143815081)) = box29675_4_gram41_run0 := by decide +kernel

private def box29675_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram41_run0.bind (run row29675Orientation.signs 11 0xa07575845074875475a387527352705275a0a5b652b6))).map Grid.toRows)
private def box29675_4_gram41_run32 : Option (Grid 12) := box29675_4_gram41_run32Rows.map Grid.ofRows
private theorem box29675_4_gram41_run32_eq : (box29675_4_gram41_run0.bind (run row29675Orientation.signs 11 0xa07575845074875475a387527352705275a0a5b652b6)) = box29675_4_gram41_run32 := by decide +kernel

private theorem box29675_4_gram41_run : box29675_4_gram39_right.bind (run row29675Orientation.signs 43 0xa07575845074875475a387527352705275a0a5b652b673a5b2a5a275657275a0a540a5b6657275a0a450ba40a5b6657275a0a5b6b09465727680a470ba4087407540b485b094a25353414031a5407584548143815081) = box29675_4_gram41_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0xa07575845074875475a387527352705275a0a5b652b673a5b2a5a275657275a0a540a5b6657275a0a450ba40a5b6657275a0a5b6b09465727680a470ba4087407540b485b094a25353414031a5407584548143815081 box29675_4_gram41_run0_eq (box29675_4_gram41_run32_eq)

def box29675_4_gram41 : Tree 12 := .close 43 0xa07575845074875475a387527352705275a0a5b652b673a5b2a5a275657275a0a540a5b6657275a0a450ba40a5b6657275a0a5b6b09465727680a470ba4087407540b485b094a25353414031a5407584548143815081
private theorem box29675_4_gram41_checked : box29675_4_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram41_run (by decide +kernel)

def box29675_4_gram39 : Tree 12 := .split 4 0x6082653232808310 1 8 (-82437169621597) box29675_4_gram40 box29675_4_gram41
private theorem box29675_4_gram39_checked : box29675_4_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram39_run box29675_4_gram39_left_eq box29675_4_gram39_right_eq box29675_4_gram40_checked box29675_4_gram41_checked

private def box29675_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram38_right.bind (run row29675Orientation.signs 32 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094708265727681b4a0a470ba4087407540b485b09452838753b89153414031a470735075407584718461837082b152653243819081508132806180218087408310))).map Grid.toRows)
private def box29675_4_gram42_run0 : Option (Grid 12) := box29675_4_gram42_run0Rows.map Grid.ofRows
private theorem box29675_4_gram42_run0_eq : (box29675_4_gram38_right.bind (run row29675Orientation.signs 32 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094708265727681b4a0a470ba4087407540b485b09452838753b89153414031a470735075407584718461837082b152653243819081508132806180218087408310)) = box29675_4_gram42_run0 := by decide +kernel

private def box29675_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram42_run0.bind (run row29675Orientation.signs 12 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094))).map Grid.toRows)
private def box29675_4_gram42_run32 : Option (Grid 12) := box29675_4_gram42_run32Rows.map Grid.ofRows
private theorem box29675_4_gram42_run32_eq : (box29675_4_gram42_run0.bind (run row29675Orientation.signs 12 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094)) = box29675_4_gram42_run32 := by decide +kernel

private theorem box29675_4_gram42_run : box29675_4_gram38_right.bind (run row29675Orientation.signs 44 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094708265727681b4a0a470ba4087407540b485b09452838753b89153414031a470735075407584718461837082b152653243819081508132806180218087408310) = box29675_4_gram42_run32 :=
  run_from_eq row29675Orientation.signs 32 12 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094708265727681b4a0a470ba4087407540b485b09452838753b89153414031a470735075407584718461837082b152653243819081508132806180218087408310 box29675_4_gram42_run0_eq (box29675_4_gram42_run32_eq)

def box29675_4_gram42 : Tree 12 := .close 44 0xb075b0a4b094b470a470b750b450a450b740a5b6b7a6b094708265727681b4a0a470ba4087407540b485b09452838753b89153414031a470735075407584718461837082b152653243819081508132806180218087408310
private theorem box29675_4_gram42_checked : box29675_4_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram42_run (by decide +kernel)

def box29675_4_gram38 : Tree 12 := .split 8 0x534140314350b4855481438190815081 0 8 (125512587140119) box29675_4_gram39 box29675_4_gram42
private theorem box29675_4_gram38_checked : box29675_4_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram38_run box29675_4_gram38_left_eq box29675_4_gram38_right_eq box29675_4_gram39_checked box29675_4_gram42_checked

private def box29675_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram37_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081))).map Grid.toRows)
private def box29675_4_gram43_run0 : Option (Grid 12) := box29675_4_gram43_run0Rows.map Grid.ofRows
private theorem box29675_4_gram43_run0_eq : (box29675_4_gram37_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081)) = box29675_4_gram43_run0 := by decide +kernel

private theorem box29675_4_gram43_run : box29675_4_gram37_right.bind (run row29675Orientation.signs 5 0x4350a540b48554815081) = box29675_4_gram43_run0 :=
  box29675_4_gram43_run0_eq

private def box29675_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram43_run0 0 0 0 8 (125512587140119) false).map Grid.toRows)
private def box29675_4_gram43_left : Option (Grid 12) := box29675_4_gram43_leftRows.map Grid.ofRows
private theorem box29675_4_gram43_left_eq : splitChild? row29675Orientation.signs box29675_4_gram43_run0 0 0 0 8 (125512587140119) false = box29675_4_gram43_left := by decide +kernel

private def box29675_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram43_run0 0 0 0 8 (125512587140119) true).map Grid.toRows)
private def box29675_4_gram43_right : Option (Grid 12) := box29675_4_gram43_rightRows.map Grid.ofRows
private theorem box29675_4_gram43_right_eq : splitChild? row29675Orientation.signs box29675_4_gram43_run0 0 0 0 8 (125512587140119) true = box29675_4_gram43_right := by decide +kernel

private def box29675_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram43_left.bind (run row29675Orientation.signs 15 0xb7a6ba40a940a84097827680a870a4708740b094a8534031438192808310))).map Grid.toRows)
private def box29675_4_gram44_run0 : Option (Grid 12) := box29675_4_gram44_run0Rows.map Grid.ofRows
private theorem box29675_4_gram44_run0_eq : (box29675_4_gram43_left.bind (run row29675Orientation.signs 15 0xb7a6ba40a940a84097827680a870a4708740b094a8534031438192808310)) = box29675_4_gram44_run0 := by decide +kernel

private theorem box29675_4_gram44_run : box29675_4_gram43_left.bind (run row29675Orientation.signs 15 0xb7a6ba40a940a84097827680a870a4708740b094a8534031438192808310) = box29675_4_gram44_run0 :=
  box29675_4_gram44_run0_eq

private def box29675_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram44_run0 0 0 1 8 (-70704036950017) false).map Grid.toRows)
private def box29675_4_gram44_left : Option (Grid 12) := box29675_4_gram44_leftRows.map Grid.ofRows
private theorem box29675_4_gram44_left_eq : splitChild? row29675Orientation.signs box29675_4_gram44_run0 0 0 1 8 (-70704036950017) false = box29675_4_gram44_left := by decide +kernel

private def box29675_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram44_run0 0 0 1 8 (-70704036950017) true).map Grid.toRows)
private def box29675_4_gram44_right : Option (Grid 12) := box29675_4_gram44_rightRows.map Grid.ofRows
private theorem box29675_4_gram44_right_eq : splitChild? row29675Orientation.signs box29675_4_gram44_run0 0 0 1 8 (-70704036950017) true = box29675_4_gram44_right := by decide +kernel

private def box29675_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram44_left.bind (run row29675Orientation.signs 31 0x52b6b2a5ba85a2757584a54065a7a5b6657287a07680a280a470ba40a8408740a5407540b485b094758440814031a8936532548143819081508132808310))).map Grid.toRows)
private def box29675_4_gram45_run0 : Option (Grid 12) := box29675_4_gram45_run0Rows.map Grid.ofRows
private theorem box29675_4_gram45_run0_eq : (box29675_4_gram44_left.bind (run row29675Orientation.signs 31 0x52b6b2a5ba85a2757584a54065a7a5b6657287a07680a280a470ba40a8408740a5407540b485b094758440814031a8936532548143819081508132808310)) = box29675_4_gram45_run0 := by decide +kernel

private theorem box29675_4_gram45_run : box29675_4_gram44_left.bind (run row29675Orientation.signs 31 0x52b6b2a5ba85a2757584a54065a7a5b6657287a07680a280a470ba40a8408740a5407540b485b094758440814031a8936532548143819081508132808310) = box29675_4_gram45_run0 :=
  box29675_4_gram45_run0_eq

def box29675_4_gram45 : Tree 12 := .close 31 0x52b6b2a5ba85a2757584a54065a7a5b6657287a07680a280a470ba40a8408740a5407540b485b094758440814031a8936532548143819081508132808310
private theorem box29675_4_gram45_checked : box29675_4_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram45_run (by decide +kernel)

private def box29675_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram44_right.bind (run row29675Orientation.signs 32 0x60b5b075b0a460a4b094a0947584a074b7927082657264726432928152814281508187a094a07680a48042802180a470b4504350a940a840974087407540213060a890a4b09475845084a89365839083425354815081408132808310))).map Grid.toRows)
private def box29675_4_gram46_run0 : Option (Grid 12) := box29675_4_gram46_run0Rows.map Grid.ofRows
private theorem box29675_4_gram46_run0_eq : (box29675_4_gram44_right.bind (run row29675Orientation.signs 32 0x60b5b075b0a460a4b094a0947584a074b7927082657264726432928152814281508187a094a07680a48042802180a470b4504350a940a840974087407540213060a890a4b09475845084a89365839083425354815081408132808310)) = box29675_4_gram46_run0 := by decide +kernel

private def box29675_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram46_run0.bind (run row29675Orientation.signs 14 0x60b5b075b0a460a4b094a0947584a074b79270826572647264329281))).map Grid.toRows)
private def box29675_4_gram46_run32 : Option (Grid 12) := box29675_4_gram46_run32Rows.map Grid.ofRows
private theorem box29675_4_gram46_run32_eq : (box29675_4_gram46_run0.bind (run row29675Orientation.signs 14 0x60b5b075b0a460a4b094a0947584a074b79270826572647264329281)) = box29675_4_gram46_run32 := by decide +kernel

private theorem box29675_4_gram46_run : box29675_4_gram44_right.bind (run row29675Orientation.signs 46 0x60b5b075b0a460a4b094a0947584a074b7927082657264726432928152814281508187a094a07680a48042802180a470b4504350a940a840974087407540213060a890a4b09475845084a89365839083425354815081408132808310) = box29675_4_gram46_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x60b5b075b0a460a4b094a0947584a074b7927082657264726432928152814281508187a094a07680a48042802180a470b4504350a940a840974087407540213060a890a4b09475845084a89365839083425354815081408132808310 box29675_4_gram46_run0_eq (box29675_4_gram46_run32_eq)

def box29675_4_gram46 : Tree 12 := .close 46 0x60b5b075b0a460a4b094a0947584a074b7927082657264726432928152814281508187a094a07680a48042802180a470b4504350a940a840974087407540213060a890a4b09475845084a89365839083425354815081408132808310
private theorem box29675_4_gram46_checked : box29675_4_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram46_run (by decide +kernel)

def box29675_4_gram44 : Tree 12 := .split 15 0xb7a6ba40a940a84097827680a870a4708740b094a8534031438192808310 1 8 (-70704036950017) box29675_4_gram45 box29675_4_gram46
private theorem box29675_4_gram44_checked : box29675_4_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram44_run box29675_4_gram44_left_eq box29675_4_gram44_right_eq box29675_4_gram45_checked box29675_4_gram46_checked

private def box29675_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram43_right.bind (run row29675Orientation.signs 3 0x708290818740))).map Grid.toRows)
private def box29675_4_gram47_run0 : Option (Grid 12) := box29675_4_gram47_run0Rows.map Grid.ofRows
private theorem box29675_4_gram47_run0_eq : (box29675_4_gram43_right.bind (run row29675Orientation.signs 3 0x708290818740)) = box29675_4_gram47_run0 := by decide +kernel

private theorem box29675_4_gram47_run : box29675_4_gram43_right.bind (run row29675Orientation.signs 3 0x708290818740) = box29675_4_gram47_run0 :=
  box29675_4_gram47_run0_eq

private def box29675_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram47_run0 0 0 1 8 (-70704036950017) false).map Grid.toRows)
private def box29675_4_gram47_left : Option (Grid 12) := box29675_4_gram47_leftRows.map Grid.ofRows
private theorem box29675_4_gram47_left_eq : splitChild? row29675Orientation.signs box29675_4_gram47_run0 0 0 1 8 (-70704036950017) false = box29675_4_gram47_left := by decide +kernel

private def box29675_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram47_run0 0 0 1 8 (-70704036950017) true).map Grid.toRows)
private def box29675_4_gram47_right : Option (Grid 12) := box29675_4_gram47_rightRows.map Grid.ofRows
private theorem box29675_4_gram47_right_eq : splitChild? row29675Orientation.signs box29675_4_gram47_run0 0 0 1 8 (-70704036950017) true = box29675_4_gram47_right := by decide +kernel

private def box29675_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram47_left.bind (run row29675Orientation.signs 32 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184b75497a373527681a4707350a940974087407540b485b18597a3534140317350a940b8957584718461836532b891958194815481438190815081328061808310))).map Grid.toRows)
private def box29675_4_gram48_run0 : Option (Grid 12) := box29675_4_gram48_run0Rows.map Grid.ofRows
private theorem box29675_4_gram48_run0_eq : (box29675_4_gram47_left.bind (run row29675Orientation.signs 32 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184b75497a373527681a4707350a940974087407540b485b18597a3534140317350a940b8957584718461836532b891958194815481438190815081328061808310)) = box29675_4_gram48_run0 := by decide +kernel

private def box29675_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram48_run0.bind (run row29675Orientation.signs 23 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184))).map Grid.toRows)
private def box29675_4_gram48_run32 : Option (Grid 12) := box29675_4_gram48_run32Rows.map Grid.ofRows
private theorem box29675_4_gram48_run32_eq : (box29675_4_gram48_run0.bind (run row29675Orientation.signs 23 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184)) = box29675_4_gram48_run32 := by decide +kernel

private theorem box29675_4_gram48_run : box29675_4_gram47_left.bind (run row29675Orientation.signs 55 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184b75497a373527681a4707350a940974087407540b485b18597a3534140317350a940b8957584718461836532b891958194815481438190815081328061808310) = box29675_4_gram48_run32 :=
  run_from_eq row29675Orientation.signs 32 23 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184b75497a373527681a4707350a940974087407540b485b18597a3534140317350a940b8957584718461836532b891958194815481438190815081328061808310 box29675_4_gram48_run0_eq (box29675_4_gram48_run32_eq)

def box29675_4_gram48 : Tree 12 := .close 55 0x95b7b7a697b576a2b750a275b094a25375a0a540a5b6b7a6657275a0b4a0a5b66572b7817681ba406187b0947184b75497a373527681a4707350a940974087407540b485b18597a3534140317350a940b8957584718461836532b891958194815481438190815081328061808310
private theorem box29675_4_gram48_checked : box29675_4_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram48_run (by decide +kernel)

private def box29675_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram47_right.bind (run row29675Orientation.signs 18 0xba40a940b094a8414031a4704350534140314350a150b895b48575849581548143815081))).map Grid.toRows)
private def box29675_4_gram49_run0 : Option (Grid 12) := box29675_4_gram49_run0Rows.map Grid.ofRows
private theorem box29675_4_gram49_run0_eq : (box29675_4_gram47_right.bind (run row29675Orientation.signs 18 0xba40a940b094a8414031a4704350534140314350a150b895b48575849581548143815081)) = box29675_4_gram49_run0 := by decide +kernel

private theorem box29675_4_gram49_run : box29675_4_gram47_right.bind (run row29675Orientation.signs 18 0xba40a940b094a8414031a4704350534140314350a150b895b48575849581548143815081) = box29675_4_gram49_run0 :=
  box29675_4_gram49_run0_eq

private def box29675_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram49_run0 0 0 0 8 (131235621106766) false).map Grid.toRows)
private def box29675_4_gram49_left : Option (Grid 12) := box29675_4_gram49_leftRows.map Grid.ofRows
private theorem box29675_4_gram49_left_eq : splitChild? row29675Orientation.signs box29675_4_gram49_run0 0 0 0 8 (131235621106766) false = box29675_4_gram49_left := by decide +kernel

private def box29675_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram49_run0 0 0 0 8 (131235621106766) true).map Grid.toRows)
private def box29675_4_gram49_right : Option (Grid 12) := box29675_4_gram49_rightRows.map Grid.ofRows
private theorem box29675_4_gram49_right_eq : splitChild? row29675Orientation.signs box29675_4_gram49_run0 0 0 0 8 (131235621106766) true = box29675_4_gram49_right := by decide +kernel

private def box29675_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram49_left.bind (run row29675Orientation.signs 32 0x70b5b075b0a4b094758450847082b78140814031b7a087a075a0a470ba50b450a840a540a5b6b8a6b7a6b0947184a893a09390836572653243817680328087408310))).map Grid.toRows)
private def box29675_4_gram50_run0 : Option (Grid 12) := box29675_4_gram50_run0Rows.map Grid.ofRows
private theorem box29675_4_gram50_run0_eq : (box29675_4_gram49_left.bind (run row29675Orientation.signs 32 0x70b5b075b0a4b094758450847082b78140814031b7a087a075a0a470ba50b450a840a540a5b6b8a6b7a6b0947184a893a09390836572653243817680328087408310)) = box29675_4_gram50_run0 := by decide +kernel

private def box29675_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram50_run0.bind (run row29675Orientation.signs 1 0x70b5))).map Grid.toRows)
private def box29675_4_gram50_run32 : Option (Grid 12) := box29675_4_gram50_run32Rows.map Grid.ofRows
private theorem box29675_4_gram50_run32_eq : (box29675_4_gram50_run0.bind (run row29675Orientation.signs 1 0x70b5)) = box29675_4_gram50_run32 := by decide +kernel

private theorem box29675_4_gram50_run : box29675_4_gram49_left.bind (run row29675Orientation.signs 33 0x70b5b075b0a4b094758450847082b78140814031b7a087a075a0a470ba50b450a840a540a5b6b8a6b7a6b0947184a893a09390836572653243817680328087408310) = box29675_4_gram50_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0x70b5b075b0a4b094758450847082b78140814031b7a087a075a0a470ba50b450a840a540a5b6b8a6b7a6b0947184a893a09390836572653243817680328087408310 box29675_4_gram50_run0_eq (box29675_4_gram50_run32_eq)

def box29675_4_gram50 : Tree 12 := .close 33 0x70b5b075b0a4b094758450847082b78140814031b7a087a075a0a470ba50b450a840a540a5b6b8a6b7a6b0947184a893a09390836572653243817680328087408310
private theorem box29675_4_gram50_checked : box29675_4_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram50_run (by decide +kernel)

private def box29675_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram49_right.bind (run row29675Orientation.signs 32 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5b2a5a275b094a253657275a07680a570a470a450ba40a94087407540a5b6b485b094657276324031a47073507540758470826532438190815081328087408310))).map Grid.toRows)
private def box29675_4_gram51_run0 : Option (Grid 12) := box29675_4_gram51_run0Rows.map Grid.ofRows
private theorem box29675_4_gram51_run0_eq : (box29675_4_gram49_right.bind (run row29675Orientation.signs 32 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5b2a5a275b094a253657275a07680a570a470a450ba40a94087407540a5b6b485b094657276324031a47073507540758470826532438190815081328087408310)) = box29675_4_gram51_run0 := by decide +kernel

private def box29675_4_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram51_run0.bind (run row29675Orientation.signs 18 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5))).map Grid.toRows)
private def box29675_4_gram51_run32 : Option (Grid 12) := box29675_4_gram51_run32Rows.map Grid.ofRows
private theorem box29675_4_gram51_run32_eq : (box29675_4_gram51_run0.bind (run row29675Orientation.signs 18 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5)) = box29675_4_gram51_run32 := by decide +kernel

private theorem box29675_4_gram51_run : box29675_4_gram49_right.bind (run row29675Orientation.signs 50 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5b2a5a275b094a253657275a07680a570a470a450ba40a94087407540a5b6b485b094657276324031a47073507540758470826532438190815081328087408310) = box29675_4_gram51_run32 :=
  run_from_eq row29675Orientation.signs 32 18 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5b2a5a275b094a253657275a07680a570a470a450ba40a94087407540a5b6b485b094657276324031a47073507540758470826532438190815081328087408310 box29675_4_gram51_run0_eq (box29675_4_gram51_run32_eq)

def box29675_4_gram51 : Tree 12 := .close 50 0xb0a5ba75b075a075ba945074b062605275a0b750a540754065a750a7a5b652b6b7a6a9b5b2a5a275b094a253657275a07680a570a470a450ba40a94087407540a5b6b485b094657276324031a47073507540758470826532438190815081328087408310
private theorem box29675_4_gram51_checked : box29675_4_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram51_run (by decide +kernel)

def box29675_4_gram49 : Tree 12 := .split 18 0xba40a940b094a8414031a4704350534140314350a150b895b48575849581548143815081 0 8 (131235621106766) box29675_4_gram50 box29675_4_gram51
private theorem box29675_4_gram49_checked : box29675_4_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram49_run box29675_4_gram49_left_eq box29675_4_gram49_right_eq box29675_4_gram50_checked box29675_4_gram51_checked

def box29675_4_gram47 : Tree 12 := .split 3 0x708290818740 1 8 (-70704036950017) box29675_4_gram48 box29675_4_gram49
private theorem box29675_4_gram47_checked : box29675_4_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram43_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram47_run box29675_4_gram47_left_eq box29675_4_gram47_right_eq box29675_4_gram48_checked box29675_4_gram49_checked

def box29675_4_gram43 : Tree 12 := .split 5 0x4350a540b48554815081 0 8 (125512587140119) box29675_4_gram44 box29675_4_gram47
private theorem box29675_4_gram43_checked : box29675_4_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram43_run box29675_4_gram43_left_eq box29675_4_gram43_right_eq box29675_4_gram44_checked box29675_4_gram47_checked

def box29675_4_gram37 : Tree 12 := .split 1 0x6082 1 8 (-76570603285807) box29675_4_gram38 box29675_4_gram43
private theorem box29675_4_gram37_checked : box29675_4_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram37_run box29675_4_gram37_left_eq box29675_4_gram37_right_eq box29675_4_gram38_checked box29675_4_gram43_checked

private def box29675_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram36_right.bind (run row29675Orientation.signs 32 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891a981548143815081a84181a0a47063a761a7763240a1a891a941a841a470a17073503250a15071a0a570a150a5407540758471847082908150818740a8108310))).map Grid.toRows)
private def box29675_4_gram52_run0 : Option (Grid 12) := box29675_4_gram52_run0Rows.map Grid.ofRows
private theorem box29675_4_gram52_run0_eq : (box29675_4_gram36_right.bind (run row29675Orientation.signs 32 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891a981548143815081a84181a0a47063a761a7763240a1a891a941a841a470a17073503250a15071a0a570a150a5407540758471847082908150818740a8108310)) = box29675_4_gram52_run0 := by decide +kernel

private def box29675_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram52_run0.bind (run row29675Orientation.signs 32 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891))).map Grid.toRows)
private def box29675_4_gram52_run32 : Option (Grid 12) := box29675_4_gram52_run32Rows.map Grid.ofRows
private theorem box29675_4_gram52_run32_eq : (box29675_4_gram52_run0.bind (run row29675Orientation.signs 32 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891)) = box29675_4_gram52_run32 := by decide +kernel

private def box29675_4_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram52_run32.bind (run row29675Orientation.signs 13 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a8))).map Grid.toRows)
private def box29675_4_gram52_run64 : Option (Grid 12) := box29675_4_gram52_run64Rows.map Grid.ofRows
private theorem box29675_4_gram52_run64_eq : (box29675_4_gram52_run32.bind (run row29675Orientation.signs 13 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a8)) = box29675_4_gram52_run64 := by decide +kernel

private theorem box29675_4_gram52_run : box29675_4_gram36_right.bind (run row29675Orientation.signs 77 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891a981548143815081a84181a0a47063a761a7763240a1a891a941a841a470a17073503250a15071a0a570a150a5407540758471847082908150818740a8108310) = box29675_4_gram52_run64 :=
  run_from_eq row29675Orientation.signs 32 45 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891a981548143815081a84181a0a47063a761a7763240a1a891a941a841a470a17073503250a15071a0a570a150a5407540758471847082908150818740a8108310 box29675_4_gram52_run0_eq (run_from_eq row29675Orientation.signs 32 13 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891 box29675_4_gram52_run32_eq (box29675_4_gram52_run64_eq))

def box29675_4_gram52 : Tree 12 := .close 77 0xb0a4b074b06464a36093a470b750b450435075404310b4a964a863a860a850b7b7a6ba94b09476537352653294a140a1a891a9819681a481a8415341b4a081a0a470b450735043503250ba40754063a861a8b094a18440a1a891a981548143815081a84181a0a47063a761a7763240a1a891a941a841a470a17073503250a15071a0a570a150a5407540758471847082908150818740a8108310
private theorem box29675_4_gram52_checked : box29675_4_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram52_run (by decide +kernel)

def box29675_4_gram36 : Tree 12 := .split 3 0x9541b4855481 0 8 (136958655073413) box29675_4_gram37 box29675_4_gram52
private theorem box29675_4_gram36_checked : box29675_4_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram36_run box29675_4_gram36_left_eq box29675_4_gram36_right_eq box29675_4_gram37_checked box29675_4_gram52_checked

def box29675_4_gram30 : Tree 12 := .split 0 0x0 1 8 (-88303735957386) box29675_4_gram31 box29675_4_gram36
private theorem box29675_4_gram30_checked : box29675_4_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram30_run box29675_4_gram30_left_eq box29675_4_gram30_right_eq box29675_4_gram31_checked box29675_4_gram36_checked

private def box29675_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram29_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_4_gram53_run0 : Option (Grid 12) := box29675_4_gram53_run0Rows.map Grid.ofRows
private theorem box29675_4_gram53_run0_eq : (box29675_4_gram29_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_4_gram53_run0 := by decide +kernel

private theorem box29675_4_gram53_run : box29675_4_gram29_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_4_gram53_run0 :=
  box29675_4_gram53_run0_eq

def box29675_4_gram53 : Tree 12 := .close 1 0x8210
private theorem box29675_4_gram53_checked : box29675_4_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram53_run (by decide +kernel)

def box29675_4_gram29 : Tree 12 := .split 7 0xa541a174b1857184b89154819081 0 8 (159850790940001) box29675_4_gram30 box29675_4_gram53
private theorem box29675_4_gram29_checked : box29675_4_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram29_run box29675_4_gram29_left_eq box29675_4_gram29_right_eq box29675_4_gram30_checked box29675_4_gram53_checked

private def box29675_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram28_right.bind (run row29675Orientation.signs 11 0x8154548181545481a574815454819541758481545481))).map Grid.toRows)
private def box29675_4_gram54_run0 : Option (Grid 12) := box29675_4_gram54_run0Rows.map Grid.ofRows
private theorem box29675_4_gram54_run0_eq : (box29675_4_gram28_right.bind (run row29675Orientation.signs 11 0x8154548181545481a574815454819541758481545481)) = box29675_4_gram54_run0 := by decide +kernel

private theorem box29675_4_gram54_run : box29675_4_gram28_right.bind (run row29675Orientation.signs 11 0x8154548181545481a574815454819541758481545481) = box29675_4_gram54_run0 :=
  box29675_4_gram54_run0_eq

private def box29675_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram54_run0 0 0 0 8 (144334402369627) false).map Grid.toRows)
private def box29675_4_gram54_left : Option (Grid 12) := box29675_4_gram54_leftRows.map Grid.ofRows
private theorem box29675_4_gram54_left_eq : splitChild? row29675Orientation.signs box29675_4_gram54_run0 0 0 0 8 (144334402369627) false = box29675_4_gram54_left := by decide +kernel

private def box29675_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram54_run0 0 0 0 8 (144334402369627) true).map Grid.toRows)
private def box29675_4_gram54_right : Option (Grid 12) := box29675_4_gram54_rightRows.map Grid.ofRows
private theorem box29675_4_gram54_right_eq : splitChild? row29675Orientation.signs box29675_4_gram54_run0 0 0 0 8 (144334402369627) true = box29675_4_gram54_right := by decide +kernel

private def box29675_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram54_left.bind (run row29675Orientation.signs 25 0xb485815454818154b8915481534140314350a940a540b895b1858154958154814381b8958154958154818154548190815081))).map Grid.toRows)
private def box29675_4_gram55_run0 : Option (Grid 12) := box29675_4_gram55_run0Rows.map Grid.ofRows
private theorem box29675_4_gram55_run0_eq : (box29675_4_gram54_left.bind (run row29675Orientation.signs 25 0xb485815454818154b8915481534140314350a940a540b895b1858154958154814381b8958154958154818154548190815081)) = box29675_4_gram55_run0 := by decide +kernel

private theorem box29675_4_gram55_run : box29675_4_gram54_left.bind (run row29675Orientation.signs 25 0xb485815454818154b8915481534140314350a940a540b895b1858154958154814381b8958154958154818154548190815081) = box29675_4_gram55_run0 :=
  box29675_4_gram55_run0_eq

private def box29675_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram55_run0 0 0 0 8 (129200460788226) false).map Grid.toRows)
private def box29675_4_gram55_left : Option (Grid 12) := box29675_4_gram55_leftRows.map Grid.ofRows
private theorem box29675_4_gram55_left_eq : splitChild? row29675Orientation.signs box29675_4_gram55_run0 0 0 0 8 (129200460788226) false = box29675_4_gram55_left := by decide +kernel

private def box29675_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_4_gram55_run0 0 0 0 8 (129200460788226) true).map Grid.toRows)
private def box29675_4_gram55_right : Option (Grid 12) := box29675_4_gram55_rightRows.map Grid.ofRows
private theorem box29675_4_gram55_right_eq : splitChild? row29675Orientation.signs box29675_4_gram55_run0 0 0 0 8 (129200460788226) true = box29675_4_gram55_right := by decide +kernel

private def box29675_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram55_left.bind (run row29675Orientation.signs 28 0xba86b8a5b895ba94a5849584a87494a3a893a58187a0a480a180a4704350ba40a940a8408740b0945084a8939083a853a143438140818310))).map Grid.toRows)
private def box29675_4_gram56_run0 : Option (Grid 12) := box29675_4_gram56_run0Rows.map Grid.ofRows
private theorem box29675_4_gram56_run0_eq : (box29675_4_gram55_left.bind (run row29675Orientation.signs 28 0xba86b8a5b895ba94a5849584a87494a3a893a58187a0a480a180a4704350ba40a940a8408740b0945084a8939083a853a143438140818310)) = box29675_4_gram56_run0 := by decide +kernel

private theorem box29675_4_gram56_run : box29675_4_gram55_left.bind (run row29675Orientation.signs 28 0xba86b8a5b895ba94a5849584a87494a3a893a58187a0a480a180a4704350ba40a940a8408740b0945084a8939083a853a143438140818310) = box29675_4_gram56_run0 :=
  box29675_4_gram56_run0_eq

def box29675_4_gram56 : Tree 12 := .close 28 0xba86b8a5b895ba94a5849584a87494a3a893a58187a0a480a180a4704350ba40a940a8408740b0945084a8939083a853a143438140818310
private theorem box29675_4_gram56_checked : box29675_4_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box29675_4_gram56_run (by decide +kernel)

private def box29675_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram55_right.bind (run row29675Orientation.signs 32 0xb750754050b750b6b7a670b560b5b075b0a4b0946572763265324031a470b750b4507350435032507540b0a7b7a6b094763253414031b750735043503250ba407540b094b7545341403143507540758470824381908150818740))).map Grid.toRows)
private def box29675_4_gram57_run0 : Option (Grid 12) := box29675_4_gram57_run0Rows.map Grid.ofRows
private theorem box29675_4_gram57_run0_eq : (box29675_4_gram55_right.bind (run row29675Orientation.signs 32 0xb750754050b750b6b7a670b560b5b075b0a4b0946572763265324031a470b750b4507350435032507540b0a7b7a6b094763253414031b750735043503250ba407540b094b7545341403143507540758470824381908150818740)) = box29675_4_gram57_run0 := by decide +kernel

private def box29675_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram57_run0.bind (run row29675Orientation.signs 13 0xb750754050b750b6b7a670b560b5b075b0a4b094657276326532))).map Grid.toRows)
private def box29675_4_gram57_run32 : Option (Grid 12) := box29675_4_gram57_run32Rows.map Grid.ofRows
private theorem box29675_4_gram57_run32_eq : (box29675_4_gram57_run0.bind (run row29675Orientation.signs 13 0xb750754050b750b6b7a670b560b5b075b0a4b094657276326532)) = box29675_4_gram57_run32 := by decide +kernel

private theorem box29675_4_gram57_run : box29675_4_gram55_right.bind (run row29675Orientation.signs 45 0xb750754050b750b6b7a670b560b5b075b0a4b0946572763265324031a470b750b4507350435032507540b0a7b7a6b094763253414031b750735043503250ba407540b094b7545341403143507540758470824381908150818740) = box29675_4_gram57_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0xb750754050b750b6b7a670b560b5b075b0a4b0946572763265324031a470b750b4507350435032507540b0a7b7a6b094763253414031b750735043503250ba407540b094b7545341403143507540758470824381908150818740 box29675_4_gram57_run0_eq (box29675_4_gram57_run32_eq)

def box29675_4_gram57 : Tree 12 := .close 45 0xb750754050b750b6b7a670b560b5b075b0a4b0946572763265324031a470b750b4507350435032507540b0a7b7a6b094763253414031b750735043503250ba407540b094b7545341403143507540758470824381908150818740
private theorem box29675_4_gram57_checked : box29675_4_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram57_run (by decide +kernel)

def box29675_4_gram55 : Tree 12 := .split 25 0xb485815454818154b8915481534140314350a940a540b895b1858154958154814381b8958154958154818154548190815081 0 8 (129200460788226) box29675_4_gram56 box29675_4_gram57
private theorem box29675_4_gram55_checked : box29675_4_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box29675_4_gram55_run box29675_4_gram55_left_eq box29675_4_gram55_right_eq box29675_4_gram56_checked box29675_4_gram57_checked

private def box29675_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_4_gram54_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_4_gram58_run0 : Option (Grid 12) := box29675_4_gram58_run0Rows.map Grid.ofRows
private theorem box29675_4_gram58_run0_eq : (box29675_4_gram54_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_4_gram58_run0 := by decide +kernel

private theorem box29675_4_gram58_run : box29675_4_gram54_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_4_gram58_run0 :=
  box29675_4_gram58_run0_eq

def box29675_4_gram58 : Tree 12 := .close 1 0x8210
private theorem box29675_4_gram58_checked : box29675_4_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box29675_4_gram58_run (by decide +kernel)

def box29675_4_gram54 : Tree 12 := .split 11 0x8154548181545481a574815454819541758481545481 0 8 (144334402369627) box29675_4_gram55 box29675_4_gram58
private theorem box29675_4_gram54_checked : box29675_4_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram54_run box29675_4_gram54_left_eq box29675_4_gram54_right_eq box29675_4_gram55_checked box29675_4_gram58_checked

def box29675_4_gram28 : Tree 12 := .split 1 0x8740 1 8 (-64837470614227) box29675_4_gram29 box29675_4_gram54
theorem box29675_4_gram28_checked : box29675_4_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_4_gram28_run box29675_4_gram28_left_eq box29675_4_gram28_right_eq box29675_4_gram29_checked box29675_4_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
