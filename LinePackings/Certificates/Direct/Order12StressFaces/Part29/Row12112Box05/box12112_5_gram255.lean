module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram189_right.bind (run row12112Orientation.signs 11 0x32102130421032102130321021303210213032102130))).map Grid.toRows)
private def box12112_5_gram255_run0 : Option (Grid 12) := box12112_5_gram255_run0Rows.map Grid.ofRows
private theorem box12112_5_gram255_run0_eq : (box12112_5_gram189_right.bind (run row12112Orientation.signs 11 0x32102130421032102130321021303210213032102130)) = box12112_5_gram255_run0 := by decide +kernel

private theorem box12112_5_gram255_run : box12112_5_gram189_right.bind (run row12112Orientation.signs 11 0x32102130421032102130321021303210213032102130) = box12112_5_gram255_run0 :=
  box12112_5_gram255_run0_eq

private def box12112_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram255_run0 0 0 3 6 (-36855418299662) false).map Grid.toRows)
private def box12112_5_gram255_left : Option (Grid 12) := box12112_5_gram255_leftRows.map Grid.ofRows
private theorem box12112_5_gram255_left_eq : splitChild? row12112Orientation.signs box12112_5_gram255_run0 0 0 3 6 (-36855418299662) false = box12112_5_gram255_left := by decide +kernel

private def box12112_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram255_run0 0 0 3 6 (-36855418299662) true).map Grid.toRows)
private def box12112_5_gram255_right : Option (Grid 12) := box12112_5_gram255_rightRows.map Grid.ofRows
private theorem box12112_5_gram255_right_eq : splitChild? row12112Orientation.signs box12112_5_gram255_run0 0 0 3 6 (-36855418299662) true = box12112_5_gram255_right := by decide +kernel

private def box12112_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram255_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032))).map Grid.toRows)
private def box12112_5_gram256_run0 : Option (Grid 12) := box12112_5_gram256_run0Rows.map Grid.ofRows
private theorem box12112_5_gram256_run0_eq : (box12112_5_gram255_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032)) = box12112_5_gram256_run0 := by decide +kernel

private theorem box12112_5_gram256_run : box12112_5_gram255_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032) = box12112_5_gram256_run0 :=
  box12112_5_gram256_run0_eq

private def box12112_5_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram256_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram256_left : Option (Grid 12) := box12112_5_gram256_leftRows.map Grid.ofRows
private theorem box12112_5_gram256_left_eq : splitChild? row12112Orientation.signs box12112_5_gram256_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram256_left := by decide +kernel

private def box12112_5_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram256_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram256_right : Option (Grid 12) := box12112_5_gram256_rightRows.map Grid.ofRows
private theorem box12112_5_gram256_right_eq : splitChild? row12112Orientation.signs box12112_5_gram256_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram256_right := by decide +kernel

private def box12112_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram256_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_5_gram257_run0 : Option (Grid 12) := box12112_5_gram257_run0Rows.map Grid.ofRows
private theorem box12112_5_gram257_run0_eq : (box12112_5_gram256_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_5_gram257_run0 := by decide +kernel

private theorem box12112_5_gram257_run : box12112_5_gram256_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_5_gram257_run0 :=
  box12112_5_gram257_run0_eq

private def box12112_5_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram257_run0 0 0 3 6 (-61010989835558) false).map Grid.toRows)
private def box12112_5_gram257_left : Option (Grid 12) := box12112_5_gram257_leftRows.map Grid.ofRows
private theorem box12112_5_gram257_left_eq : splitChild? row12112Orientation.signs box12112_5_gram257_run0 0 0 3 6 (-61010989835558) false = box12112_5_gram257_left := by decide +kernel

private def box12112_5_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram257_run0 0 0 3 6 (-61010989835558) true).map Grid.toRows)
private def box12112_5_gram257_right : Option (Grid 12) := box12112_5_gram257_rightRows.map Grid.ofRows
private theorem box12112_5_gram257_right_eq : splitChild? row12112Orientation.signs box12112_5_gram257_run0 0 0 3 6 (-61010989835558) true = box12112_5_gram257_right := by decide +kernel

private def box12112_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram257_left.bind (run row12112Orientation.signs 10 0x9865658295628652659882969285956286326532))).map Grid.toRows)
private def box12112_5_gram258_run0 : Option (Grid 12) := box12112_5_gram258_run0Rows.map Grid.ofRows
private theorem box12112_5_gram258_run0_eq : (box12112_5_gram257_left.bind (run row12112Orientation.signs 10 0x9865658295628652659882969285956286326532)) = box12112_5_gram258_run0 := by decide +kernel

private theorem box12112_5_gram258_run : box12112_5_gram257_left.bind (run row12112Orientation.signs 10 0x9865658295628652659882969285956286326532) = box12112_5_gram258_run0 :=
  box12112_5_gram258_run0_eq

def box12112_5_gram258 : Tree 12 := .close 10 0x9865658295628652659882969285956286326532
private theorem box12112_5_gram258_checked : box12112_5_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram258_run (by decide +kernel)

private def box12112_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram257_right.bind (run row12112Orientation.signs 4 0x9562613260326130))).map Grid.toRows)
private def box12112_5_gram259_run0 : Option (Grid 12) := box12112_5_gram259_run0Rows.map Grid.ofRows
private theorem box12112_5_gram259_run0_eq : (box12112_5_gram257_right.bind (run row12112Orientation.signs 4 0x9562613260326130)) = box12112_5_gram259_run0 := by decide +kernel

private theorem box12112_5_gram259_run : box12112_5_gram257_right.bind (run row12112Orientation.signs 4 0x9562613260326130) = box12112_5_gram259_run0 :=
  box12112_5_gram259_run0_eq

private def box12112_5_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram259_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram259_left : Option (Grid 12) := box12112_5_gram259_leftRows.map Grid.ofRows
private theorem box12112_5_gram259_left_eq : splitChild? row12112Orientation.signs box12112_5_gram259_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram259_left := by decide +kernel

private def box12112_5_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram259_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram259_right : Option (Grid 12) := box12112_5_gram259_rightRows.map Grid.ofRows
private theorem box12112_5_gram259_right_eq : splitChild? row12112Orientation.signs box12112_5_gram259_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram259_right := by decide +kernel

private def box12112_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram259_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_5_gram260_run0 : Option (Grid 12) := box12112_5_gram260_run0Rows.map Grid.ofRows
private theorem box12112_5_gram260_run0_eq : (box12112_5_gram259_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_5_gram260_run0 := by decide +kernel

private theorem box12112_5_gram260_run : box12112_5_gram259_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_5_gram260_run0 :=
  box12112_5_gram260_run0_eq

def box12112_5_gram260 : Tree 12 := .close 3 0x829692858632
private theorem box12112_5_gram260_checked : box12112_5_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram260_run (by decide +kernel)

private def box12112_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram259_right.bind (run row12112Orientation.signs 32 0x84908410819690864086619480636482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032))).map Grid.toRows)
private def box12112_5_gram261_run0 : Option (Grid 12) := box12112_5_gram261_run0Rows.map Grid.ofRows
private theorem box12112_5_gram261_run0_eq : (box12112_5_gram259_right.bind (run row12112Orientation.signs 32 0x84908410819690864086619480636482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032)) = box12112_5_gram261_run0 := by decide +kernel

private def box12112_5_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram261_run0.bind (run row12112Orientation.signs 3 0x849084108196))).map Grid.toRows)
private def box12112_5_gram261_run32 : Option (Grid 12) := box12112_5_gram261_run32Rows.map Grid.ofRows
private theorem box12112_5_gram261_run32_eq : (box12112_5_gram261_run0.bind (run row12112Orientation.signs 3 0x849084108196)) = box12112_5_gram261_run32 := by decide +kernel

private theorem box12112_5_gram261_run : box12112_5_gram259_right.bind (run row12112Orientation.signs 35 0x84908410819690864086619480636482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032) = box12112_5_gram261_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x84908410819690864086619480636482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032 box12112_5_gram261_run0_eq (box12112_5_gram261_run32_eq)

def box12112_5_gram261 : Tree 12 := .close 35 0x84908410819690864086619480636482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032
private theorem box12112_5_gram261_checked : box12112_5_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram259_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram261_run (by decide +kernel)

def box12112_5_gram259 : Tree 12 := .split 4 0x9562613260326130 2 8 (-87017731008460) box12112_5_gram260 box12112_5_gram261
private theorem box12112_5_gram259_checked : box12112_5_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram257_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram259_run box12112_5_gram259_left_eq box12112_5_gram259_right_eq box12112_5_gram260_checked box12112_5_gram261_checked

def box12112_5_gram257 : Tree 12 := .split 3 0x927172838632 3 6 (-61010989835558) box12112_5_gram258 box12112_5_gram259
private theorem box12112_5_gram257_checked : box12112_5_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram257_run box12112_5_gram257_left_eq box12112_5_gram257_right_eq box12112_5_gram258_checked box12112_5_gram259_checked

private def box12112_5_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram256_right.bind (run row12112Orientation.signs 10 0x4320439842859375752184214285728395828132))).map Grid.toRows)
private def box12112_5_gram262_run0 : Option (Grid 12) := box12112_5_gram262_run0Rows.map Grid.ofRows
private theorem box12112_5_gram262_run0_eq : (box12112_5_gram256_right.bind (run row12112Orientation.signs 10 0x4320439842859375752184214285728395828132)) = box12112_5_gram262_run0 := by decide +kernel

private theorem box12112_5_gram262_run : box12112_5_gram256_right.bind (run row12112Orientation.signs 10 0x4320439842859375752184214285728395828132) = box12112_5_gram262_run0 :=
  box12112_5_gram262_run0_eq

def box12112_5_gram262 : Tree 12 := .close 10 0x4320439842859375752184214285728395828132
private theorem box12112_5_gram262_checked : box12112_5_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram262_run (by decide +kernel)

def box12112_5_gram256 : Tree 12 := .split 6 0x513251207263506365326032 2 8 (-63442039038289) box12112_5_gram257 box12112_5_gram262
private theorem box12112_5_gram256_checked : box12112_5_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram256_run box12112_5_gram256_left_eq box12112_5_gram256_right_eq box12112_5_gram257_checked box12112_5_gram262_checked

private def box12112_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram255_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_5_gram263_run0 : Option (Grid 12) := box12112_5_gram263_run0Rows.map Grid.ofRows
private theorem box12112_5_gram263_run0_eq : (box12112_5_gram255_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_5_gram263_run0 := by decide +kernel

private theorem box12112_5_gram263_run : box12112_5_gram255_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_5_gram263_run0 :=
  box12112_5_gram263_run0_eq

private def box12112_5_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram263_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram263_left : Option (Grid 12) := box12112_5_gram263_leftRows.map Grid.ofRows
private theorem box12112_5_gram263_left_eq : splitChild? row12112Orientation.signs box12112_5_gram263_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram263_left := by decide +kernel

private def box12112_5_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram263_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram263_right : Option (Grid 12) := box12112_5_gram263_rightRows.map Grid.ofRows
private theorem box12112_5_gram263_right_eq : splitChild? row12112Orientation.signs box12112_5_gram263_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram263_right := by decide +kernel

private def box12112_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram263_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_5_gram264_run0 : Option (Grid 12) := box12112_5_gram264_run0Rows.map Grid.ofRows
private theorem box12112_5_gram264_run0_eq : (box12112_5_gram263_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_5_gram264_run0 := by decide +kernel

private theorem box12112_5_gram264_run : box12112_5_gram263_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_5_gram264_run0 :=
  box12112_5_gram264_run0_eq

private def box12112_5_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram264_run0 0 0 3 6 (-12699846763767) false).map Grid.toRows)
private def box12112_5_gram264_left : Option (Grid 12) := box12112_5_gram264_leftRows.map Grid.ofRows
private theorem box12112_5_gram264_left_eq : splitChild? row12112Orientation.signs box12112_5_gram264_run0 0 0 3 6 (-12699846763767) false = box12112_5_gram264_left := by decide +kernel

private def box12112_5_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram264_run0 0 0 3 6 (-12699846763767) true).map Grid.toRows)
private def box12112_5_gram264_right : Option (Grid 12) := box12112_5_gram264_rightRows.map Grid.ofRows
private theorem box12112_5_gram264_right_eq : splitChild? row12112Orientation.signs box12112_5_gram264_run0 0 0 3 6 (-12699846763767) true = box12112_5_gram264_right := by decide +kernel

private def box12112_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram264_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_5_gram265_run0 : Option (Grid 12) := box12112_5_gram265_run0Rows.map Grid.ofRows
private theorem box12112_5_gram265_run0_eq : (box12112_5_gram264_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_5_gram265_run0 := by decide +kernel

private theorem box12112_5_gram265_run : box12112_5_gram264_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_5_gram265_run0 :=
  box12112_5_gram265_run0_eq

private def box12112_5_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram265_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram265_left : Option (Grid 12) := box12112_5_gram265_leftRows.map Grid.ofRows
private theorem box12112_5_gram265_left_eq : splitChild? row12112Orientation.signs box12112_5_gram265_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram265_left := by decide +kernel

private def box12112_5_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram265_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram265_right : Option (Grid 12) := box12112_5_gram265_rightRows.map Grid.ofRows
private theorem box12112_5_gram265_right_eq : splitChild? row12112Orientation.signs box12112_5_gram265_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram265_right := by decide +kernel

private def box12112_5_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram265_left.bind (run row12112Orientation.signs 10 0x9071902186929582703292717283918386328132))).map Grid.toRows)
private def box12112_5_gram266_run0 : Option (Grid 12) := box12112_5_gram266_run0Rows.map Grid.ofRows
private theorem box12112_5_gram266_run0_eq : (box12112_5_gram265_left.bind (run row12112Orientation.signs 10 0x9071902186929582703292717283918386328132)) = box12112_5_gram266_run0 := by decide +kernel

private theorem box12112_5_gram266_run : box12112_5_gram265_left.bind (run row12112Orientation.signs 10 0x9071902186929582703292717283918386328132) = box12112_5_gram266_run0 :=
  box12112_5_gram266_run0_eq

private def box12112_5_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram266_run0 0 0 3 6 (-24777632531715) false).map Grid.toRows)
private def box12112_5_gram266_left : Option (Grid 12) := box12112_5_gram266_leftRows.map Grid.ofRows
private theorem box12112_5_gram266_left_eq : splitChild? row12112Orientation.signs box12112_5_gram266_run0 0 0 3 6 (-24777632531715) false = box12112_5_gram266_left := by decide +kernel

private def box12112_5_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram266_run0 0 0 3 6 (-24777632531715) true).map Grid.toRows)
private def box12112_5_gram266_right : Option (Grid 12) := box12112_5_gram266_rightRows.map Grid.ofRows
private theorem box12112_5_gram266_right_eq : splitChild? row12112Orientation.signs box12112_5_gram266_run0 0 0 3 6 (-24777632531715) true = box12112_5_gram266_right := by decide +kernel

private def box12112_5_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram266_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_5_gram267_run0 : Option (Grid 12) := box12112_5_gram267_run0Rows.map Grid.ofRows
private theorem box12112_5_gram267_run0_eq : (box12112_5_gram266_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_5_gram267_run0 := by decide +kernel

private theorem box12112_5_gram267_run : box12112_5_gram266_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_5_gram267_run0 :=
  box12112_5_gram267_run0_eq

def box12112_5_gram267 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_5_gram267_checked : box12112_5_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram266_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram267_run (by decide +kernel)

private def box12112_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram266_right.bind (run row12112Orientation.signs 19 0x9286928586929582956286329271829692867183816392718690613091839063936265326032))).map Grid.toRows)
private def box12112_5_gram268_run0 : Option (Grid 12) := box12112_5_gram268_run0Rows.map Grid.ofRows
private theorem box12112_5_gram268_run0_eq : (box12112_5_gram266_right.bind (run row12112Orientation.signs 19 0x9286928586929582956286329271829692867183816392718690613091839063936265326032)) = box12112_5_gram268_run0 := by decide +kernel

private theorem box12112_5_gram268_run : box12112_5_gram266_right.bind (run row12112Orientation.signs 19 0x9286928586929582956286329271829692867183816392718690613091839063936265326032) = box12112_5_gram268_run0 :=
  box12112_5_gram268_run0_eq

def box12112_5_gram268 : Tree 12 := .close 19 0x9286928586929582956286329271829692867183816392718690613091839063936265326032
private theorem box12112_5_gram268_checked : box12112_5_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram268_run (by decide +kernel)

def box12112_5_gram266 : Tree 12 := .split 10 0x9071902186929582703292717283918386328132 3 6 (-24777632531715) box12112_5_gram267 box12112_5_gram268
private theorem box12112_5_gram266_checked : box12112_5_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram266_run box12112_5_gram266_left_eq box12112_5_gram266_right_eq box12112_5_gram267_checked box12112_5_gram268_checked

private def box12112_5_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram265_right.bind (run row12112Orientation.signs 5 0x86737632728391828132))).map Grid.toRows)
private def box12112_5_gram269_run0 : Option (Grid 12) := box12112_5_gram269_run0Rows.map Grid.ofRows
private theorem box12112_5_gram269_run0_eq : (box12112_5_gram265_right.bind (run row12112Orientation.signs 5 0x86737632728391828132)) = box12112_5_gram269_run0 := by decide +kernel

private theorem box12112_5_gram269_run : box12112_5_gram265_right.bind (run row12112Orientation.signs 5 0x86737632728391828132) = box12112_5_gram269_run0 :=
  box12112_5_gram269_run0_eq

private def box12112_5_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram269_run0 0 0 3 6 (-24777632531715) false).map Grid.toRows)
private def box12112_5_gram269_left : Option (Grid 12) := box12112_5_gram269_leftRows.map Grid.ofRows
private theorem box12112_5_gram269_left_eq : splitChild? row12112Orientation.signs box12112_5_gram269_run0 0 0 3 6 (-24777632531715) false = box12112_5_gram269_left := by decide +kernel

private def box12112_5_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram269_run0 0 0 3 6 (-24777632531715) true).map Grid.toRows)
private def box12112_5_gram269_right : Option (Grid 12) := box12112_5_gram269_rightRows.map Grid.ofRows
private theorem box12112_5_gram269_right_eq : splitChild? row12112Orientation.signs box12112_5_gram269_run0 0 0 3 6 (-24777632531715) true = box12112_5_gram269_right := by decide +kernel

private def box12112_5_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram269_left.bind (run row12112Orientation.signs 7 0x6310619464806130806386326032))).map Grid.toRows)
private def box12112_5_gram270_run0 : Option (Grid 12) := box12112_5_gram270_run0Rows.map Grid.ofRows
private theorem box12112_5_gram270_run0_eq : (box12112_5_gram269_left.bind (run row12112Orientation.signs 7 0x6310619464806130806386326032)) = box12112_5_gram270_run0 := by decide +kernel

private theorem box12112_5_gram270_run : box12112_5_gram269_left.bind (run row12112Orientation.signs 7 0x6310619464806130806386326032) = box12112_5_gram270_run0 :=
  box12112_5_gram270_run0_eq

def box12112_5_gram270 : Tree 12 := .close 7 0x6310619464806130806386326032
private theorem box12112_5_gram270_checked : box12112_5_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram270_run (by decide +kernel)

private def box12112_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram269_right.bind (run row12112Orientation.signs 7 0x6321619464806130806386326032))).map Grid.toRows)
private def box12112_5_gram271_run0 : Option (Grid 12) := box12112_5_gram271_run0Rows.map Grid.ofRows
private theorem box12112_5_gram271_run0_eq : (box12112_5_gram269_right.bind (run row12112Orientation.signs 7 0x6321619464806130806386326032)) = box12112_5_gram271_run0 := by decide +kernel

private theorem box12112_5_gram271_run : box12112_5_gram269_right.bind (run row12112Orientation.signs 7 0x6321619464806130806386326032) = box12112_5_gram271_run0 :=
  box12112_5_gram271_run0_eq

def box12112_5_gram271 : Tree 12 := .close 7 0x6321619464806130806386326032
private theorem box12112_5_gram271_checked : box12112_5_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram269_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram271_run (by decide +kernel)

def box12112_5_gram269 : Tree 12 := .split 5 0x86737632728391828132 3 6 (-24777632531715) box12112_5_gram270 box12112_5_gram271
private theorem box12112_5_gram269_checked : box12112_5_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram269_run box12112_5_gram269_left_eq box12112_5_gram269_right_eq box12112_5_gram270_checked box12112_5_gram271_checked

def box12112_5_gram265 : Tree 12 := .split 2 0x72639362 2 8 (-87017731008460) box12112_5_gram266 box12112_5_gram269
private theorem box12112_5_gram265_checked : box12112_5_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram265_run box12112_5_gram265_left_eq box12112_5_gram265_right_eq box12112_5_gram266_checked box12112_5_gram269_checked

private def box12112_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram264_right.bind (run row12112Orientation.signs 6 0x936286526532613260326130))).map Grid.toRows)
private def box12112_5_gram272_run0 : Option (Grid 12) := box12112_5_gram272_run0Rows.map Grid.ofRows
private theorem box12112_5_gram272_run0_eq : (box12112_5_gram264_right.bind (run row12112Orientation.signs 6 0x936286526532613260326130)) = box12112_5_gram272_run0 := by decide +kernel

private theorem box12112_5_gram272_run : box12112_5_gram264_right.bind (run row12112Orientation.signs 6 0x936286526532613260326130) = box12112_5_gram272_run0 :=
  box12112_5_gram272_run0_eq

private def box12112_5_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram272_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram272_left : Option (Grid 12) := box12112_5_gram272_leftRows.map Grid.ofRows
private theorem box12112_5_gram272_left_eq : splitChild? row12112Orientation.signs box12112_5_gram272_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram272_left := by decide +kernel

private def box12112_5_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram272_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram272_right : Option (Grid 12) := box12112_5_gram272_rightRows.map Grid.ofRows
private theorem box12112_5_gram272_right_eq : splitChild? row12112Orientation.signs box12112_5_gram272_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram272_right := by decide +kernel

private def box12112_5_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram272_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132))).map Grid.toRows)
private def box12112_5_gram273_run0 : Option (Grid 12) := box12112_5_gram273_run0Rows.map Grid.ofRows
private theorem box12112_5_gram273_run0_eq : (box12112_5_gram272_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132)) = box12112_5_gram273_run0 := by decide +kernel

private theorem box12112_5_gram273_run : box12112_5_gram272_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132) = box12112_5_gram273_run0 :=
  box12112_5_gram273_run0_eq

private def box12112_5_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram273_run0 0 0 3 6 (-622060995819) false).map Grid.toRows)
private def box12112_5_gram273_left : Option (Grid 12) := box12112_5_gram273_leftRows.map Grid.ofRows
private theorem box12112_5_gram273_left_eq : splitChild? row12112Orientation.signs box12112_5_gram273_run0 0 0 3 6 (-622060995819) false = box12112_5_gram273_left := by decide +kernel

private def box12112_5_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram273_run0 0 0 3 6 (-622060995819) true).map Grid.toRows)
private def box12112_5_gram273_right : Option (Grid 12) := box12112_5_gram273_rightRows.map Grid.ofRows
private theorem box12112_5_gram273_right_eq : splitChild? row12112Orientation.signs box12112_5_gram273_run0 0 0 3 6 (-622060995819) true = box12112_5_gram273_right := by decide +kernel

private def box12112_5_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram273_left.bind (run row12112Orientation.signs 32 0x71b6b176b1a5619476837183b563816351636582b132869064805386b376a194619476839183906393629271869064809286806365829071869080637063907186907683b263906370639362b1628632763261326032))).map Grid.toRows)
private def box12112_5_gram274_run0 : Option (Grid 12) := box12112_5_gram274_run0Rows.map Grid.ofRows
private theorem box12112_5_gram274_run0_eq : (box12112_5_gram273_left.bind (run row12112Orientation.signs 32 0x71b6b176b1a5619476837183b563816351636582b132869064805386b376a194619476839183906393629271869064809286806365829071869080637063907186907683b263906370639362b1628632763261326032)) = box12112_5_gram274_run0 := by decide +kernel

private def box12112_5_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram274_run0.bind (run row12112Orientation.signs 11 0x71b6b176b1a5619476837183b563816351636582b132))).map Grid.toRows)
private def box12112_5_gram274_run32 : Option (Grid 12) := box12112_5_gram274_run32Rows.map Grid.ofRows
private theorem box12112_5_gram274_run32_eq : (box12112_5_gram274_run0.bind (run row12112Orientation.signs 11 0x71b6b176b1a5619476837183b563816351636582b132)) = box12112_5_gram274_run32 := by decide +kernel

private theorem box12112_5_gram274_run : box12112_5_gram273_left.bind (run row12112Orientation.signs 43 0x71b6b176b1a5619476837183b563816351636582b132869064805386b376a194619476839183906393629271869064809286806365829071869080637063907186907683b263906370639362b1628632763261326032) = box12112_5_gram274_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x71b6b176b1a5619476837183b563816351636582b132869064805386b376a194619476839183906393629271869064809286806365829071869080637063907186907683b263906370639362b1628632763261326032 box12112_5_gram274_run0_eq (box12112_5_gram274_run32_eq)

def box12112_5_gram274 : Tree 12 := .close 43 0x71b6b176b1a5619476837183b563816351636582b132869064805386b376a194619476839183906393629271869064809286806365829071869080637063907186907683b263906370639362b1628632763261326032
private theorem box12112_5_gram274_checked : box12112_5_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram274_run (by decide +kernel)

private def box12112_5_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram273_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b3727032907186906480619476837183b263726381638063907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032))).map Grid.toRows)
private def box12112_5_gram275_run0 : Option (Grid 12) := box12112_5_gram275_run0Rows.map Grid.ofRows
private theorem box12112_5_gram275_run0_eq : (box12112_5_gram273_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b3727032907186906480619476837183b263726381638063907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032)) = box12112_5_gram275_run0 := by decide +kernel

private def box12112_5_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram275_run0.bind (run row12112Orientation.signs 32 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b372703290718690648061947683))).map Grid.toRows)
private def box12112_5_gram275_run32 : Option (Grid 12) := box12112_5_gram275_run32Rows.map Grid.ofRows
private theorem box12112_5_gram275_run32_eq : (box12112_5_gram275_run0.bind (run row12112Orientation.signs 32 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b372703290718690648061947683)) = box12112_5_gram275_run32 := by decide +kernel

private def box12112_5_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram275_run32.bind (run row12112Orientation.signs 19 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a19461947683))).map Grid.toRows)
private def box12112_5_gram275_run64 : Option (Grid 12) := box12112_5_gram275_run64Rows.map Grid.ofRows
private theorem box12112_5_gram275_run64_eq : (box12112_5_gram275_run32.bind (run row12112Orientation.signs 19 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a19461947683)) = box12112_5_gram275_run64 := by decide +kernel

private theorem box12112_5_gram275_run : box12112_5_gram273_right.bind (run row12112Orientation.signs 83 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b3727032907186906480619476837183b263726381638063907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032) = box12112_5_gram275_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b3727032907186906480619476837183b263726381638063907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032 box12112_5_gram275_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b372703290718690648061947683 box12112_5_gram275_run32_eq (box12112_5_gram275_run64_eq))

def box12112_5_gram275 : Tree 12 := .close 83 0x21b7b1a5a1947183b563b26372638163658251829162b3218690b3875386b1a5a194619476839183b873b863b563b26381639063806365825182b372b17293629271907160318690648053866194b2637263816380636582b3727032907186906480619476837183b263726381638063907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032
private theorem box12112_5_gram275_checked : box12112_5_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram275_run (by decide +kernel)

def box12112_5_gram273 : Tree 12 := .split 10 0x9071703272857521902176837283918386328132 3 6 (-622060995819) box12112_5_gram274 box12112_5_gram275
private theorem box12112_5_gram273_checked : box12112_5_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram272_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram273_run box12112_5_gram273_left_eq box12112_5_gram273_right_eq box12112_5_gram274_checked box12112_5_gram275_checked

private def box12112_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram272_right.bind (run row12112Orientation.signs 10 0x6194918484616194648080638632918286528132))).map Grid.toRows)
private def box12112_5_gram276_run0 : Option (Grid 12) := box12112_5_gram276_run0Rows.map Grid.ofRows
private theorem box12112_5_gram276_run0_eq : (box12112_5_gram272_right.bind (run row12112Orientation.signs 10 0x6194918484616194648080638632918286528132)) = box12112_5_gram276_run0 := by decide +kernel

private theorem box12112_5_gram276_run : box12112_5_gram272_right.bind (run row12112Orientation.signs 10 0x6194918484616194648080638632918286528132) = box12112_5_gram276_run0 :=
  box12112_5_gram276_run0_eq

def box12112_5_gram276 : Tree 12 := .close 10 0x6194918484616194648080638632918286528132
private theorem box12112_5_gram276_checked : box12112_5_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram272_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram276_run (by decide +kernel)

def box12112_5_gram272 : Tree 12 := .split 6 0x936286526532613260326130 2 8 (-87017731008460) box12112_5_gram273 box12112_5_gram276
private theorem box12112_5_gram272_checked : box12112_5_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram272_run box12112_5_gram272_left_eq box12112_5_gram272_right_eq box12112_5_gram273_checked box12112_5_gram276_checked

def box12112_5_gram264 : Tree 12 := .split 2 0x92717283 3 6 (-12699846763767) box12112_5_gram265 box12112_5_gram272
private theorem box12112_5_gram264_checked : box12112_5_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram264_run box12112_5_gram264_left_eq box12112_5_gram264_right_eq box12112_5_gram265_checked box12112_5_gram272_checked

private def box12112_5_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram263_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_5_gram277_run0 : Option (Grid 12) := box12112_5_gram277_run0Rows.map Grid.ofRows
private theorem box12112_5_gram277_run0_eq : (box12112_5_gram263_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_5_gram277_run0 := by decide +kernel

private theorem box12112_5_gram277_run : box12112_5_gram263_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_5_gram277_run0 :=
  box12112_5_gram277_run0_eq

def box12112_5_gram277 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_5_gram277_checked : box12112_5_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram277_run (by decide +kernel)

def box12112_5_gram263 : Tree 12 := .split 4 0x5132512050636032 2 8 (-63442039038289) box12112_5_gram264 box12112_5_gram277
private theorem box12112_5_gram263_checked : box12112_5_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram263_run box12112_5_gram263_left_eq box12112_5_gram263_right_eq box12112_5_gram264_checked box12112_5_gram277_checked

def box12112_5_gram255 : Tree 12 := .split 11 0x32102130421032102130321021303210213032102130 3 6 (-36855418299662) box12112_5_gram256 box12112_5_gram263
theorem box12112_5_gram255_checked : box12112_5_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram255_run box12112_5_gram255_left_eq box12112_5_gram255_right_eq box12112_5_gram256_checked box12112_5_gram263_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
