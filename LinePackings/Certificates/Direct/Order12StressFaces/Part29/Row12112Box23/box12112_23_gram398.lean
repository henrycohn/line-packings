module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram398_run : box12112_23_gram364_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram364_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram364_right

private def box12112_23_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram364_right 0 0 3 6 (-52174765499981) false).map Grid.toRows)
private def box12112_23_gram398_left : Option (Grid 12) := box12112_23_gram398_leftRows.map Grid.ofRows
private theorem box12112_23_gram398_left_eq : splitChild? row12112Orientation.signs box12112_23_gram364_right 0 0 3 6 (-52174765499981) false = box12112_23_gram398_left := by decide +kernel

private def box12112_23_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram364_right 0 0 3 6 (-52174765499981) true).map Grid.toRows)
private def box12112_23_gram398_right : Option (Grid 12) := box12112_23_gram398_rightRows.map Grid.ofRows
private theorem box12112_23_gram398_right_eq : splitChild? row12112Orientation.signs box12112_23_gram364_right 0 0 3 6 (-52174765499981) true = box12112_23_gram398_right := by decide +kernel

private def box12112_23_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram398_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_23_gram399_run0 : Option (Grid 12) := box12112_23_gram399_run0Rows.map Grid.ofRows
private theorem box12112_23_gram399_run0_eq : (box12112_23_gram398_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_23_gram399_run0 := by decide +kernel

private theorem box12112_23_gram399_run : box12112_23_gram398_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_23_gram399_run0 :=
  box12112_23_gram399_run0_eq

private def box12112_23_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram399_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram399_left : Option (Grid 12) := box12112_23_gram399_leftRows.map Grid.ofRows
private theorem box12112_23_gram399_left_eq : splitChild? row12112Orientation.signs box12112_23_gram399_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram399_left := by decide +kernel

private def box12112_23_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram399_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram399_right : Option (Grid 12) := box12112_23_gram399_rightRows.map Grid.ofRows
private theorem box12112_23_gram399_right_eq : splitChild? row12112Orientation.signs box12112_23_gram399_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram399_right := by decide +kernel

private def box12112_23_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram399_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram400_run0 : Option (Grid 12) := box12112_23_gram400_run0Rows.map Grid.ofRows
private theorem box12112_23_gram400_run0_eq : (box12112_23_gram399_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram400_run0 := by decide +kernel

private theorem box12112_23_gram400_run : box12112_23_gram399_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram400_run0 :=
  box12112_23_gram400_run0_eq

private def box12112_23_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram400_run0 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram400_left : Option (Grid 12) := box12112_23_gram400_leftRows.map Grid.ofRows
private theorem box12112_23_gram400_left_eq : splitChild? row12112Orientation.signs box12112_23_gram400_run0 0 0 2 3 (73986708795910) false = box12112_23_gram400_left := by decide +kernel

private def box12112_23_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram400_run0 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram400_right : Option (Grid 12) := box12112_23_gram400_rightRows.map Grid.ofRows
private theorem box12112_23_gram400_right_eq : splitChild? row12112Orientation.signs box12112_23_gram400_run0 0 0 2 3 (73986708795910) true = box12112_23_gram400_right := by decide +kernel

private def box12112_23_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram400_left.bind (run row12112Orientation.signs 8 0x92719183936292717132728381322130))).map Grid.toRows)
private def box12112_23_gram401_run0 : Option (Grid 12) := box12112_23_gram401_run0Rows.map Grid.ofRows
private theorem box12112_23_gram401_run0_eq : (box12112_23_gram400_left.bind (run row12112Orientation.signs 8 0x92719183936292717132728381322130)) = box12112_23_gram401_run0 := by decide +kernel

private theorem box12112_23_gram401_run : box12112_23_gram400_left.bind (run row12112Orientation.signs 8 0x92719183936292717132728381322130) = box12112_23_gram401_run0 :=
  box12112_23_gram401_run0_eq

private def box12112_23_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram401_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram401_left : Option (Grid 12) := box12112_23_gram401_leftRows.map Grid.ofRows
private theorem box12112_23_gram401_left_eq : splitChild? row12112Orientation.signs box12112_23_gram401_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram401_left := by decide +kernel

private def box12112_23_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram401_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram401_right : Option (Grid 12) := box12112_23_gram401_rightRows.map Grid.ofRows
private theorem box12112_23_gram401_right_eq : splitChild? row12112Orientation.signs box12112_23_gram401_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram401_right := by decide +kernel

private def box12112_23_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram401_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_23_gram402_run0 : Option (Grid 12) := box12112_23_gram402_run0Rows.map Grid.ofRows
private theorem box12112_23_gram402_run0_eq : (box12112_23_gram401_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_23_gram402_run0 := by decide +kernel

private theorem box12112_23_gram402_run : box12112_23_gram401_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_23_gram402_run0 :=
  box12112_23_gram402_run0_eq

def box12112_23_gram402 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_23_gram402_checked : box12112_23_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram401_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram402_run (by decide +kernel)

private def box12112_23_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram401_right.bind (run row12112Orientation.signs 16 0x7296928692857683728395639582956286328296926393629286863286736532))).map Grid.toRows)
private def box12112_23_gram403_run0 : Option (Grid 12) := box12112_23_gram403_run0Rows.map Grid.ofRows
private theorem box12112_23_gram403_run0_eq : (box12112_23_gram401_right.bind (run row12112Orientation.signs 16 0x7296928692857683728395639582956286328296926393629286863286736532)) = box12112_23_gram403_run0 := by decide +kernel

private theorem box12112_23_gram403_run : box12112_23_gram401_right.bind (run row12112Orientation.signs 16 0x7296928692857683728395639582956286328296926393629286863286736532) = box12112_23_gram403_run0 :=
  box12112_23_gram403_run0_eq

def box12112_23_gram403 : Tree 12 := .close 16 0x7296928692857683728395639582956286328296926393629286863286736532
private theorem box12112_23_gram403_checked : box12112_23_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram401_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram403_run (by decide +kernel)

def box12112_23_gram401 : Tree 12 := .split 8 0x92719183936292717132728381322130 3 6 (-64010941841876) box12112_23_gram402 box12112_23_gram403
private theorem box12112_23_gram401_checked : box12112_23_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram401_run box12112_23_gram401_left_eq box12112_23_gram401_right_eq box12112_23_gram402_checked box12112_23_gram403_checked

private def box12112_23_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram400_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_23_gram404_run0 : Option (Grid 12) := box12112_23_gram404_run0Rows.map Grid.ofRows
private theorem box12112_23_gram404_run0_eq : (box12112_23_gram400_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_23_gram404_run0 := by decide +kernel

private theorem box12112_23_gram404_run : box12112_23_gram400_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_23_gram404_run0 :=
  box12112_23_gram404_run0_eq

def box12112_23_gram404 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_23_gram404_checked : box12112_23_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram404_run (by decide +kernel)

def box12112_23_gram400 : Tree 12 := .split 1 0x7283 2 3 (73986708795910) box12112_23_gram401 box12112_23_gram404
private theorem box12112_23_gram400_checked : box12112_23_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram400_run box12112_23_gram400_left_eq box12112_23_gram400_right_eq box12112_23_gram401_checked box12112_23_gram404_checked

private theorem box12112_23_gram405_run : box12112_23_gram399_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram399_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram399_right

private def box12112_23_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram399_right 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram405_left : Option (Grid 12) := box12112_23_gram405_leftRows.map Grid.ofRows
private theorem box12112_23_gram405_left_eq : splitChild? row12112Orientation.signs box12112_23_gram399_right 0 0 2 3 (73986708795910) false = box12112_23_gram405_left := by decide +kernel

private def box12112_23_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram399_right 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram405_right : Option (Grid 12) := box12112_23_gram405_rightRows.map Grid.ofRows
private theorem box12112_23_gram405_right_eq : splitChild? row12112Orientation.signs box12112_23_gram399_right 0 0 2 3 (73986708795910) true = box12112_23_gram405_right := by decide +kernel

private def box12112_23_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram405_left.bind (run row12112Orientation.signs 14 0x92839362513292714210728353829182516286526532813261322130))).map Grid.toRows)
private def box12112_23_gram406_run0 : Option (Grid 12) := box12112_23_gram406_run0Rows.map Grid.ofRows
private theorem box12112_23_gram406_run0_eq : (box12112_23_gram405_left.bind (run row12112Orientation.signs 14 0x92839362513292714210728353829182516286526532813261322130)) = box12112_23_gram406_run0 := by decide +kernel

private theorem box12112_23_gram406_run : box12112_23_gram405_left.bind (run row12112Orientation.signs 14 0x92839362513292714210728353829182516286526532813261322130) = box12112_23_gram406_run0 :=
  box12112_23_gram406_run0_eq

private def box12112_23_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram406_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram406_left : Option (Grid 12) := box12112_23_gram406_leftRows.map Grid.ofRows
private theorem box12112_23_gram406_left_eq : splitChild? row12112Orientation.signs box12112_23_gram406_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram406_left := by decide +kernel

private def box12112_23_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram406_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram406_right : Option (Grid 12) := box12112_23_gram406_rightRows.map Grid.ofRows
private theorem box12112_23_gram406_right_eq : splitChild? row12112Orientation.signs box12112_23_gram406_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram406_right := by decide +kernel

private def box12112_23_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram406_left.bind (run row12112Orientation.signs 32 0x92869276928576837283869295828652659882969286928595638652659895636598956365989563659895636532659853989563958293626532926393629286928393628632))).map Grid.toRows)
private def box12112_23_gram407_run0 : Option (Grid 12) := box12112_23_gram407_run0Rows.map Grid.ofRows
private theorem box12112_23_gram407_run0_eq : (box12112_23_gram406_left.bind (run row12112Orientation.signs 32 0x92869276928576837283869295828652659882969286928595638652659895636598956365989563659895636532659853989563958293626532926393629286928393628632)) = box12112_23_gram407_run0 := by decide +kernel

private def box12112_23_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram407_run0.bind (run row12112Orientation.signs 3 0x928692769285))).map Grid.toRows)
private def box12112_23_gram407_run32 : Option (Grid 12) := box12112_23_gram407_run32Rows.map Grid.ofRows
private theorem box12112_23_gram407_run32_eq : (box12112_23_gram407_run0.bind (run row12112Orientation.signs 3 0x928692769285)) = box12112_23_gram407_run32 := by decide +kernel

private theorem box12112_23_gram407_run : box12112_23_gram406_left.bind (run row12112Orientation.signs 35 0x92869276928576837283869295828652659882969286928595638652659895636598956365989563659895636532659853989563958293626532926393629286928393628632) = box12112_23_gram407_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x92869276928576837283869295828652659882969286928595638652659895636598956365989563659895636532659853989563958293626532926393629286928393628632 box12112_23_gram407_run0_eq (box12112_23_gram407_run32_eq)

def box12112_23_gram407 : Tree 12 := .close 35 0x92869276928576837283869295828652659882969286928595638652659895636598956365989563659895636532659853989563958293626532926393629286928393628632
private theorem box12112_23_gram407_checked : box12112_23_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram407_run (by decide +kernel)

private def box12112_23_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram406_right.bind (run row12112Orientation.signs 4 0x9562928393626132))).map Grid.toRows)
private def box12112_23_gram408_run0 : Option (Grid 12) := box12112_23_gram408_run0Rows.map Grid.ofRows
private theorem box12112_23_gram408_run0_eq : (box12112_23_gram406_right.bind (run row12112Orientation.signs 4 0x9562928393626132)) = box12112_23_gram408_run0 := by decide +kernel

private theorem box12112_23_gram408_run : box12112_23_gram406_right.bind (run row12112Orientation.signs 4 0x9562928393626132) = box12112_23_gram408_run0 :=
  box12112_23_gram408_run0_eq

private def box12112_23_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram408_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram408_left : Option (Grid 12) := box12112_23_gram408_leftRows.map Grid.ofRows
private theorem box12112_23_gram408_left_eq : splitChild? row12112Orientation.signs box12112_23_gram408_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram408_left := by decide +kernel

private def box12112_23_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram408_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram408_right : Option (Grid 12) := box12112_23_gram408_rightRows.map Grid.ofRows
private theorem box12112_23_gram408_right_eq : splitChild? row12112Orientation.signs box12112_23_gram408_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram408_right := by decide +kernel

private def box12112_23_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram408_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132))).map Grid.toRows)
private def box12112_23_gram409_run0 : Option (Grid 12) := box12112_23_gram409_run0Rows.map Grid.ofRows
private theorem box12112_23_gram409_run0_eq : (box12112_23_gram408_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132)) = box12112_23_gram409_run0 := by decide +kernel

private theorem box12112_23_gram409_run : box12112_23_gram408_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132) = box12112_23_gram409_run0 :=
  box12112_23_gram409_run0_eq

def box12112_23_gram409 : Tree 12 := .close 17 0x61946482849142515496956386929182936292869285956365825382518286328132
private theorem box12112_23_gram409_checked : box12112_23_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram409_run (by decide +kernel)

private def box12112_23_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram408_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549692864285956395826582518286328132))).map Grid.toRows)
private def box12112_23_gram410_run0 : Option (Grid 12) := box12112_23_gram410_run0Rows.map Grid.ofRows
private theorem box12112_23_gram410_run0_eq : (box12112_23_gram408_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549692864285956395826582518286328132)) = box12112_23_gram410_run0 := by decide +kernel

private theorem box12112_23_gram410_run : box12112_23_gram408_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549692864285956395826582518286328132) = box12112_23_gram410_run0 :=
  box12112_23_gram410_run0_eq

def box12112_23_gram410 : Tree 12 := .close 17 0x61949184645354829182438142518421549692864285956395826582518286328132
private theorem box12112_23_gram410_checked : box12112_23_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram410_run (by decide +kernel)

def box12112_23_gram408 : Tree 12 := .split 4 0x9562928393626132 2 8 (-82972851789727) box12112_23_gram409 box12112_23_gram410
private theorem box12112_23_gram408_checked : box12112_23_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram406_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram408_run box12112_23_gram408_left_eq box12112_23_gram408_right_eq box12112_23_gram409_checked box12112_23_gram410_checked

def box12112_23_gram406 : Tree 12 := .split 14 0x92839362513292714210728353829182516286526532813261322130 3 6 (-64010941841876) box12112_23_gram407 box12112_23_gram408
private theorem box12112_23_gram406_checked : box12112_23_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram406_run box12112_23_gram406_left_eq box12112_23_gram406_right_eq box12112_23_gram407_checked box12112_23_gram408_checked

private def box12112_23_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram405_right.bind (run row12112Orientation.signs 12 0x927190219182713270329271728353828632813280322130))).map Grid.toRows)
private def box12112_23_gram411_run0 : Option (Grid 12) := box12112_23_gram411_run0Rows.map Grid.ofRows
private theorem box12112_23_gram411_run0_eq : (box12112_23_gram405_right.bind (run row12112Orientation.signs 12 0x927190219182713270329271728353828632813280322130)) = box12112_23_gram411_run0 := by decide +kernel

private theorem box12112_23_gram411_run : box12112_23_gram405_right.bind (run row12112Orientation.signs 12 0x927190219182713270329271728353828632813280322130) = box12112_23_gram411_run0 :=
  box12112_23_gram411_run0_eq

private def box12112_23_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram411_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram411_left : Option (Grid 12) := box12112_23_gram411_leftRows.map Grid.ofRows
private theorem box12112_23_gram411_left_eq : splitChild? row12112Orientation.signs box12112_23_gram411_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram411_left := by decide +kernel

private def box12112_23_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram411_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram411_right : Option (Grid 12) := box12112_23_gram411_rightRows.map Grid.ofRows
private theorem box12112_23_gram411_right_eq : splitChild? row12112Orientation.signs box12112_23_gram411_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram411_right := by decide +kernel

private def box12112_23_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram411_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_23_gram412_run0 : Option (Grid 12) := box12112_23_gram412_run0Rows.map Grid.ofRows
private theorem box12112_23_gram412_run0_eq : (box12112_23_gram411_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_23_gram412_run0 := by decide +kernel

private theorem box12112_23_gram412_run : box12112_23_gram411_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_23_gram412_run0 :=
  box12112_23_gram412_run0_eq

def box12112_23_gram412 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_23_gram412_checked : box12112_23_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram412_run (by decide +kernel)

private def box12112_23_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram411_right.bind (run row12112Orientation.signs 26 0x82969285956393628652659853988296928692859563958265829562869093629062927190719286918286329286867365326032))).map Grid.toRows)
private def box12112_23_gram413_run0 : Option (Grid 12) := box12112_23_gram413_run0Rows.map Grid.ofRows
private theorem box12112_23_gram413_run0_eq : (box12112_23_gram411_right.bind (run row12112Orientation.signs 26 0x82969285956393628652659853988296928692859563958265829562869093629062927190719286918286329286867365326032)) = box12112_23_gram413_run0 := by decide +kernel

private theorem box12112_23_gram413_run : box12112_23_gram411_right.bind (run row12112Orientation.signs 26 0x82969285956393628652659853988296928692859563958265829562869093629062927190719286918286329286867365326032) = box12112_23_gram413_run0 :=
  box12112_23_gram413_run0_eq

def box12112_23_gram413 : Tree 12 := .close 26 0x82969285956393628652659853988296928692859563958265829562869093629062927190719286918286329286867365326032
private theorem box12112_23_gram413_checked : box12112_23_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram413_run (by decide +kernel)

def box12112_23_gram411 : Tree 12 := .split 12 0x927190219182713270329271728353828632813280322130 3 6 (-64010941841876) box12112_23_gram412 box12112_23_gram413
private theorem box12112_23_gram411_checked : box12112_23_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram411_run box12112_23_gram411_left_eq box12112_23_gram411_right_eq box12112_23_gram412_checked box12112_23_gram413_checked

def box12112_23_gram405 : Tree 12 := .split 0 0x0 2 3 (73986708795910) box12112_23_gram406 box12112_23_gram411
private theorem box12112_23_gram405_checked : box12112_23_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram399_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram405_run box12112_23_gram405_left_eq box12112_23_gram405_right_eq box12112_23_gram406_checked box12112_23_gram411_checked

def box12112_23_gram399 : Tree 12 := .split 3 0x613072636032 2 8 (-94359057447180) box12112_23_gram400 box12112_23_gram405
private theorem box12112_23_gram399_checked : box12112_23_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram398_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram399_run box12112_23_gram399_left_eq box12112_23_gram399_right_eq box12112_23_gram400_checked box12112_23_gram405_checked

private def box12112_23_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram398_right.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_23_gram414_run0 : Option (Grid 12) := box12112_23_gram414_run0Rows.map Grid.ofRows
private theorem box12112_23_gram414_run0_eq : (box12112_23_gram398_right.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_23_gram414_run0 := by decide +kernel

private theorem box12112_23_gram414_run : box12112_23_gram398_right.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_23_gram414_run0 :=
  box12112_23_gram414_run0_eq

private def box12112_23_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram414_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram414_left : Option (Grid 12) := box12112_23_gram414_leftRows.map Grid.ofRows
private theorem box12112_23_gram414_left_eq : splitChild? row12112Orientation.signs box12112_23_gram414_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram414_left := by decide +kernel

private def box12112_23_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram414_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram414_right : Option (Grid 12) := box12112_23_gram414_rightRows.map Grid.ofRows
private theorem box12112_23_gram414_right_eq : splitChild? row12112Orientation.signs box12112_23_gram414_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram414_right := by decide +kernel

private theorem box12112_23_gram415_run : box12112_23_gram414_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram414_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram414_left

private def box12112_23_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram414_left 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram415_left : Option (Grid 12) := box12112_23_gram415_leftRows.map Grid.ofRows
private theorem box12112_23_gram415_left_eq : splitChild? row12112Orientation.signs box12112_23_gram414_left 0 0 2 3 (73986708795910) false = box12112_23_gram415_left := by decide +kernel

private def box12112_23_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram414_left 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram415_right : Option (Grid 12) := box12112_23_gram415_rightRows.map Grid.ofRows
private theorem box12112_23_gram415_right_eq : splitChild? row12112Orientation.signs box12112_23_gram414_left 0 0 2 3 (73986708795910) true = box12112_23_gram415_right := by decide +kernel

private def box12112_23_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram415_left.bind (run row12112Orientation.signs 8 0x51324210728350635162653261322130))).map Grid.toRows)
private def box12112_23_gram416_run0 : Option (Grid 12) := box12112_23_gram416_run0Rows.map Grid.ofRows
private theorem box12112_23_gram416_run0_eq : (box12112_23_gram415_left.bind (run row12112Orientation.signs 8 0x51324210728350635162653261322130)) = box12112_23_gram416_run0 := by decide +kernel

private theorem box12112_23_gram416_run : box12112_23_gram415_left.bind (run row12112Orientation.signs 8 0x51324210728350635162653261322130) = box12112_23_gram416_run0 :=
  box12112_23_gram416_run0_eq

private def box12112_23_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram416_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram416_left : Option (Grid 12) := box12112_23_gram416_leftRows.map Grid.ofRows
private theorem box12112_23_gram416_left_eq : splitChild? row12112Orientation.signs box12112_23_gram416_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram416_left := by decide +kernel

private def box12112_23_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram416_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram416_right : Option (Grid 12) := box12112_23_gram416_rightRows.map Grid.ofRows
private theorem box12112_23_gram416_right_eq : splitChild? row12112Orientation.signs box12112_23_gram416_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram416_right := by decide +kernel

private def box12112_23_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram416_left.bind (run row12112Orientation.signs 7 0x8163863292718673763265326032))).map Grid.toRows)
private def box12112_23_gram417_run0 : Option (Grid 12) := box12112_23_gram417_run0Rows.map Grid.ofRows
private theorem box12112_23_gram417_run0_eq : (box12112_23_gram416_left.bind (run row12112Orientation.signs 7 0x8163863292718673763265326032)) = box12112_23_gram417_run0 := by decide +kernel

private theorem box12112_23_gram417_run : box12112_23_gram416_left.bind (run row12112Orientation.signs 7 0x8163863292718673763265326032) = box12112_23_gram417_run0 :=
  box12112_23_gram417_run0_eq

private def box12112_23_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram417_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram417_left : Option (Grid 12) := box12112_23_gram417_leftRows.map Grid.ofRows
private theorem box12112_23_gram417_left_eq : splitChild? row12112Orientation.signs box12112_23_gram417_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram417_left := by decide +kernel

private def box12112_23_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram417_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram417_right : Option (Grid 12) := box12112_23_gram417_rightRows.map Grid.ofRows
private theorem box12112_23_gram417_right_eq : splitChild? row12112Orientation.signs box12112_23_gram417_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram417_right := by decide +kernel

private def box12112_23_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram417_left.bind (run row12112Orientation.signs 14 0x82969285956395629362927192867283718365825382918286328132))).map Grid.toRows)
private def box12112_23_gram418_run0 : Option (Grid 12) := box12112_23_gram418_run0Rows.map Grid.ofRows
private theorem box12112_23_gram418_run0_eq : (box12112_23_gram417_left.bind (run row12112Orientation.signs 14 0x82969285956395629362927192867283718365825382918286328132)) = box12112_23_gram418_run0 := by decide +kernel

private theorem box12112_23_gram418_run : box12112_23_gram417_left.bind (run row12112Orientation.signs 14 0x82969285956395629362927192867283718365825382918286328132) = box12112_23_gram418_run0 :=
  box12112_23_gram418_run0_eq

def box12112_23_gram418 : Tree 12 := .close 14 0x82969285956395629362927192867283718365825382918286328132
private theorem box12112_23_gram418_checked : box12112_23_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram418_run (by decide +kernel)

private def box12112_23_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram417_right.bind (run row12112Orientation.signs 32 0x846384928462428142514321869064805496956395828491439190719263918290829362905270329271958692864285728371836582538251825082863281328032))).map Grid.toRows)
private def box12112_23_gram419_run0 : Option (Grid 12) := box12112_23_gram419_run0Rows.map Grid.ofRows
private theorem box12112_23_gram419_run0_eq : (box12112_23_gram417_right.bind (run row12112Orientation.signs 32 0x846384928462428142514321869064805496956395828491439190719263918290829362905270329271958692864285728371836582538251825082863281328032)) = box12112_23_gram419_run0 := by decide +kernel

private def box12112_23_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram419_run0.bind (run row12112Orientation.signs 1 0x8463))).map Grid.toRows)
private def box12112_23_gram419_run32 : Option (Grid 12) := box12112_23_gram419_run32Rows.map Grid.ofRows
private theorem box12112_23_gram419_run32_eq : (box12112_23_gram419_run0.bind (run row12112Orientation.signs 1 0x8463)) = box12112_23_gram419_run32 := by decide +kernel

private theorem box12112_23_gram419_run : box12112_23_gram417_right.bind (run row12112Orientation.signs 33 0x846384928462428142514321869064805496956395828491439190719263918290829362905270329271958692864285728371836582538251825082863281328032) = box12112_23_gram419_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x846384928462428142514321869064805496956395828491439190719263918290829362905270329271958692864285728371836582538251825082863281328032 box12112_23_gram419_run0_eq (box12112_23_gram419_run32_eq)

def box12112_23_gram419 : Tree 12 := .close 33 0x846384928462428142514321869064805496956395828491439190719263918290829362905270329271958692864285728371836582538251825082863281328032
private theorem box12112_23_gram419_checked : box12112_23_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram417_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram419_run (by decide +kernel)

def box12112_23_gram417 : Tree 12 := .split 7 0x8163863292718673763265326032 2 8 (-105745263104633) box12112_23_gram418 box12112_23_gram419
private theorem box12112_23_gram417_checked : box12112_23_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram417_run box12112_23_gram417_left_eq box12112_23_gram417_right_eq box12112_23_gram418_checked box12112_23_gram419_checked

private def box12112_23_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram416_right.bind (run row12112Orientation.signs 6 0x816386328673763261326032))).map Grid.toRows)
private def box12112_23_gram420_run0 : Option (Grid 12) := box12112_23_gram420_run0Rows.map Grid.ofRows
private theorem box12112_23_gram420_run0_eq : (box12112_23_gram416_right.bind (run row12112Orientation.signs 6 0x816386328673763261326032)) = box12112_23_gram420_run0 := by decide +kernel

private theorem box12112_23_gram420_run : box12112_23_gram416_right.bind (run row12112Orientation.signs 6 0x816386328673763261326032) = box12112_23_gram420_run0 :=
  box12112_23_gram420_run0_eq

private def box12112_23_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram420_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram420_left : Option (Grid 12) := box12112_23_gram420_leftRows.map Grid.ofRows
private theorem box12112_23_gram420_left_eq : splitChild? row12112Orientation.signs box12112_23_gram420_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram420_left := by decide +kernel

private def box12112_23_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram420_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram420_right : Option (Grid 12) := box12112_23_gram420_rightRows.map Grid.ofRows
private theorem box12112_23_gram420_right_eq : splitChild? row12112Orientation.signs box12112_23_gram420_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram420_right := by decide +kernel

private def box12112_23_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram420_left.bind (run row12112Orientation.signs 30 0x864186908490649064808196908661948063408186906480806386929052849192719071958291829052713270325032927192867283508286328132))).map Grid.toRows)
private def box12112_23_gram421_run0 : Option (Grid 12) := box12112_23_gram421_run0Rows.map Grid.ofRows
private theorem box12112_23_gram421_run0_eq : (box12112_23_gram420_left.bind (run row12112Orientation.signs 30 0x864186908490649064808196908661948063408186906480806386929052849192719071958291829052713270325032927192867283508286328132)) = box12112_23_gram421_run0 := by decide +kernel

private theorem box12112_23_gram421_run : box12112_23_gram420_left.bind (run row12112Orientation.signs 30 0x864186908490649064808196908661948063408186906480806386929052849192719071958291829052713270325032927192867283508286328132) = box12112_23_gram421_run0 :=
  box12112_23_gram421_run0_eq

def box12112_23_gram421 : Tree 12 := .close 30 0x864186908490649064808196908661948063408186906480806386929052849192719071958291829052713270325032927192867283508286328132
private theorem box12112_23_gram421_checked : box12112_23_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram420_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram421_run (by decide +kernel)

private def box12112_23_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram420_right.bind (run row12112Orientation.signs 31 0x61a4a6b3a653a132a3b6a653a321a3b7a285b372a352a821a285b263b372a821b263b372a251a194b26391829286b3767683728365825382518286328132))).map Grid.toRows)
private def box12112_23_gram422_run0 : Option (Grid 12) := box12112_23_gram422_run0Rows.map Grid.ofRows
private theorem box12112_23_gram422_run0_eq : (box12112_23_gram420_right.bind (run row12112Orientation.signs 31 0x61a4a6b3a653a132a3b6a653a321a3b7a285b372a352a821a285b263b372a821b263b372a251a194b26391829286b3767683728365825382518286328132)) = box12112_23_gram422_run0 := by decide +kernel

private theorem box12112_23_gram422_run : box12112_23_gram420_right.bind (run row12112Orientation.signs 31 0x61a4a6b3a653a132a3b6a653a321a3b7a285b372a352a821a285b263b372a821b263b372a251a194b26391829286b3767683728365825382518286328132) = box12112_23_gram422_run0 :=
  box12112_23_gram422_run0_eq

def box12112_23_gram422 : Tree 12 := .close 31 0x61a4a6b3a653a132a3b6a653a321a3b7a285b372a352a821a285b263b372a821b263b372a251a194b26391829286b3767683728365825382518286328132
private theorem box12112_23_gram422_checked : box12112_23_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram420_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram422_run (by decide +kernel)

def box12112_23_gram420 : Tree 12 := .split 6 0x816386328673763261326032 2 8 (-105745263104633) box12112_23_gram421 box12112_23_gram422
private theorem box12112_23_gram420_checked : box12112_23_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram420_run box12112_23_gram420_left_eq box12112_23_gram420_right_eq box12112_23_gram421_checked box12112_23_gram422_checked

def box12112_23_gram416 : Tree 12 := .split 8 0x51324210728350635162653261322130 3 6 (-40338589158086) box12112_23_gram417 box12112_23_gram420
private theorem box12112_23_gram416_checked : box12112_23_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram415_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram416_run box12112_23_gram416_left_eq box12112_23_gram416_right_eq box12112_23_gram417_checked box12112_23_gram420_checked

private def box12112_23_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram415_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130))).map Grid.toRows)
private def box12112_23_gram423_run0 : Option (Grid 12) := box12112_23_gram423_run0Rows.map Grid.ofRows
private theorem box12112_23_gram423_run0_eq : (box12112_23_gram415_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130)) = box12112_23_gram423_run0 := by decide +kernel

private theorem box12112_23_gram423_run : box12112_23_gram415_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130) = box12112_23_gram423_run0 :=
  box12112_23_gram423_run0_eq

private def box12112_23_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram423_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram423_left : Option (Grid 12) := box12112_23_gram423_leftRows.map Grid.ofRows
private theorem box12112_23_gram423_left_eq : splitChild? row12112Orientation.signs box12112_23_gram423_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram423_left := by decide +kernel

private def box12112_23_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram423_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram423_right : Option (Grid 12) := box12112_23_gram423_rightRows.map Grid.ofRows
private theorem box12112_23_gram423_right_eq : splitChild? row12112Orientation.signs box12112_23_gram423_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram423_right := by decide +kernel

private def box12112_23_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram423_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_23_gram424_run0 : Option (Grid 12) := box12112_23_gram424_run0Rows.map Grid.ofRows
private theorem box12112_23_gram424_run0_eq : (box12112_23_gram423_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_23_gram424_run0 := by decide +kernel

private theorem box12112_23_gram424_run : box12112_23_gram423_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_23_gram424_run0 :=
  box12112_23_gram424_run0_eq

def box12112_23_gram424 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_23_gram424_checked : box12112_23_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram424_run (by decide +kernel)

private def box12112_23_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram423_right.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_23_gram425_run0 : Option (Grid 12) := box12112_23_gram425_run0Rows.map Grid.ofRows
private theorem box12112_23_gram425_run0_eq : (box12112_23_gram423_right.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_23_gram425_run0 := by decide +kernel

private theorem box12112_23_gram425_run : box12112_23_gram423_right.bind (run row12112Orientation.signs 2 0x86736032) = box12112_23_gram425_run0 :=
  box12112_23_gram425_run0_eq

private def box12112_23_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram425_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram425_left : Option (Grid 12) := box12112_23_gram425_leftRows.map Grid.ofRows
private theorem box12112_23_gram425_left_eq : splitChild? row12112Orientation.signs box12112_23_gram425_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram425_left := by decide +kernel

private def box12112_23_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram425_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram425_right : Option (Grid 12) := box12112_23_gram425_rightRows.map Grid.ofRows
private theorem box12112_23_gram425_right_eq : splitChild? row12112Orientation.signs box12112_23_gram425_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram425_right := by decide +kernel

private def box12112_23_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram425_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_23_gram426_run0 : Option (Grid 12) := box12112_23_gram426_run0Rows.map Grid.ofRows
private theorem box12112_23_gram426_run0_eq : (box12112_23_gram425_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_23_gram426_run0 := by decide +kernel

private theorem box12112_23_gram426_run : box12112_23_gram425_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_23_gram426_run0 :=
  box12112_23_gram426_run0_eq

def box12112_23_gram426 : Tree 12 := .close 2 0x82968632
private theorem box12112_23_gram426_checked : box12112_23_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram425_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram426_run (by decide +kernel)

private def box12112_23_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram425_right.bind (run row12112Orientation.signs 23 0x98628652869065988296928690738063956293628632927190719183867393629062763265327132703292867283))).map Grid.toRows)
private def box12112_23_gram427_run0 : Option (Grid 12) := box12112_23_gram427_run0Rows.map Grid.ofRows
private theorem box12112_23_gram427_run0_eq : (box12112_23_gram425_right.bind (run row12112Orientation.signs 23 0x98628652869065988296928690738063956293628632927190719183867393629062763265327132703292867283)) = box12112_23_gram427_run0 := by decide +kernel

private theorem box12112_23_gram427_run : box12112_23_gram425_right.bind (run row12112Orientation.signs 23 0x98628652869065988296928690738063956293628632927190719183867393629062763265327132703292867283) = box12112_23_gram427_run0 :=
  box12112_23_gram427_run0_eq

def box12112_23_gram427 : Tree 12 := .close 23 0x98628652869065988296928690738063956293628632927190719183867393629062763265327132703292867283
private theorem box12112_23_gram427_checked : box12112_23_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram427_run (by decide +kernel)

def box12112_23_gram425 : Tree 12 := .split 2 0x86736032 2 8 (-105745263104633) box12112_23_gram426 box12112_23_gram427
private theorem box12112_23_gram425_checked : box12112_23_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram423_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram425_run box12112_23_gram425_left_eq box12112_23_gram425_right_eq box12112_23_gram426_checked box12112_23_gram427_checked

def box12112_23_gram423 : Tree 12 := .split 8 0x92719183936292717283863281322130 3 6 (-40338589158086) box12112_23_gram424 box12112_23_gram425
private theorem box12112_23_gram423_checked : box12112_23_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram423_run box12112_23_gram423_left_eq box12112_23_gram423_right_eq box12112_23_gram424_checked box12112_23_gram425_checked

def box12112_23_gram415 : Tree 12 := .split 0 0x0 2 3 (73986708795910) box12112_23_gram416 box12112_23_gram423
private theorem box12112_23_gram415_checked : box12112_23_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram414_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram415_run box12112_23_gram415_left_eq box12112_23_gram415_right_eq box12112_23_gram416_checked box12112_23_gram423_checked

private def box12112_23_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram414_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram428_run0 : Option (Grid 12) := box12112_23_gram428_run0Rows.map Grid.ofRows
private theorem box12112_23_gram428_run0_eq : (box12112_23_gram414_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram428_run0 := by decide +kernel

private theorem box12112_23_gram428_run : box12112_23_gram414_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram428_run0 :=
  box12112_23_gram428_run0_eq

private def box12112_23_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram428_run0 0 0 2 3 (73986708795910) false).map Grid.toRows)
private def box12112_23_gram428_left : Option (Grid 12) := box12112_23_gram428_leftRows.map Grid.ofRows
private theorem box12112_23_gram428_left_eq : splitChild? row12112Orientation.signs box12112_23_gram428_run0 0 0 2 3 (73986708795910) false = box12112_23_gram428_left := by decide +kernel

private def box12112_23_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram428_run0 0 0 2 3 (73986708795910) true).map Grid.toRows)
private def box12112_23_gram428_right : Option (Grid 12) := box12112_23_gram428_rightRows.map Grid.ofRows
private theorem box12112_23_gram428_right_eq : splitChild? row12112Orientation.signs box12112_23_gram428_run0 0 0 2 3 (73986708795910) true = box12112_23_gram428_right := by decide +kernel

private def box12112_23_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram428_left.bind (run row12112Orientation.signs 12 0x928393625132927142107283b16251628652653261322130))).map Grid.toRows)
private def box12112_23_gram429_run0 : Option (Grid 12) := box12112_23_gram429_run0Rows.map Grid.ofRows
private theorem box12112_23_gram429_run0_eq : (box12112_23_gram428_left.bind (run row12112Orientation.signs 12 0x928393625132927142107283b16251628652653261322130)) = box12112_23_gram429_run0 := by decide +kernel

private theorem box12112_23_gram429_run : box12112_23_gram428_left.bind (run row12112Orientation.signs 12 0x928393625132927142107283b16251628652653261322130) = box12112_23_gram429_run0 :=
  box12112_23_gram429_run0_eq

private def box12112_23_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram429_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram429_left : Option (Grid 12) := box12112_23_gram429_leftRows.map Grid.ofRows
private theorem box12112_23_gram429_left_eq : splitChild? row12112Orientation.signs box12112_23_gram429_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram429_left := by decide +kernel

private def box12112_23_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram429_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram429_right : Option (Grid 12) := box12112_23_gram429_rightRows.map Grid.ofRows
private theorem box12112_23_gram429_right_eq : splitChild? row12112Orientation.signs box12112_23_gram429_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram429_right := by decide +kernel

private def box12112_23_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram429_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_23_gram430_run0 : Option (Grid 12) := box12112_23_gram430_run0Rows.map Grid.ofRows
private theorem box12112_23_gram430_run0_eq : (box12112_23_gram429_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_23_gram430_run0 := by decide +kernel

private theorem box12112_23_gram430_run : box12112_23_gram429_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_23_gram430_run0 :=
  box12112_23_gram430_run0_eq

private def box12112_23_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram430_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram430_left : Option (Grid 12) := box12112_23_gram430_leftRows.map Grid.ofRows
private theorem box12112_23_gram430_left_eq : splitChild? row12112Orientation.signs box12112_23_gram430_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram430_left := by decide +kernel

private def box12112_23_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram430_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram430_right : Option (Grid 12) := box12112_23_gram430_rightRows.map Grid.ofRows
private theorem box12112_23_gram430_right_eq : splitChild? row12112Orientation.signs box12112_23_gram430_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram430_right := by decide +kernel

private def box12112_23_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram430_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132))).map Grid.toRows)
private def box12112_23_gram431_run0 : Option (Grid 12) := box12112_23_gram431_run0Rows.map Grid.ofRows
private theorem box12112_23_gram431_run0_eq : (box12112_23_gram430_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132)) = box12112_23_gram431_run0 := by decide +kernel

private theorem box12112_23_gram431_run : box12112_23_gram430_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132) = box12112_23_gram431_run0 :=
  box12112_23_gram431_run0_eq

def box12112_23_gram431 : Tree 12 := .close 12 0x864242818431432143104210408184919182928686328132
private theorem box12112_23_gram431_checked : box12112_23_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram431_run (by decide +kernel)

private def box12112_23_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram430_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132))).map Grid.toRows)
private def box12112_23_gram432_run0 : Option (Grid 12) := box12112_23_gram432_run0Rows.map Grid.ofRows
private theorem box12112_23_gram432_run0_eq : (box12112_23_gram430_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132)) = box12112_23_gram432_run0 := by decide +kernel

private theorem box12112_23_gram432_run : box12112_23_gram430_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132) = box12112_23_gram432_run0 :=
  box12112_23_gram432_run0_eq

def box12112_23_gram432 : Tree 12 := .close 17 0x61949184645354824381425184215496428595639582658253829182518286328132
private theorem box12112_23_gram432_checked : box12112_23_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram432_run (by decide +kernel)

def box12112_23_gram430 : Tree 12 := .split 2 0x65326132 2 8 (-82972851789727) box12112_23_gram431 box12112_23_gram432
private theorem box12112_23_gram430_checked : box12112_23_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram430_run box12112_23_gram430_left_eq box12112_23_gram430_right_eq box12112_23_gram431_checked box12112_23_gram432_checked

private def box12112_23_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram429_right.bind (run row12112Orientation.signs 32 0x928676b38673b263b38776b3b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b27676838632))).map Grid.toRows)
private def box12112_23_gram433_run0 : Option (Grid 12) := box12112_23_gram433_run0Rows.map Grid.ofRows
private theorem box12112_23_gram433_run0_eq : (box12112_23_gram429_right.bind (run row12112Orientation.signs 32 0x928676b38673b263b38776b3b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b27676838632)) = box12112_23_gram433_run0 := by decide +kernel

private def box12112_23_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram433_run0.bind (run row12112Orientation.signs 8 0x928676b38673b263b38776b3b873b832))).map Grid.toRows)
private def box12112_23_gram433_run32 : Option (Grid 12) := box12112_23_gram433_run32Rows.map Grid.ofRows
private theorem box12112_23_gram433_run32_eq : (box12112_23_gram433_run0.bind (run row12112Orientation.signs 8 0x928676b38673b263b38776b3b873b832)) = box12112_23_gram433_run32 := by decide +kernel

private theorem box12112_23_gram433_run : box12112_23_gram429_right.bind (run row12112Orientation.signs 40 0x928676b38673b263b38776b3b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b27676838632) = box12112_23_gram433_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x928676b38673b263b38776b3b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b27676838632 box12112_23_gram433_run0_eq (box12112_23_gram433_run32_eq)

private def box12112_23_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram433_run32 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram433_left : Option (Grid 12) := box12112_23_gram433_leftRows.map Grid.ofRows
private theorem box12112_23_gram433_left_eq : splitChild? row12112Orientation.signs box12112_23_gram433_run32 0 0 2 8 (-82972851789727) false = box12112_23_gram433_left := by decide +kernel

private def box12112_23_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram433_run32 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram433_right : Option (Grid 12) := box12112_23_gram433_rightRows.map Grid.ofRows
private theorem box12112_23_gram433_right_eq : splitChild? row12112Orientation.signs box12112_23_gram433_run32 0 0 2 8 (-82972851789727) true = box12112_23_gram433_right := by decide +kernel

private def box12112_23_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram433_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563a1829182b132a251b3879286a8b5a1948673b5636582538291825182b8328132))).map Grid.toRows)
private def box12112_23_gram434_run0 : Option (Grid 12) := box12112_23_gram434_run0Rows.map Grid.ofRows
private theorem box12112_23_gram434_run0_eq : (box12112_23_gram433_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563a1829182b132a251b3879286a8b5a1948673b5636582538291825182b8328132)) = box12112_23_gram434_run0 := by decide +kernel

private theorem box12112_23_gram434_run : box12112_23_gram433_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563a1829182b132a251b3879286a8b5a1948673b5636582538291825182b8328132) = box12112_23_gram434_run0 :=
  box12112_23_gram434_run0_eq

def box12112_23_gram434 : Tree 12 := .close 20 0x51bab1a5a194b563a1829182b132a251b3879286a8b5a1948673b5636582538291825182b8328132
private theorem box12112_23_gram434_checked : box12112_23_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram434_run (by decide +kernel)

private def box12112_23_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram433_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_23_gram435_run0 : Option (Grid 12) := box12112_23_gram435_run0Rows.map Grid.ofRows
private theorem box12112_23_gram435_run0_eq : (box12112_23_gram433_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_23_gram435_run0 := by decide +kernel

private theorem box12112_23_gram435_run : box12112_23_gram433_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_23_gram435_run0 :=
  box12112_23_gram435_run0_eq

def box12112_23_gram435 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_23_gram435_checked : box12112_23_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram435_run (by decide +kernel)

def box12112_23_gram433 : Tree 12 := .split 40 0x928676b38673b263b38776b3b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b27676838632 2 8 (-82972851789727) box12112_23_gram434 box12112_23_gram435
private theorem box12112_23_gram433_checked : box12112_23_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram433_run box12112_23_gram433_left_eq box12112_23_gram433_right_eq box12112_23_gram434_checked box12112_23_gram435_checked

def box12112_23_gram429 : Tree 12 := .split 12 0x928393625132927142107283b16251628652653261322130 3 6 (-40338589158086) box12112_23_gram430 box12112_23_gram433
private theorem box12112_23_gram429_checked : box12112_23_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram428_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram429_run box12112_23_gram429_left_eq box12112_23_gram429_right_eq box12112_23_gram430_checked box12112_23_gram433_checked

private def box12112_23_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram428_right.bind (run row12112Orientation.signs 8 0x70325120421072835063538265322130))).map Grid.toRows)
private def box12112_23_gram436_run0 : Option (Grid 12) := box12112_23_gram436_run0Rows.map Grid.ofRows
private theorem box12112_23_gram436_run0_eq : (box12112_23_gram428_right.bind (run row12112Orientation.signs 8 0x70325120421072835063538265322130)) = box12112_23_gram436_run0 := by decide +kernel

private theorem box12112_23_gram436_run : box12112_23_gram428_right.bind (run row12112Orientation.signs 8 0x70325120421072835063538265322130) = box12112_23_gram436_run0 :=
  box12112_23_gram436_run0_eq

private def box12112_23_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram436_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram436_left : Option (Grid 12) := box12112_23_gram436_leftRows.map Grid.ofRows
private theorem box12112_23_gram436_left_eq : splitChild? row12112Orientation.signs box12112_23_gram436_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram436_left := by decide +kernel

private def box12112_23_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram436_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram436_right : Option (Grid 12) := box12112_23_gram436_rightRows.map Grid.ofRows
private theorem box12112_23_gram436_right_eq : splitChild? row12112Orientation.signs box12112_23_gram436_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram436_right := by decide +kernel

private def box12112_23_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram436_left.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_23_gram437_run0 : Option (Grid 12) := box12112_23_gram437_run0Rows.map Grid.ofRows
private theorem box12112_23_gram437_run0_eq : (box12112_23_gram436_left.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_23_gram437_run0 := by decide +kernel

private theorem box12112_23_gram437_run : box12112_23_gram436_left.bind (run row12112Orientation.signs 2 0x86736132) = box12112_23_gram437_run0 :=
  box12112_23_gram437_run0_eq

private def box12112_23_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram437_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram437_left : Option (Grid 12) := box12112_23_gram437_leftRows.map Grid.ofRows
private theorem box12112_23_gram437_left_eq : splitChild? row12112Orientation.signs box12112_23_gram437_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram437_left := by decide +kernel

private def box12112_23_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram437_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram437_right : Option (Grid 12) := box12112_23_gram437_rightRows.map Grid.ofRows
private theorem box12112_23_gram437_right_eq : splitChild? row12112Orientation.signs box12112_23_gram437_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram437_right := by decide +kernel

private def box12112_23_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram437_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_23_gram438_run0 : Option (Grid 12) := box12112_23_gram438_run0Rows.map Grid.ofRows
private theorem box12112_23_gram438_run0_eq : (box12112_23_gram437_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132)) = box12112_23_gram438_run0 := by decide +kernel

private theorem box12112_23_gram438_run : box12112_23_gram437_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132) = box12112_23_gram438_run0 :=
  box12112_23_gram438_run0_eq

def box12112_23_gram438 : Tree 12 := .close 13 0x6321619881968692918292716198928672837183918286328132
private theorem box12112_23_gram438_checked : box12112_23_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram438_run (by decide +kernel)

private def box12112_23_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram437_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_23_gram439_run0 : Option (Grid 12) := box12112_23_gram439_run0Rows.map Grid.ofRows
private theorem box12112_23_gram439_run0_eq : (box12112_23_gram437_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_23_gram439_run0 := by decide +kernel

private theorem box12112_23_gram439_run : box12112_23_gram437_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_23_gram439_run0 :=
  box12112_23_gram439_run0_eq

def box12112_23_gram439 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_23_gram439_checked : box12112_23_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram437_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram439_run (by decide +kernel)

def box12112_23_gram437 : Tree 12 := .split 2 0x86736132 2 8 (-82972851789727) box12112_23_gram438 box12112_23_gram439
private theorem box12112_23_gram437_checked : box12112_23_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram437_run box12112_23_gram437_left_eq box12112_23_gram437_right_eq box12112_23_gram438_checked box12112_23_gram439_checked

private def box12112_23_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram436_right.bind (run row12112Orientation.signs 5 0x92718652653261326032))).map Grid.toRows)
private def box12112_23_gram440_run0 : Option (Grid 12) := box12112_23_gram440_run0Rows.map Grid.ofRows
private theorem box12112_23_gram440_run0_eq : (box12112_23_gram436_right.bind (run row12112Orientation.signs 5 0x92718652653261326032)) = box12112_23_gram440_run0 := by decide +kernel

private theorem box12112_23_gram440_run : box12112_23_gram436_right.bind (run row12112Orientation.signs 5 0x92718652653261326032) = box12112_23_gram440_run0 :=
  box12112_23_gram440_run0_eq

private def box12112_23_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram440_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram440_left : Option (Grid 12) := box12112_23_gram440_leftRows.map Grid.ofRows
private theorem box12112_23_gram440_left_eq : splitChild? row12112Orientation.signs box12112_23_gram440_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram440_left := by decide +kernel

private def box12112_23_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram440_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram440_right : Option (Grid 12) := box12112_23_gram440_rightRows.map Grid.ofRows
private theorem box12112_23_gram440_right_eq : splitChild? row12112Orientation.signs box12112_23_gram440_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram440_right := by decide +kernel

private def box12112_23_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram440_left.bind (run row12112Orientation.signs 30 0x864242814251864164805496429692866194648365829562849143918690918290829362906292719071902192867283718391825182863281328032))).map Grid.toRows)
private def box12112_23_gram441_run0 : Option (Grid 12) := box12112_23_gram441_run0Rows.map Grid.ofRows
private theorem box12112_23_gram441_run0_eq : (box12112_23_gram440_left.bind (run row12112Orientation.signs 30 0x864242814251864164805496429692866194648365829562849143918690918290829362906292719071902192867283718391825182863281328032)) = box12112_23_gram441_run0 := by decide +kernel

private theorem box12112_23_gram441_run : box12112_23_gram440_left.bind (run row12112Orientation.signs 30 0x864242814251864164805496429692866194648365829562849143918690918290829362906292719071902192867283718391825182863281328032) = box12112_23_gram441_run0 :=
  box12112_23_gram441_run0_eq

def box12112_23_gram441 : Tree 12 := .close 30 0x864242814251864164805496429692866194648365829562849143918690918290829362906292719071902192867283718391825182863281328032
private theorem box12112_23_gram441_checked : box12112_23_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram441_run (by decide +kernel)

private def box12112_23_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram440_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_23_gram442_run0 : Option (Grid 12) := box12112_23_gram442_run0Rows.map Grid.ofRows
private theorem box12112_23_gram442_run0_eq : (box12112_23_gram440_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_23_gram442_run0 := by decide +kernel

private theorem box12112_23_gram442_run : box12112_23_gram440_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_23_gram442_run0 :=
  box12112_23_gram442_run0_eq

def box12112_23_gram442 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_23_gram442_checked : box12112_23_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram442_run (by decide +kernel)

def box12112_23_gram440 : Tree 12 := .split 5 0x92718652653261326032 2 8 (-82972851789727) box12112_23_gram441 box12112_23_gram442
private theorem box12112_23_gram440_checked : box12112_23_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram440_run box12112_23_gram440_left_eq box12112_23_gram440_right_eq box12112_23_gram441_checked box12112_23_gram442_checked

def box12112_23_gram436 : Tree 12 := .split 8 0x70325120421072835063538265322130 3 6 (-40338589158086) box12112_23_gram437 box12112_23_gram440
private theorem box12112_23_gram436_checked : box12112_23_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram428_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram436_run box12112_23_gram436_left_eq box12112_23_gram436_right_eq box12112_23_gram437_checked box12112_23_gram440_checked

def box12112_23_gram428 : Tree 12 := .split 1 0x4285 2 3 (73986708795910) box12112_23_gram429 box12112_23_gram436
private theorem box12112_23_gram428_checked : box12112_23_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram414_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram428_run box12112_23_gram428_left_eq box12112_23_gram428_right_eq box12112_23_gram429_checked box12112_23_gram436_checked

def box12112_23_gram414 : Tree 12 := .split 3 0x613072636032 2 8 (-94359057447180) box12112_23_gram415 box12112_23_gram428
private theorem box12112_23_gram414_checked : box12112_23_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram414_run box12112_23_gram414_left_eq box12112_23_gram414_right_eq box12112_23_gram415_checked box12112_23_gram428_checked

def box12112_23_gram398 : Tree 12 := .split 0 0x0 3 6 (-52174765499981) box12112_23_gram399 box12112_23_gram414
theorem box12112_23_gram398_checked : box12112_23_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram398_run box12112_23_gram398_left_eq box12112_23_gram398_right_eq box12112_23_gram399_checked box12112_23_gram414_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
