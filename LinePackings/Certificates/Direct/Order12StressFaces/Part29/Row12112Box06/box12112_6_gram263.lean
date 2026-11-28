module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram191_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_6_gram263_run0 : Option (Grid 12) := box12112_6_gram263_run0Rows.map Grid.ofRows
private theorem box12112_6_gram263_run0_eq : (box12112_6_gram191_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130)) = box12112_6_gram263_run0 := by decide +kernel

private theorem box12112_6_gram263_run : box12112_6_gram191_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130) = box12112_6_gram263_run0 :=
  box12112_6_gram263_run0_eq

private def box12112_6_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram263_run0 0 0 3 6 (-36399850826774) false).map Grid.toRows)
private def box12112_6_gram263_left : Option (Grid 12) := box12112_6_gram263_leftRows.map Grid.ofRows
private theorem box12112_6_gram263_left_eq : splitChild? row12112Orientation.signs box12112_6_gram263_run0 0 0 3 6 (-36399850826774) false = box12112_6_gram263_left := by decide +kernel

private def box12112_6_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram263_run0 0 0 3 6 (-36399850826774) true).map Grid.toRows)
private def box12112_6_gram263_right : Option (Grid 12) := box12112_6_gram263_rightRows.map Grid.ofRows
private theorem box12112_6_gram263_right_eq : splitChild? row12112Orientation.signs box12112_6_gram263_run0 0 0 3 6 (-36399850826774) true = box12112_6_gram263_right := by decide +kernel

private theorem box12112_6_gram264_run : box12112_6_gram263_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram263_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram263_left

private def box12112_6_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram263_left 0 0 2 8 (-63891426070676) false).map Grid.toRows)
private def box12112_6_gram264_left : Option (Grid 12) := box12112_6_gram264_leftRows.map Grid.ofRows
private theorem box12112_6_gram264_left_eq : splitChild? row12112Orientation.signs box12112_6_gram263_left 0 0 2 8 (-63891426070676) false = box12112_6_gram264_left := by decide +kernel

private def box12112_6_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram263_left 0 0 2 8 (-63891426070676) true).map Grid.toRows)
private def box12112_6_gram264_right : Option (Grid 12) := box12112_6_gram264_rightRows.map Grid.ofRows
private theorem box12112_6_gram264_right_eq : splitChild? row12112Orientation.signs box12112_6_gram263_left 0 0 2 8 (-63891426070676) true = box12112_6_gram264_right := by decide +kernel

private def box12112_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram264_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_6_gram265_run0 : Option (Grid 12) := box12112_6_gram265_run0Rows.map Grid.ofRows
private theorem box12112_6_gram265_run0_eq : (box12112_6_gram264_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_6_gram265_run0 := by decide +kernel

private theorem box12112_6_gram265_run : box12112_6_gram264_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_6_gram265_run0 :=
  box12112_6_gram265_run0_eq

private def box12112_6_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram265_run0 0 0 3 6 (-60528301933491) false).map Grid.toRows)
private def box12112_6_gram265_left : Option (Grid 12) := box12112_6_gram265_leftRows.map Grid.ofRows
private theorem box12112_6_gram265_left_eq : splitChild? row12112Orientation.signs box12112_6_gram265_run0 0 0 3 6 (-60528301933491) false = box12112_6_gram265_left := by decide +kernel

private def box12112_6_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram265_run0 0 0 3 6 (-60528301933491) true).map Grid.toRows)
private def box12112_6_gram265_right : Option (Grid 12) := box12112_6_gram265_rightRows.map Grid.ofRows
private theorem box12112_6_gram265_right_eq : splitChild? row12112Orientation.signs box12112_6_gram265_run0 0 0 3 6 (-60528301933491) true = box12112_6_gram265_right := by decide +kernel

private def box12112_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram265_left.bind (run row12112Orientation.signs 10 0x9865658295628652659882969285956286326532))).map Grid.toRows)
private def box12112_6_gram266_run0 : Option (Grid 12) := box12112_6_gram266_run0Rows.map Grid.ofRows
private theorem box12112_6_gram266_run0_eq : (box12112_6_gram265_left.bind (run row12112Orientation.signs 10 0x9865658295628652659882969285956286326532)) = box12112_6_gram266_run0 := by decide +kernel

private theorem box12112_6_gram266_run : box12112_6_gram265_left.bind (run row12112Orientation.signs 10 0x9865658295628652659882969285956286326532) = box12112_6_gram266_run0 :=
  box12112_6_gram266_run0_eq

def box12112_6_gram266 : Tree 12 := .close 10 0x9865658295628652659882969285956286326532
private theorem box12112_6_gram266_checked : box12112_6_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram266_run (by decide +kernel)

private def box12112_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram265_right.bind (run row12112Orientation.signs 2 0x95626532))).map Grid.toRows)
private def box12112_6_gram267_run0 : Option (Grid 12) := box12112_6_gram267_run0Rows.map Grid.ofRows
private theorem box12112_6_gram267_run0_eq : (box12112_6_gram265_right.bind (run row12112Orientation.signs 2 0x95626532)) = box12112_6_gram267_run0 := by decide +kernel

private theorem box12112_6_gram267_run : box12112_6_gram265_right.bind (run row12112Orientation.signs 2 0x95626532) = box12112_6_gram267_run0 :=
  box12112_6_gram267_run0_eq

private def box12112_6_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram267_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram267_left : Option (Grid 12) := box12112_6_gram267_leftRows.map Grid.ofRows
private theorem box12112_6_gram267_left_eq : splitChild? row12112Orientation.signs box12112_6_gram267_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram267_left := by decide +kernel

private def box12112_6_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram267_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram267_right : Option (Grid 12) := box12112_6_gram267_rightRows.map Grid.ofRows
private theorem box12112_6_gram267_right_eq : splitChild? row12112Orientation.signs box12112_6_gram267_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram267_right := by decide +kernel

private def box12112_6_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram267_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_6_gram268_run0 : Option (Grid 12) := box12112_6_gram268_run0Rows.map Grid.ofRows
private theorem box12112_6_gram268_run0_eq : (box12112_6_gram267_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_6_gram268_run0 := by decide +kernel

private theorem box12112_6_gram268_run : box12112_6_gram267_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_6_gram268_run0 :=
  box12112_6_gram268_run0_eq

def box12112_6_gram268 : Tree 12 := .close 3 0x829692858632
private theorem box12112_6_gram268_checked : box12112_6_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram268_run (by decide +kernel)

private def box12112_6_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram267_right.bind (run row12112Orientation.signs 10 0x9271907191828652703290217283718381328032))).map Grid.toRows)
private def box12112_6_gram269_run0 : Option (Grid 12) := box12112_6_gram269_run0Rows.map Grid.ofRows
private theorem box12112_6_gram269_run0_eq : (box12112_6_gram267_right.bind (run row12112Orientation.signs 10 0x9271907191828652703290217283718381328032)) = box12112_6_gram269_run0 := by decide +kernel

private theorem box12112_6_gram269_run : box12112_6_gram267_right.bind (run row12112Orientation.signs 10 0x9271907191828652703290217283718381328032) = box12112_6_gram269_run0 :=
  box12112_6_gram269_run0_eq

private def box12112_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram269_run0 0 0 3 6 (-48464076380133) false).map Grid.toRows)
private def box12112_6_gram269_left : Option (Grid 12) := box12112_6_gram269_leftRows.map Grid.ofRows
private theorem box12112_6_gram269_left_eq : splitChild? row12112Orientation.signs box12112_6_gram269_run0 0 0 3 6 (-48464076380133) false = box12112_6_gram269_left := by decide +kernel

private def box12112_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram269_run0 0 0 3 6 (-48464076380133) true).map Grid.toRows)
private def box12112_6_gram269_right : Option (Grid 12) := box12112_6_gram269_rightRows.map Grid.ofRows
private theorem box12112_6_gram269_right_eq : splitChild? row12112Orientation.signs box12112_6_gram269_run0 0 0 3 6 (-48464076380133) true = box12112_6_gram269_right := by decide +kernel

private def box12112_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram269_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_6_gram270_run0 : Option (Grid 12) := box12112_6_gram270_run0Rows.map Grid.ofRows
private theorem box12112_6_gram270_run0_eq : (box12112_6_gram269_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_6_gram270_run0 := by decide +kernel

private theorem box12112_6_gram270_run : box12112_6_gram269_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_6_gram270_run0 :=
  box12112_6_gram270_run0_eq

def box12112_6_gram270 : Tree 12 := .close 3 0x829692868632
private theorem box12112_6_gram270_checked : box12112_6_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram270_run (by decide +kernel)

private def box12112_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram269_right.bind (run row12112Orientation.signs 22 0x6483849143914381846186906480918290829362906286909286806390628690613092868673906276326032))).map Grid.toRows)
private def box12112_6_gram271_run0 : Option (Grid 12) := box12112_6_gram271_run0Rows.map Grid.ofRows
private theorem box12112_6_gram271_run0_eq : (box12112_6_gram269_right.bind (run row12112Orientation.signs 22 0x6483849143914381846186906480918290829362906286909286806390628690613092868673906276326032)) = box12112_6_gram271_run0 := by decide +kernel

private theorem box12112_6_gram271_run : box12112_6_gram269_right.bind (run row12112Orientation.signs 22 0x6483849143914381846186906480918290829362906286909286806390628690613092868673906276326032) = box12112_6_gram271_run0 :=
  box12112_6_gram271_run0_eq

def box12112_6_gram271 : Tree 12 := .close 22 0x6483849143914381846186906480918290829362906286909286806390628690613092868673906276326032
private theorem box12112_6_gram271_checked : box12112_6_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram269_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram271_run (by decide +kernel)

def box12112_6_gram269 : Tree 12 := .split 10 0x9271907191828652703290217283718381328032 3 6 (-48464076380133) box12112_6_gram270 box12112_6_gram271
private theorem box12112_6_gram269_checked : box12112_6_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram269_run box12112_6_gram269_left_eq box12112_6_gram269_right_eq box12112_6_gram270_checked box12112_6_gram271_checked

def box12112_6_gram267 : Tree 12 := .split 2 0x95626532 2 8 (-87423006527693) box12112_6_gram268 box12112_6_gram269
private theorem box12112_6_gram267_checked : box12112_6_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram267_run box12112_6_gram267_left_eq box12112_6_gram267_right_eq box12112_6_gram268_checked box12112_6_gram269_checked

def box12112_6_gram265 : Tree 12 := .split 3 0x927172838632 3 6 (-60528301933491) box12112_6_gram266 box12112_6_gram267
private theorem box12112_6_gram265_checked : box12112_6_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram265_run box12112_6_gram265_left_eq box12112_6_gram265_right_eq box12112_6_gram266_checked box12112_6_gram267_checked

private def box12112_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram264_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_6_gram272_run0 : Option (Grid 12) := box12112_6_gram272_run0Rows.map Grid.ofRows
private theorem box12112_6_gram272_run0_eq : (box12112_6_gram264_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_6_gram272_run0 := by decide +kernel

private theorem box12112_6_gram272_run : box12112_6_gram264_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_6_gram272_run0 :=
  box12112_6_gram272_run0_eq

def box12112_6_gram272 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_6_gram272_checked : box12112_6_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram264_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram272_run (by decide +kernel)

def box12112_6_gram264 : Tree 12 := .split 0 0x0 2 8 (-63891426070676) box12112_6_gram265 box12112_6_gram272
private theorem box12112_6_gram264_checked : box12112_6_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram264_run box12112_6_gram264_left_eq box12112_6_gram264_right_eq box12112_6_gram265_checked box12112_6_gram272_checked

private def box12112_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram263_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_6_gram273_run0 : Option (Grid 12) := box12112_6_gram273_run0Rows.map Grid.ofRows
private theorem box12112_6_gram273_run0_eq : (box12112_6_gram263_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_6_gram273_run0 := by decide +kernel

private theorem box12112_6_gram273_run : box12112_6_gram263_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_6_gram273_run0 :=
  box12112_6_gram273_run0_eq

private def box12112_6_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram273_run0 0 0 2 8 (-63891426070676) false).map Grid.toRows)
private def box12112_6_gram273_left : Option (Grid 12) := box12112_6_gram273_leftRows.map Grid.ofRows
private theorem box12112_6_gram273_left_eq : splitChild? row12112Orientation.signs box12112_6_gram273_run0 0 0 2 8 (-63891426070676) false = box12112_6_gram273_left := by decide +kernel

private def box12112_6_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram273_run0 0 0 2 8 (-63891426070676) true).map Grid.toRows)
private def box12112_6_gram273_right : Option (Grid 12) := box12112_6_gram273_rightRows.map Grid.ofRows
private theorem box12112_6_gram273_right_eq : splitChild? row12112Orientation.signs box12112_6_gram273_run0 0 0 2 8 (-63891426070676) true = box12112_6_gram273_right := by decide +kernel

private def box12112_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram273_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_6_gram274_run0 : Option (Grid 12) := box12112_6_gram274_run0Rows.map Grid.ofRows
private theorem box12112_6_gram274_run0_eq : (box12112_6_gram273_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_6_gram274_run0 := by decide +kernel

private theorem box12112_6_gram274_run : box12112_6_gram273_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_6_gram274_run0 :=
  box12112_6_gram274_run0_eq

private def box12112_6_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram274_run0 0 0 3 6 (-12271399720057) false).map Grid.toRows)
private def box12112_6_gram274_left : Option (Grid 12) := box12112_6_gram274_leftRows.map Grid.ofRows
private theorem box12112_6_gram274_left_eq : splitChild? row12112Orientation.signs box12112_6_gram274_run0 0 0 3 6 (-12271399720057) false = box12112_6_gram274_left := by decide +kernel

private def box12112_6_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram274_run0 0 0 3 6 (-12271399720057) true).map Grid.toRows)
private def box12112_6_gram274_right : Option (Grid 12) := box12112_6_gram274_rightRows.map Grid.ofRows
private theorem box12112_6_gram274_right_eq : splitChild? row12112Orientation.signs box12112_6_gram274_run0 0 0 3 6 (-12271399720057) true = box12112_6_gram274_right := by decide +kernel

private def box12112_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram274_left.bind (run row12112Orientation.signs 2 0x93626532))).map Grid.toRows)
private def box12112_6_gram275_run0 : Option (Grid 12) := box12112_6_gram275_run0Rows.map Grid.ofRows
private theorem box12112_6_gram275_run0_eq : (box12112_6_gram274_left.bind (run row12112Orientation.signs 2 0x93626532)) = box12112_6_gram275_run0 := by decide +kernel

private theorem box12112_6_gram275_run : box12112_6_gram274_left.bind (run row12112Orientation.signs 2 0x93626532) = box12112_6_gram275_run0 :=
  box12112_6_gram275_run0_eq

private def box12112_6_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram275_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram275_left : Option (Grid 12) := box12112_6_gram275_leftRows.map Grid.ofRows
private theorem box12112_6_gram275_left_eq : splitChild? row12112Orientation.signs box12112_6_gram275_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram275_left := by decide +kernel

private def box12112_6_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram275_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram275_right : Option (Grid 12) := box12112_6_gram275_rightRows.map Grid.ofRows
private theorem box12112_6_gram275_right_eq : splitChild? row12112Orientation.signs box12112_6_gram275_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram275_right := by decide +kernel

private def box12112_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram275_left.bind (run row12112Orientation.signs 22 0x9286928586929582956286529271659882967283956286329271829672838632829692717283918386328132))).map Grid.toRows)
private def box12112_6_gram276_run0 : Option (Grid 12) := box12112_6_gram276_run0Rows.map Grid.ofRows
private theorem box12112_6_gram276_run0_eq : (box12112_6_gram275_left.bind (run row12112Orientation.signs 22 0x9286928586929582956286529271659882967283956286329271829672838632829692717283918386328132)) = box12112_6_gram276_run0 := by decide +kernel

private theorem box12112_6_gram276_run : box12112_6_gram275_left.bind (run row12112Orientation.signs 22 0x9286928586929582956286529271659882967283956286329271829672838632829692717283918386328132) = box12112_6_gram276_run0 :=
  box12112_6_gram276_run0_eq

def box12112_6_gram276 : Tree 12 := .close 22 0x9286928586929582956286529271659882967283956286329271829672838632829692717283918386328132
private theorem box12112_6_gram276_checked : box12112_6_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram276_run (by decide +kernel)

private def box12112_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram275_right.bind (run row12112Orientation.signs 5 0x86737632728391828132))).map Grid.toRows)
private def box12112_6_gram277_run0 : Option (Grid 12) := box12112_6_gram277_run0Rows.map Grid.ofRows
private theorem box12112_6_gram277_run0_eq : (box12112_6_gram275_right.bind (run row12112Orientation.signs 5 0x86737632728391828132)) = box12112_6_gram277_run0 := by decide +kernel

private theorem box12112_6_gram277_run : box12112_6_gram275_right.bind (run row12112Orientation.signs 5 0x86737632728391828132) = box12112_6_gram277_run0 :=
  box12112_6_gram277_run0_eq

private def box12112_6_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram277_run0 0 0 3 6 (-24335625273416) false).map Grid.toRows)
private def box12112_6_gram277_left : Option (Grid 12) := box12112_6_gram277_leftRows.map Grid.ofRows
private theorem box12112_6_gram277_left_eq : splitChild? row12112Orientation.signs box12112_6_gram277_run0 0 0 3 6 (-24335625273416) false = box12112_6_gram277_left := by decide +kernel

private def box12112_6_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram277_run0 0 0 3 6 (-24335625273416) true).map Grid.toRows)
private def box12112_6_gram277_right : Option (Grid 12) := box12112_6_gram277_rightRows.map Grid.ofRows
private theorem box12112_6_gram277_right_eq : splitChild? row12112Orientation.signs box12112_6_gram277_run0 0 0 3 6 (-24335625273416) true = box12112_6_gram277_right := by decide +kernel

private def box12112_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram277_left.bind (run row12112Orientation.signs 7 0x6321613061946480806386326032))).map Grid.toRows)
private def box12112_6_gram278_run0 : Option (Grid 12) := box12112_6_gram278_run0Rows.map Grid.ofRows
private theorem box12112_6_gram278_run0_eq : (box12112_6_gram277_left.bind (run row12112Orientation.signs 7 0x6321613061946480806386326032)) = box12112_6_gram278_run0 := by decide +kernel

private theorem box12112_6_gram278_run : box12112_6_gram277_left.bind (run row12112Orientation.signs 7 0x6321613061946480806386326032) = box12112_6_gram278_run0 :=
  box12112_6_gram278_run0_eq

def box12112_6_gram278 : Tree 12 := .close 7 0x6321613061946480806386326032
private theorem box12112_6_gram278_checked : box12112_6_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram277_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram278_run (by decide +kernel)

private def box12112_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram277_right.bind (run row12112Orientation.signs 7 0x6321619464806130806386326032))).map Grid.toRows)
private def box12112_6_gram279_run0 : Option (Grid 12) := box12112_6_gram279_run0Rows.map Grid.ofRows
private theorem box12112_6_gram279_run0_eq : (box12112_6_gram277_right.bind (run row12112Orientation.signs 7 0x6321619464806130806386326032)) = box12112_6_gram279_run0 := by decide +kernel

private theorem box12112_6_gram279_run : box12112_6_gram277_right.bind (run row12112Orientation.signs 7 0x6321619464806130806386326032) = box12112_6_gram279_run0 :=
  box12112_6_gram279_run0_eq

def box12112_6_gram279 : Tree 12 := .close 7 0x6321619464806130806386326032
private theorem box12112_6_gram279_checked : box12112_6_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram277_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram279_run (by decide +kernel)

def box12112_6_gram277 : Tree 12 := .split 5 0x86737632728391828132 3 6 (-24335625273416) box12112_6_gram278 box12112_6_gram279
private theorem box12112_6_gram277_checked : box12112_6_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram275_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram277_run box12112_6_gram277_left_eq box12112_6_gram277_right_eq box12112_6_gram278_checked box12112_6_gram279_checked

def box12112_6_gram275 : Tree 12 := .split 2 0x93626532 2 8 (-87423006527693) box12112_6_gram276 box12112_6_gram277
private theorem box12112_6_gram275_checked : box12112_6_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram275_run box12112_6_gram275_left_eq box12112_6_gram275_right_eq box12112_6_gram276_checked box12112_6_gram277_checked

private def box12112_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram274_right.bind (run row12112Orientation.signs 8 0xb2639362b16286526532613260326130))).map Grid.toRows)
private def box12112_6_gram280_run0 : Option (Grid 12) := box12112_6_gram280_run0Rows.map Grid.ofRows
private theorem box12112_6_gram280_run0_eq : (box12112_6_gram274_right.bind (run row12112Orientation.signs 8 0xb2639362b16286526532613260326130)) = box12112_6_gram280_run0 := by decide +kernel

private theorem box12112_6_gram280_run : box12112_6_gram274_right.bind (run row12112Orientation.signs 8 0xb2639362b16286526532613260326130) = box12112_6_gram280_run0 :=
  box12112_6_gram280_run0_eq

private def box12112_6_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram280_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram280_left : Option (Grid 12) := box12112_6_gram280_leftRows.map Grid.ofRows
private theorem box12112_6_gram280_left_eq : splitChild? row12112Orientation.signs box12112_6_gram280_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram280_left := by decide +kernel

private def box12112_6_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram280_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram280_right : Option (Grid 12) := box12112_6_gram280_rightRows.map Grid.ofRows
private theorem box12112_6_gram280_right_eq : splitChild? row12112Orientation.signs box12112_6_gram280_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram280_right := by decide +kernel

private def box12112_6_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram280_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132))).map Grid.toRows)
private def box12112_6_gram281_run0 : Option (Grid 12) := box12112_6_gram281_run0Rows.map Grid.ofRows
private theorem box12112_6_gram281_run0_eq : (box12112_6_gram280_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132)) = box12112_6_gram281_run0 := by decide +kernel

private theorem box12112_6_gram281_run : box12112_6_gram280_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132) = box12112_6_gram281_run0 :=
  box12112_6_gram281_run0_eq

private def box12112_6_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram281_run0 0 0 3 6 (-207174166699) false).map Grid.toRows)
private def box12112_6_gram281_left : Option (Grid 12) := box12112_6_gram281_leftRows.map Grid.ofRows
private theorem box12112_6_gram281_left_eq : splitChild? row12112Orientation.signs box12112_6_gram281_run0 0 0 3 6 (-207174166699) false = box12112_6_gram281_left := by decide +kernel

private def box12112_6_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram281_run0 0 0 3 6 (-207174166699) true).map Grid.toRows)
private def box12112_6_gram281_right : Option (Grid 12) := box12112_6_gram281_rightRows.map Grid.ofRows
private theorem box12112_6_gram281_right_eq : splitChild? row12112Orientation.signs box12112_6_gram281_run0 0 0 3 6 (-207174166699) true = box12112_6_gram281_right := by decide +kernel

private def box12112_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram281_left.bind (run row12112Orientation.signs 32 0x21b772b6b1a576837183b563b26381635163658286905386b376a194619476839183906380639362927186906480928680636582907186908063706390718690768391839063706393628632763265326032))).map Grid.toRows)
private def box12112_6_gram282_run0 : Option (Grid 12) := box12112_6_gram282_run0Rows.map Grid.ofRows
private theorem box12112_6_gram282_run0_eq : (box12112_6_gram281_left.bind (run row12112Orientation.signs 32 0x21b772b6b1a576837183b563b26381635163658286905386b376a194619476839183906380639362927186906480928680636582907186908063706390718690768391839063706393628632763265326032)) = box12112_6_gram282_run0 := by decide +kernel

private def box12112_6_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram282_run0.bind (run row12112Orientation.signs 9 0x21b772b6b1a576837183b563b26381635163))).map Grid.toRows)
private def box12112_6_gram282_run32 : Option (Grid 12) := box12112_6_gram282_run32Rows.map Grid.ofRows
private theorem box12112_6_gram282_run32_eq : (box12112_6_gram282_run0.bind (run row12112Orientation.signs 9 0x21b772b6b1a576837183b563b26381635163)) = box12112_6_gram282_run32 := by decide +kernel

private theorem box12112_6_gram282_run : box12112_6_gram281_left.bind (run row12112Orientation.signs 41 0x21b772b6b1a576837183b563b26381635163658286905386b376a194619476839183906380639362927186906480928680636582907186908063706390718690768391839063706393628632763265326032) = box12112_6_gram282_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21b772b6b1a576837183b563b26381635163658286905386b376a194619476839183906380639362927186906480928680636582907186908063706390718690768391839063706393628632763265326032 box12112_6_gram282_run0_eq (box12112_6_gram282_run32_eq)

def box12112_6_gram282 : Tree 12 := .close 41 0x21b772b6b1a576837183b563b26381635163658286905386b376a194619476839183906380639362927186906480928680636582907186908063706390718690768391839063706393628632763265326032
private theorem box12112_6_gram282_checked : box12112_6_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram282_run (by decide +kernel)

private def box12112_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram281_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132703290718690619476837183b263726381638063869064808130b376619476838063869064808063907186908063706390718690768391839063706393626032))).map Grid.toRows)
private def box12112_6_gram283_run0 : Option (Grid 12) := box12112_6_gram283_run0Rows.map Grid.ofRows
private theorem box12112_6_gram283_run0_eq : (box12112_6_gram281_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132703290718690619476837183b263726381638063869064808130b376619476838063869064808063907186908063706390718690768391839063706393626032)) = box12112_6_gram283_run0 := by decide +kernel

private def box12112_6_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram283_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132))).map Grid.toRows)
private def box12112_6_gram283_run32 : Option (Grid 12) := box12112_6_gram283_run32Rows.map Grid.ofRows
private theorem box12112_6_gram283_run32_eq : (box12112_6_gram283_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132)) = box12112_6_gram283_run32 := by decide +kernel

private def box12112_6_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram283_run32.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194))).map Grid.toRows)
private def box12112_6_gram283_run64 : Option (Grid 12) := box12112_6_gram283_run64Rows.map Grid.ofRows
private theorem box12112_6_gram283_run64_eq : (box12112_6_gram283_run32.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194)) = box12112_6_gram283_run64 := by decide +kernel

private def box12112_6_gram283_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram283_run64.bind (run row12112Orientation.signs 10 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563))).map Grid.toRows)
private def box12112_6_gram283_run96 : Option (Grid 12) := box12112_6_gram283_run96Rows.map Grid.ofRows
private theorem box12112_6_gram283_run96_eq : (box12112_6_gram283_run64.bind (run row12112Orientation.signs 10 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563)) = box12112_6_gram283_run96 := by decide +kernel

private theorem box12112_6_gram283_run : box12112_6_gram281_right.bind (run row12112Orientation.signs 106 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132703290718690619476837183b263726381638063869064808130b376619476838063869064808063907186908063706390718690768391839063706393626032) = box12112_6_gram283_run96 :=
  run_from_eq row12112Orientation.signs 32 74 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132703290718690619476837183b263726381638063869064808130b376619476838063869064808063907186908063706390718690768391839063706393626032 box12112_6_gram283_run0_eq (run_from_eq row12112Orientation.signs 32 42 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132 box12112_6_gram283_run32_eq (run_from_eq row12112Orientation.signs 32 10 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194 box12112_6_gram283_run64_eq (box12112_6_gram283_run96_eq)))

def box12112_6_gram283 : Tree 12 := .close 106 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b26365825182b1729362a152a2b192718690b3875386b1a5a19491837183b873b863b563b26372638163806365825182b1729362927190718690b38753866194768391837183b873b863b263816380636582907186906480b38761947183b873b863816390638063b372936270329271907186906480b26372638063b3727132703290718690619476837183b263726381638063869064808130b376619476838063869064808063907186908063706390718690768391839063706393626032
private theorem box12112_6_gram283_checked : box12112_6_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram283_run (by decide +kernel)

def box12112_6_gram281 : Tree 12 := .split 10 0x9071703272857521902176837283918386328132 3 6 (-207174166699) box12112_6_gram282 box12112_6_gram283
private theorem box12112_6_gram281_checked : box12112_6_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram281_run box12112_6_gram281_left_eq box12112_6_gram281_right_eq box12112_6_gram282_checked box12112_6_gram283_checked

private def box12112_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram280_right.bind (run row12112Orientation.signs 32 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b8636521b3876194b873b863b3726480b2638063b37286328673b263b37276325032728371835382918251828132))).map Grid.toRows)
private def box12112_6_gram284_run0 : Option (Grid 12) := box12112_6_gram284_run0Rows.map Grid.ofRows
private theorem box12112_6_gram284_run0_eq : (box12112_6_gram280_right.bind (run row12112Orientation.signs 32 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b8636521b3876194b873b863b3726480b2638063b37286328673b263b37276325032728371835382918251828132)) = box12112_6_gram284_run0 := by decide +kernel

private def box12112_6_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram284_run0.bind (run row12112Orientation.signs 26 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_6_gram284_run32 : Option (Grid 12) := box12112_6_gram284_run32Rows.map Grid.ofRows
private theorem box12112_6_gram284_run32_eq : (box12112_6_gram284_run0.bind (run row12112Orientation.signs 26 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832)) = box12112_6_gram284_run32 := by decide +kernel

private theorem box12112_6_gram284_run : box12112_6_gram280_right.bind (run row12112Orientation.signs 58 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b8636521b3876194b873b863b3726480b2638063b37286328673b263b37276325032728371835382918251828132) = box12112_6_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b8636521b3876194b873b863b3726480b2638063b37286328673b263b37276325032728371835382918251828132 box12112_6_gram284_run0_eq (box12112_6_gram284_run32_eq)

private def box12112_6_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram284_run32 0 0 3 6 (-207174166699) false).map Grid.toRows)
private def box12112_6_gram284_left : Option (Grid 12) := box12112_6_gram284_leftRows.map Grid.ofRows
private theorem box12112_6_gram284_left_eq : splitChild? row12112Orientation.signs box12112_6_gram284_run32 0 0 3 6 (-207174166699) false = box12112_6_gram284_left := by decide +kernel

private def box12112_6_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram284_run32 0 0 3 6 (-207174166699) true).map Grid.toRows)
private def box12112_6_gram284_right : Option (Grid 12) := box12112_6_gram284_rightRows.map Grid.ofRows
private theorem box12112_6_gram284_right_eq : splitChild? row12112Orientation.signs box12112_6_gram284_run32 0 0 3 6 (-207174166699) true = box12112_6_gram284_right := by decide +kernel

private def box12112_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram284_left.bind (run row12112Orientation.signs 4 0x6194918484616132))).map Grid.toRows)
private def box12112_6_gram285_run0 : Option (Grid 12) := box12112_6_gram285_run0Rows.map Grid.ofRows
private theorem box12112_6_gram285_run0_eq : (box12112_6_gram284_left.bind (run row12112Orientation.signs 4 0x6194918484616132)) = box12112_6_gram285_run0 := by decide +kernel

private theorem box12112_6_gram285_run : box12112_6_gram284_left.bind (run row12112Orientation.signs 4 0x6194918484616132) = box12112_6_gram285_run0 :=
  box12112_6_gram285_run0_eq

def box12112_6_gram285 : Tree 12 := .close 4 0x6194918484616132
private theorem box12112_6_gram285_checked : box12112_6_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram284_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram285_run (by decide +kernel)

private def box12112_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram284_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a25482a152b13284615461a2514251512051ba50baa2b8a0b8b387a8b5b1a5a194b8738673b863b563b263b0638063a1829162a05286326532b13261326032a251))).map Grid.toRows)
private def box12112_6_gram286_run0 : Option (Grid 12) := box12112_6_gram286_run0Rows.map Grid.ofRows
private theorem box12112_6_gram286_run0_eq : (box12112_6_gram284_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a25482a152b13284615461a2514251512051ba50baa2b8a0b8b387a8b5b1a5a194b8738673b863b563b263b0638063a1829162a05286326532b13261326032a251)) = box12112_6_gram286_run0 := by decide +kernel

private def box12112_6_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram286_run0.bind (run row12112Orientation.signs 3 0xa154a1b2b1a2))).map Grid.toRows)
private def box12112_6_gram286_run32 : Option (Grid 12) := box12112_6_gram286_run32Rows.map Grid.ofRows
private theorem box12112_6_gram286_run32_eq : (box12112_6_gram286_run0.bind (run row12112Orientation.signs 3 0xa154a1b2b1a2)) = box12112_6_gram286_run32 := by decide +kernel

private theorem box12112_6_gram286_run : box12112_6_gram284_right.bind (run row12112Orientation.signs 35 0xa154a1b2b1a25482a152b13284615461a2514251512051ba50baa2b8a0b8b387a8b5b1a5a194b8738673b863b563b263b0638063a1829162a05286326532b13261326032a251) = box12112_6_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xa154a1b2b1a25482a152b13284615461a2514251512051ba50baa2b8a0b8b387a8b5b1a5a194b8738673b863b563b263b0638063a1829162a05286326532b13261326032a251 box12112_6_gram286_run0_eq (box12112_6_gram286_run32_eq)

def box12112_6_gram286 : Tree 12 := .close 35 0xa154a1b2b1a25482a152b13284615461a2514251512051ba50baa2b8a0b8b387a8b5b1a5a194b8738673b863b563b263b0638063a1829162a05286326532b13261326032a251
private theorem box12112_6_gram286_checked : box12112_6_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram284_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram286_run (by decide +kernel)

def box12112_6_gram284 : Tree 12 := .split 58 0xb387a8b5a194b873b5639162b8329271b387b873b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b8636521b3876194b873b863b3726480b2638063b37286328673b263b37276325032728371835382918251828132 3 6 (-207174166699) box12112_6_gram285 box12112_6_gram286
private theorem box12112_6_gram284_checked : box12112_6_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram284_run box12112_6_gram284_left_eq box12112_6_gram284_right_eq box12112_6_gram285_checked box12112_6_gram286_checked

def box12112_6_gram280 : Tree 12 := .split 8 0xb2639362b16286526532613260326130 2 8 (-87423006527693) box12112_6_gram281 box12112_6_gram284
private theorem box12112_6_gram280_checked : box12112_6_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram274_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram280_run box12112_6_gram280_left_eq box12112_6_gram280_right_eq box12112_6_gram281_checked box12112_6_gram284_checked

def box12112_6_gram274 : Tree 12 := .split 2 0x92717283 3 6 (-12271399720057) box12112_6_gram275 box12112_6_gram280
private theorem box12112_6_gram274_checked : box12112_6_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram274_run box12112_6_gram274_left_eq box12112_6_gram274_right_eq box12112_6_gram275_checked box12112_6_gram280_checked

private def box12112_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram273_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_6_gram287_run0 : Option (Grid 12) := box12112_6_gram287_run0Rows.map Grid.ofRows
private theorem box12112_6_gram287_run0_eq : (box12112_6_gram273_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_6_gram287_run0 := by decide +kernel

private theorem box12112_6_gram287_run : box12112_6_gram273_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_6_gram287_run0 :=
  box12112_6_gram287_run0_eq

def box12112_6_gram287 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_6_gram287_checked : box12112_6_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram287_run (by decide +kernel)

def box12112_6_gram273 : Tree 12 := .split 4 0x5132512050636032 2 8 (-63891426070676) box12112_6_gram274 box12112_6_gram287
private theorem box12112_6_gram273_checked : box12112_6_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram273_run box12112_6_gram273_left_eq box12112_6_gram273_right_eq box12112_6_gram274_checked box12112_6_gram287_checked

def box12112_6_gram263 : Tree 12 := .split 14 0x32102130421032102130321021303210213032102130321072302130 3 6 (-36399850826774) box12112_6_gram264 box12112_6_gram273
theorem box12112_6_gram263_checked : box12112_6_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram263_run box12112_6_gram263_left_eq box12112_6_gram263_right_eq box12112_6_gram264_checked box12112_6_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
