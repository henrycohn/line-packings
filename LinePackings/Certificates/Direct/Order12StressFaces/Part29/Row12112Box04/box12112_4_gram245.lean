module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram181_right.bind (run row12112Orientation.signs 14 0x32102130321021304210321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_4_gram245_run0 : Option (Grid 12) := box12112_4_gram245_run0Rows.map Grid.ofRows
private theorem box12112_4_gram245_run0_eq : (box12112_4_gram181_right.bind (run row12112Orientation.signs 14 0x32102130321021304210321021303210213032102130321072302130)) = box12112_4_gram245_run0 := by decide +kernel

private theorem box12112_4_gram245_run : box12112_4_gram181_right.bind (run row12112Orientation.signs 14 0x32102130321021304210321021303210213032102130321072302130) = box12112_4_gram245_run0 :=
  box12112_4_gram245_run0_eq

private def box12112_4_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram245_run0 0 0 3 6 (-37309664090047) false).map Grid.toRows)
private def box12112_4_gram245_left : Option (Grid 12) := box12112_4_gram245_leftRows.map Grid.ofRows
private theorem box12112_4_gram245_left_eq : splitChild? row12112Orientation.signs box12112_4_gram245_run0 0 0 3 6 (-37309664090047) false = box12112_4_gram245_left := by decide +kernel

private def box12112_4_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram245_run0 0 0 3 6 (-37309664090047) true).map Grid.toRows)
private def box12112_4_gram245_right : Option (Grid 12) := box12112_4_gram245_rightRows.map Grid.ofRows
private theorem box12112_4_gram245_right_eq : splitChild? row12112Orientation.signs box12112_4_gram245_run0 0 0 3 6 (-37309664090047) true = box12112_4_gram245_right := by decide +kernel

private def box12112_4_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram245_left.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_4_gram246_run0 : Option (Grid 12) := box12112_4_gram246_run0Rows.map Grid.ofRows
private theorem box12112_4_gram246_run0_eq : (box12112_4_gram245_left.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_4_gram246_run0 := by decide +kernel

private theorem box12112_4_gram246_run : box12112_4_gram245_left.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_4_gram246_run0 :=
  box12112_4_gram246_run0_eq

private def box12112_4_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram246_run0 0 0 2 8 (-62993015669376) false).map Grid.toRows)
private def box12112_4_gram246_left : Option (Grid 12) := box12112_4_gram246_leftRows.map Grid.ofRows
private theorem box12112_4_gram246_left_eq : splitChild? row12112Orientation.signs box12112_4_gram246_run0 0 0 2 8 (-62993015669376) false = box12112_4_gram246_left := by decide +kernel

private def box12112_4_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram246_run0 0 0 2 8 (-62993015669376) true).map Grid.toRows)
private def box12112_4_gram246_right : Option (Grid 12) := box12112_4_gram246_rightRows.map Grid.ofRows
private theorem box12112_4_gram246_right_eq : splitChild? row12112Orientation.signs box12112_4_gram246_run0 0 0 2 8 (-62993015669376) true = box12112_4_gram246_right := by decide +kernel

private def box12112_4_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram246_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_4_gram247_run0 : Option (Grid 12) := box12112_4_gram247_run0Rows.map Grid.ofRows
private theorem box12112_4_gram247_run0_eq : (box12112_4_gram246_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_4_gram247_run0 := by decide +kernel

private theorem box12112_4_gram247_run : box12112_4_gram246_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_4_gram247_run0 :=
  box12112_4_gram247_run0_eq

private def box12112_4_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram247_run0 0 0 3 6 (-61492223854019) false).map Grid.toRows)
private def box12112_4_gram247_left : Option (Grid 12) := box12112_4_gram247_leftRows.map Grid.ofRows
private theorem box12112_4_gram247_left_eq : splitChild? row12112Orientation.signs box12112_4_gram247_run0 0 0 3 6 (-61492223854019) false = box12112_4_gram247_left := by decide +kernel

private def box12112_4_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram247_run0 0 0 3 6 (-61492223854019) true).map Grid.toRows)
private def box12112_4_gram247_right : Option (Grid 12) := box12112_4_gram247_rightRows.map Grid.ofRows
private theorem box12112_4_gram247_right_eq : splitChild? row12112Orientation.signs box12112_4_gram247_run0 0 0 3 6 (-61492223854019) true = box12112_4_gram247_right := by decide +kernel

private def box12112_4_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram247_left.bind (run row12112Orientation.signs 11 0x98659582658295628652659882969285956286326532))).map Grid.toRows)
private def box12112_4_gram248_run0 : Option (Grid 12) := box12112_4_gram248_run0Rows.map Grid.ofRows
private theorem box12112_4_gram248_run0_eq : (box12112_4_gram247_left.bind (run row12112Orientation.signs 11 0x98659582658295628652659882969285956286326532)) = box12112_4_gram248_run0 := by decide +kernel

private theorem box12112_4_gram248_run : box12112_4_gram247_left.bind (run row12112Orientation.signs 11 0x98659582658295628652659882969285956286326532) = box12112_4_gram248_run0 :=
  box12112_4_gram248_run0_eq

def box12112_4_gram248 : Tree 12 := .close 11 0x98659582658295628652659882969285956286326532
private theorem box12112_4_gram248_checked : box12112_4_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram248_run (by decide +kernel)

private def box12112_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram247_right.bind (run row12112Orientation.signs 4 0x9562613260326130))).map Grid.toRows)
private def box12112_4_gram249_run0 : Option (Grid 12) := box12112_4_gram249_run0Rows.map Grid.ofRows
private theorem box12112_4_gram249_run0_eq : (box12112_4_gram247_right.bind (run row12112Orientation.signs 4 0x9562613260326130)) = box12112_4_gram249_run0 := by decide +kernel

private theorem box12112_4_gram249_run : box12112_4_gram247_right.bind (run row12112Orientation.signs 4 0x9562613260326130) = box12112_4_gram249_run0 :=
  box12112_4_gram249_run0_eq

private def box12112_4_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram249_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram249_left : Option (Grid 12) := box12112_4_gram249_leftRows.map Grid.ofRows
private theorem box12112_4_gram249_left_eq : splitChild? row12112Orientation.signs box12112_4_gram249_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram249_left := by decide +kernel

private def box12112_4_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram249_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram249_right : Option (Grid 12) := box12112_4_gram249_rightRows.map Grid.ofRows
private theorem box12112_4_gram249_right_eq : splitChild? row12112Orientation.signs box12112_4_gram249_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram249_right := by decide +kernel

private def box12112_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram249_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_4_gram250_run0 : Option (Grid 12) := box12112_4_gram250_run0Rows.map Grid.ofRows
private theorem box12112_4_gram250_run0_eq : (box12112_4_gram249_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_4_gram250_run0 := by decide +kernel

private theorem box12112_4_gram250_run : box12112_4_gram249_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_4_gram250_run0 :=
  box12112_4_gram250_run0_eq

def box12112_4_gram250 : Tree 12 := .close 3 0x829692858632
private theorem box12112_4_gram250_checked : box12112_4_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram250_run (by decide +kernel)

private def box12112_4_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram249_right.bind (run row12112Orientation.signs 32 0x321021969286918661946482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032))).map Grid.toRows)
private def box12112_4_gram251_run0 : Option (Grid 12) := box12112_4_gram251_run0Rows.map Grid.ofRows
private theorem box12112_4_gram251_run0_eq : (box12112_4_gram249_right.bind (run row12112Orientation.signs 32 0x321021969286918661946482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032)) = box12112_4_gram251_run0 := by decide +kernel

private def box12112_4_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram251_run0.bind (run row12112Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12112_4_gram251_run32 : Option (Grid 12) := box12112_4_gram251_run32Rows.map Grid.ofRows
private theorem box12112_4_gram251_run32_eq : (box12112_4_gram251_run0.bind (run row12112Orientation.signs 1 0x3210)) = box12112_4_gram251_run32 := by decide +kernel

private theorem box12112_4_gram251_run : box12112_4_gram249_right.bind (run row12112Orientation.signs 33 0x321021969286918661946482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032) = box12112_4_gram251_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x321021969286918661946482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032 box12112_4_gram251_run0_eq (box12112_4_gram251_run32_eq)

def box12112_4_gram251 : Tree 12 := .close 33 0x321021969286918661946482849142518690549665829182908295629062928692718690906290719286865265327032902142857283718353829182518281328032
private theorem box12112_4_gram251_checked : box12112_4_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram251_run (by decide +kernel)

def box12112_4_gram249 : Tree 12 := .split 4 0x9562613260326130 2 8 (-86612758542121) box12112_4_gram250 box12112_4_gram251
private theorem box12112_4_gram249_checked : box12112_4_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram247_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram249_run box12112_4_gram249_left_eq box12112_4_gram249_right_eq box12112_4_gram250_checked box12112_4_gram251_checked

def box12112_4_gram247 : Tree 12 := .split 3 0x927172838632 3 6 (-61492223854019) box12112_4_gram248 box12112_4_gram249
private theorem box12112_4_gram247_checked : box12112_4_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram247_run box12112_4_gram247_left_eq box12112_4_gram247_right_eq box12112_4_gram248_checked box12112_4_gram249_checked

private def box12112_4_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram246_right.bind (run row12112Orientation.signs 10 0x4320439842859375752184214285728395828132))).map Grid.toRows)
private def box12112_4_gram252_run0 : Option (Grid 12) := box12112_4_gram252_run0Rows.map Grid.ofRows
private theorem box12112_4_gram252_run0_eq : (box12112_4_gram246_right.bind (run row12112Orientation.signs 10 0x4320439842859375752184214285728395828132)) = box12112_4_gram252_run0 := by decide +kernel

private theorem box12112_4_gram252_run : box12112_4_gram246_right.bind (run row12112Orientation.signs 10 0x4320439842859375752184214285728395828132) = box12112_4_gram252_run0 :=
  box12112_4_gram252_run0_eq

def box12112_4_gram252 : Tree 12 := .close 10 0x4320439842859375752184214285728395828132
private theorem box12112_4_gram252_checked : box12112_4_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram252_run (by decide +kernel)

def box12112_4_gram246 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-62993015669376) box12112_4_gram247 box12112_4_gram252
private theorem box12112_4_gram246_checked : box12112_4_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram246_run box12112_4_gram246_left_eq box12112_4_gram246_right_eq box12112_4_gram247_checked box12112_4_gram252_checked

private def box12112_4_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram245_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_4_gram253_run0 : Option (Grid 12) := box12112_4_gram253_run0Rows.map Grid.ofRows
private theorem box12112_4_gram253_run0_eq : (box12112_4_gram245_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_4_gram253_run0 := by decide +kernel

private theorem box12112_4_gram253_run : box12112_4_gram245_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_4_gram253_run0 :=
  box12112_4_gram253_run0_eq

private def box12112_4_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram253_run0 0 0 2 8 (-62993015669376) false).map Grid.toRows)
private def box12112_4_gram253_left : Option (Grid 12) := box12112_4_gram253_leftRows.map Grid.ofRows
private theorem box12112_4_gram253_left_eq : splitChild? row12112Orientation.signs box12112_4_gram253_run0 0 0 2 8 (-62993015669376) false = box12112_4_gram253_left := by decide +kernel

private def box12112_4_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram253_run0 0 0 2 8 (-62993015669376) true).map Grid.toRows)
private def box12112_4_gram253_right : Option (Grid 12) := box12112_4_gram253_rightRows.map Grid.ofRows
private theorem box12112_4_gram253_right_eq : splitChild? row12112Orientation.signs box12112_4_gram253_run0 0 0 2 8 (-62993015669376) true = box12112_4_gram253_right := by decide +kernel

private def box12112_4_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram253_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_4_gram254_run0 : Option (Grid 12) := box12112_4_gram254_run0Rows.map Grid.ofRows
private theorem box12112_4_gram254_run0_eq : (box12112_4_gram253_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_4_gram254_run0 := by decide +kernel

private theorem box12112_4_gram254_run : box12112_4_gram253_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_4_gram254_run0 :=
  box12112_4_gram254_run0_eq

private def box12112_4_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram254_run0 0 0 3 6 (-13127104326075) false).map Grid.toRows)
private def box12112_4_gram254_left : Option (Grid 12) := box12112_4_gram254_leftRows.map Grid.ofRows
private theorem box12112_4_gram254_left_eq : splitChild? row12112Orientation.signs box12112_4_gram254_run0 0 0 3 6 (-13127104326075) false = box12112_4_gram254_left := by decide +kernel

private def box12112_4_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram254_run0 0 0 3 6 (-13127104326075) true).map Grid.toRows)
private def box12112_4_gram254_right : Option (Grid 12) := box12112_4_gram254_rightRows.map Grid.ofRows
private theorem box12112_4_gram254_right_eq : splitChild? row12112Orientation.signs box12112_4_gram254_run0 0 0 3 6 (-13127104326075) true = box12112_4_gram254_right := by decide +kernel

private def box12112_4_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram254_left.bind (run row12112Orientation.signs 4 0x9362613260326130))).map Grid.toRows)
private def box12112_4_gram255_run0 : Option (Grid 12) := box12112_4_gram255_run0Rows.map Grid.ofRows
private theorem box12112_4_gram255_run0_eq : (box12112_4_gram254_left.bind (run row12112Orientation.signs 4 0x9362613260326130)) = box12112_4_gram255_run0 := by decide +kernel

private theorem box12112_4_gram255_run : box12112_4_gram254_left.bind (run row12112Orientation.signs 4 0x9362613260326130) = box12112_4_gram255_run0 :=
  box12112_4_gram255_run0_eq

private def box12112_4_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram255_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram255_left : Option (Grid 12) := box12112_4_gram255_leftRows.map Grid.ofRows
private theorem box12112_4_gram255_left_eq : splitChild? row12112Orientation.signs box12112_4_gram255_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram255_left := by decide +kernel

private def box12112_4_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram255_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram255_right : Option (Grid 12) := box12112_4_gram255_rightRows.map Grid.ofRows
private theorem box12112_4_gram255_right_eq : splitChild? row12112Orientation.signs box12112_4_gram255_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram255_right := by decide +kernel

private def box12112_4_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram255_left.bind (run row12112Orientation.signs 9 0x907190218692703292717283918386328132))).map Grid.toRows)
private def box12112_4_gram256_run0 : Option (Grid 12) := box12112_4_gram256_run0Rows.map Grid.ofRows
private theorem box12112_4_gram256_run0_eq : (box12112_4_gram255_left.bind (run row12112Orientation.signs 9 0x907190218692703292717283918386328132)) = box12112_4_gram256_run0 := by decide +kernel

private theorem box12112_4_gram256_run : box12112_4_gram255_left.bind (run row12112Orientation.signs 9 0x907190218692703292717283918386328132) = box12112_4_gram256_run0 :=
  box12112_4_gram256_run0_eq

private def box12112_4_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram256_run0 0 0 3 6 (-25218384208061) false).map Grid.toRows)
private def box12112_4_gram256_left : Option (Grid 12) := box12112_4_gram256_leftRows.map Grid.ofRows
private theorem box12112_4_gram256_left_eq : splitChild? row12112Orientation.signs box12112_4_gram256_run0 0 0 3 6 (-25218384208061) false = box12112_4_gram256_left := by decide +kernel

private def box12112_4_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram256_run0 0 0 3 6 (-25218384208061) true).map Grid.toRows)
private def box12112_4_gram256_right : Option (Grid 12) := box12112_4_gram256_rightRows.map Grid.ofRows
private theorem box12112_4_gram256_right_eq : splitChild? row12112Orientation.signs box12112_4_gram256_run0 0 0 3 6 (-25218384208061) true = box12112_4_gram256_right := by decide +kernel

private def box12112_4_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram256_left.bind (run row12112Orientation.signs 7 0x9862865265988296956286326532))).map Grid.toRows)
private def box12112_4_gram257_run0 : Option (Grid 12) := box12112_4_gram257_run0Rows.map Grid.ofRows
private theorem box12112_4_gram257_run0_eq : (box12112_4_gram256_left.bind (run row12112Orientation.signs 7 0x9862865265988296956286326532)) = box12112_4_gram257_run0 := by decide +kernel

private theorem box12112_4_gram257_run : box12112_4_gram256_left.bind (run row12112Orientation.signs 7 0x9862865265988296956286326532) = box12112_4_gram257_run0 :=
  box12112_4_gram257_run0_eq

def box12112_4_gram257 : Tree 12 := .close 7 0x9862865265988296956286326532
private theorem box12112_4_gram257_checked : box12112_4_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram257_run (by decide +kernel)

private def box12112_4_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram256_right.bind (run row12112Orientation.signs 16 0x8096908290528632503290718296928680637063958286907683906393626032))).map Grid.toRows)
private def box12112_4_gram258_run0 : Option (Grid 12) := box12112_4_gram258_run0Rows.map Grid.ofRows
private theorem box12112_4_gram258_run0_eq : (box12112_4_gram256_right.bind (run row12112Orientation.signs 16 0x8096908290528632503290718296928680637063958286907683906393626032)) = box12112_4_gram258_run0 := by decide +kernel

private theorem box12112_4_gram258_run : box12112_4_gram256_right.bind (run row12112Orientation.signs 16 0x8096908290528632503290718296928680637063958286907683906393626032) = box12112_4_gram258_run0 :=
  box12112_4_gram258_run0_eq

def box12112_4_gram258 : Tree 12 := .close 16 0x8096908290528632503290718296928680637063958286907683906393626032
private theorem box12112_4_gram258_checked : box12112_4_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram258_run (by decide +kernel)

def box12112_4_gram256 : Tree 12 := .split 9 0x907190218692703292717283918386328132 3 6 (-25218384208061) box12112_4_gram257 box12112_4_gram258
private theorem box12112_4_gram256_checked : box12112_4_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram256_run box12112_4_gram256_left_eq box12112_4_gram256_right_eq box12112_4_gram257_checked box12112_4_gram258_checked

private def box12112_4_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram255_right.bind (run row12112Orientation.signs 13 0x6194918484618621619464808063863286526532538291828132))).map Grid.toRows)
private def box12112_4_gram259_run0 : Option (Grid 12) := box12112_4_gram259_run0Rows.map Grid.ofRows
private theorem box12112_4_gram259_run0_eq : (box12112_4_gram255_right.bind (run row12112Orientation.signs 13 0x6194918484618621619464808063863286526532538291828132)) = box12112_4_gram259_run0 := by decide +kernel

private theorem box12112_4_gram259_run : box12112_4_gram255_right.bind (run row12112Orientation.signs 13 0x6194918484618621619464808063863286526532538291828132) = box12112_4_gram259_run0 :=
  box12112_4_gram259_run0_eq

def box12112_4_gram259 : Tree 12 := .close 13 0x6194918484618621619464808063863286526532538291828132
private theorem box12112_4_gram259_checked : box12112_4_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram259_run (by decide +kernel)

def box12112_4_gram255 : Tree 12 := .split 4 0x9362613260326130 2 8 (-86612758542121) box12112_4_gram256 box12112_4_gram259
private theorem box12112_4_gram255_checked : box12112_4_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram255_run box12112_4_gram255_left_eq box12112_4_gram255_right_eq box12112_4_gram256_checked box12112_4_gram259_checked

private def box12112_4_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram254_right.bind (run row12112Orientation.signs 6 0x936286526532613260326130))).map Grid.toRows)
private def box12112_4_gram260_run0 : Option (Grid 12) := box12112_4_gram260_run0Rows.map Grid.ofRows
private theorem box12112_4_gram260_run0_eq : (box12112_4_gram254_right.bind (run row12112Orientation.signs 6 0x936286526532613260326130)) = box12112_4_gram260_run0 := by decide +kernel

private theorem box12112_4_gram260_run : box12112_4_gram254_right.bind (run row12112Orientation.signs 6 0x936286526532613260326130) = box12112_4_gram260_run0 :=
  box12112_4_gram260_run0_eq

private def box12112_4_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram260_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram260_left : Option (Grid 12) := box12112_4_gram260_leftRows.map Grid.ofRows
private theorem box12112_4_gram260_left_eq : splitChild? row12112Orientation.signs box12112_4_gram260_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram260_left := by decide +kernel

private def box12112_4_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram260_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram260_right : Option (Grid 12) := box12112_4_gram260_rightRows.map Grid.ofRows
private theorem box12112_4_gram260_right_eq : splitChild? row12112Orientation.signs box12112_4_gram260_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram260_right := by decide +kernel

private def box12112_4_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram260_left.bind (run row12112Orientation.signs 10 0x9071703290217285752176837283918386328132))).map Grid.toRows)
private def box12112_4_gram261_run0 : Option (Grid 12) := box12112_4_gram261_run0Rows.map Grid.ofRows
private theorem box12112_4_gram261_run0_eq : (box12112_4_gram260_left.bind (run row12112Orientation.signs 10 0x9071703290217285752176837283918386328132)) = box12112_4_gram261_run0 := by decide +kernel

private theorem box12112_4_gram261_run : box12112_4_gram260_left.bind (run row12112Orientation.signs 10 0x9071703290217285752176837283918386328132) = box12112_4_gram261_run0 :=
  box12112_4_gram261_run0_eq

private def box12112_4_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram261_run0 0 0 3 6 (-1035824444089) false).map Grid.toRows)
private def box12112_4_gram261_left : Option (Grid 12) := box12112_4_gram261_leftRows.map Grid.ofRows
private theorem box12112_4_gram261_left_eq : splitChild? row12112Orientation.signs box12112_4_gram261_run0 0 0 3 6 (-1035824444089) false = box12112_4_gram261_left := by decide +kernel

private def box12112_4_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram261_run0 0 0 3 6 (-1035824444089) true).map Grid.toRows)
private def box12112_4_gram261_right : Option (Grid 12) := box12112_4_gram261_rightRows.map Grid.ofRows
private theorem box12112_4_gram261_right_eq : splitChild? row12112Orientation.signs box12112_4_gram261_run0 0 0 3 6 (-1035824444089) true = box12112_4_gram261_right := by decide +kernel

private def box12112_4_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram261_left.bind (run row12112Orientation.signs 23 0x61946132326163216480619480638690648080639071869080637063907186907683906370639362863276326032))).map Grid.toRows)
private def box12112_4_gram262_run0 : Option (Grid 12) := box12112_4_gram262_run0Rows.map Grid.ofRows
private theorem box12112_4_gram262_run0_eq : (box12112_4_gram261_left.bind (run row12112Orientation.signs 23 0x61946132326163216480619480638690648080639071869080637063907186907683906370639362863276326032)) = box12112_4_gram262_run0 := by decide +kernel

private theorem box12112_4_gram262_run : box12112_4_gram261_left.bind (run row12112Orientation.signs 23 0x61946132326163216480619480638690648080639071869080637063907186907683906370639362863276326032) = box12112_4_gram262_run0 :=
  box12112_4_gram262_run0_eq

def box12112_4_gram262 : Tree 12 := .close 23 0x61946132326163216480619480638690648080639071869080637063907186907683906370639362863276326032
private theorem box12112_4_gram262_checked : box12112_4_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram262_run (by decide +kernel)

private def box12112_4_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram261_right.bind (run row12112Orientation.signs 32 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683b2637263816380636582907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032))).map Grid.toRows)
private def box12112_4_gram263_run0 : Option (Grid 12) := box12112_4_gram263_run0Rows.map Grid.ofRows
private theorem box12112_4_gram263_run0_eq : (box12112_4_gram261_right.bind (run row12112Orientation.signs 32 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683b2637263816380636582907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032)) = box12112_4_gram263_run0 := by decide +kernel

private def box12112_4_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram263_run0.bind (run row12112Orientation.signs 18 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683))).map Grid.toRows)
private def box12112_4_gram263_run32 : Option (Grid 12) := box12112_4_gram263_run32Rows.map Grid.ofRows
private theorem box12112_4_gram263_run32_eq : (box12112_4_gram263_run0.bind (run row12112Orientation.signs 18 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683)) = box12112_4_gram263_run32 := by decide +kernel

private theorem box12112_4_gram263_run : box12112_4_gram261_right.bind (run row12112Orientation.signs 50 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683b2637263816380636582907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032) = box12112_4_gram263_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683b2637263816380636582907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032 box12112_4_gram263_run0_eq (box12112_4_gram263_run32_eq)

def box12112_4_gram263 : Tree 12 := .close 50 0x72b1b271b1a5a1947183b563b2637263816365825182b372b17291628690538661947683b2637263816380636582907186906480b3766194768371838163806386906480813080639071869080637063b162907186907683918390637063936261326032
private theorem box12112_4_gram263_checked : box12112_4_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram263_run (by decide +kernel)

def box12112_4_gram261 : Tree 12 := .split 10 0x9071703290217285752176837283918386328132 3 6 (-1035824444089) box12112_4_gram262 box12112_4_gram263
private theorem box12112_4_gram261_checked : box12112_4_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram261_run box12112_4_gram261_left_eq box12112_4_gram261_right_eq box12112_4_gram262_checked box12112_4_gram263_checked

private def box12112_4_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram260_right.bind (run row12112Orientation.signs 12 0x918491626132846163216194648080638632918286528132))).map Grid.toRows)
private def box12112_4_gram264_run0 : Option (Grid 12) := box12112_4_gram264_run0Rows.map Grid.ofRows
private theorem box12112_4_gram264_run0_eq : (box12112_4_gram260_right.bind (run row12112Orientation.signs 12 0x918491626132846163216194648080638632918286528132)) = box12112_4_gram264_run0 := by decide +kernel

private theorem box12112_4_gram264_run : box12112_4_gram260_right.bind (run row12112Orientation.signs 12 0x918491626132846163216194648080638632918286528132) = box12112_4_gram264_run0 :=
  box12112_4_gram264_run0_eq

def box12112_4_gram264 : Tree 12 := .close 12 0x918491626132846163216194648080638632918286528132
private theorem box12112_4_gram264_checked : box12112_4_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram264_run (by decide +kernel)

def box12112_4_gram260 : Tree 12 := .split 6 0x936286526532613260326130 2 8 (-86612758542121) box12112_4_gram261 box12112_4_gram264
private theorem box12112_4_gram260_checked : box12112_4_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram260_run box12112_4_gram260_left_eq box12112_4_gram260_right_eq box12112_4_gram261_checked box12112_4_gram264_checked

def box12112_4_gram254 : Tree 12 := .split 2 0x92717283 3 6 (-13127104326075) box12112_4_gram255 box12112_4_gram260
private theorem box12112_4_gram254_checked : box12112_4_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram253_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram254_run box12112_4_gram254_left_eq box12112_4_gram254_right_eq box12112_4_gram255_checked box12112_4_gram260_checked

private def box12112_4_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram253_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_4_gram265_run0 : Option (Grid 12) := box12112_4_gram265_run0Rows.map Grid.ofRows
private theorem box12112_4_gram265_run0_eq : (box12112_4_gram253_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_4_gram265_run0 := by decide +kernel

private theorem box12112_4_gram265_run : box12112_4_gram253_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_4_gram265_run0 :=
  box12112_4_gram265_run0_eq

def box12112_4_gram265 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_4_gram265_checked : box12112_4_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram265_run (by decide +kernel)

def box12112_4_gram253 : Tree 12 := .split 4 0x5132512050636032 2 8 (-62993015669376) box12112_4_gram254 box12112_4_gram265
private theorem box12112_4_gram253_checked : box12112_4_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram253_run box12112_4_gram253_left_eq box12112_4_gram253_right_eq box12112_4_gram254_checked box12112_4_gram265_checked

def box12112_4_gram245 : Tree 12 := .split 14 0x32102130321021304210321021303210213032102130321072302130 3 6 (-37309664090047) box12112_4_gram246 box12112_4_gram253
theorem box12112_4_gram245_checked : box12112_4_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram245_run box12112_4_gram245_left_eq box12112_4_gram245_right_eq box12112_4_gram246_checked box12112_4_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
