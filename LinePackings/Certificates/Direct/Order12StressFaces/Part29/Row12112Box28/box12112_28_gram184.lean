module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram183_left.bind (run row12112Orientation.signs 1 0xb082))).map Grid.toRows)
private def box12112_28_gram184_run0 : Option (Grid 12) := box12112_28_gram184_run0Rows.map Grid.ofRows
private theorem box12112_28_gram184_run0_eq : (box12112_28_gram183_left.bind (run row12112Orientation.signs 1 0xb082)) = box12112_28_gram184_run0 := by decide +kernel

private theorem box12112_28_gram184_run : box12112_28_gram183_left.bind (run row12112Orientation.signs 1 0xb082) = box12112_28_gram184_run0 :=
  box12112_28_gram184_run0_eq

private def box12112_28_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram184_run0 0 0 3 6 (-2567969841817) false).map Grid.toRows)
private def box12112_28_gram184_left : Option (Grid 12) := box12112_28_gram184_leftRows.map Grid.ofRows
private theorem box12112_28_gram184_left_eq : splitChild? row12112Orientation.signs box12112_28_gram184_run0 0 0 3 6 (-2567969841817) false = box12112_28_gram184_left := by decide +kernel

private def box12112_28_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram184_run0 0 0 3 6 (-2567969841817) true).map Grid.toRows)
private def box12112_28_gram184_right : Option (Grid 12) := box12112_28_gram184_rightRows.map Grid.ofRows
private theorem box12112_28_gram184_right_eq : splitChild? row12112Orientation.signs box12112_28_gram184_run0 0 0 3 6 (-2567969841817) true = box12112_28_gram184_right := by decide +kernel

private def box12112_28_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram184_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_28_gram185_run0 : Option (Grid 12) := box12112_28_gram185_run0Rows.map Grid.ofRows
private theorem box12112_28_gram185_run0_eq : (box12112_28_gram184_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_28_gram185_run0 := by decide +kernel

private theorem box12112_28_gram185_run : box12112_28_gram184_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_28_gram185_run0 :=
  box12112_28_gram185_run0_eq

private def box12112_28_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram185_run0 0 0 2 8 (-180680850166745) false).map Grid.toRows)
private def box12112_28_gram185_left : Option (Grid 12) := box12112_28_gram185_leftRows.map Grid.ofRows
private theorem box12112_28_gram185_left_eq : splitChild? row12112Orientation.signs box12112_28_gram185_run0 0 0 2 8 (-180680850166745) false = box12112_28_gram185_left := by decide +kernel

private def box12112_28_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram185_run0 0 0 2 8 (-180680850166745) true).map Grid.toRows)
private def box12112_28_gram185_right : Option (Grid 12) := box12112_28_gram185_rightRows.map Grid.ofRows
private theorem box12112_28_gram185_right_eq : splitChild? row12112Orientation.signs box12112_28_gram185_run0 0 0 2 8 (-180680850166745) true = box12112_28_gram185_right := by decide +kernel

private def box12112_28_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram185_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram186_run0 : Option (Grid 12) := box12112_28_gram186_run0Rows.map Grid.ofRows
private theorem box12112_28_gram186_run0_eq : (box12112_28_gram185_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram186_run0 := by decide +kernel

private theorem box12112_28_gram186_run : box12112_28_gram185_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram186_run0 :=
  box12112_28_gram186_run0_eq

def box12112_28_gram186 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram186_checked : box12112_28_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram186_run (by decide +kernel)

private theorem box12112_28_gram187_run : box12112_28_gram185_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram185_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram185_right

private def box12112_28_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram185_right 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram187_left : Option (Grid 12) := box12112_28_gram187_leftRows.map Grid.ofRows
private theorem box12112_28_gram187_left_eq : splitChild? row12112Orientation.signs box12112_28_gram185_right 0 0 3 6 (-14329785043531) false = box12112_28_gram187_left := by decide +kernel

private def box12112_28_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram185_right 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram187_right : Option (Grid 12) := box12112_28_gram187_rightRows.map Grid.ofRows
private theorem box12112_28_gram187_right_eq : splitChild? row12112Orientation.signs box12112_28_gram185_right 0 0 3 6 (-14329785043531) true = box12112_28_gram187_right := by decide +kernel

private def box12112_28_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram187_left.bind (run row12112Orientation.signs 8 0x72857563653292867683728386738632))).map Grid.toRows)
private def box12112_28_gram188_run0 : Option (Grid 12) := box12112_28_gram188_run0Rows.map Grid.ofRows
private theorem box12112_28_gram188_run0_eq : (box12112_28_gram187_left.bind (run row12112Orientation.signs 8 0x72857563653292867683728386738632)) = box12112_28_gram188_run0 := by decide +kernel

private theorem box12112_28_gram188_run : box12112_28_gram187_left.bind (run row12112Orientation.signs 8 0x72857563653292867683728386738632) = box12112_28_gram188_run0 :=
  box12112_28_gram188_run0_eq

private def box12112_28_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram188_run0 0 0 2 3 (39663178208327) false).map Grid.toRows)
private def box12112_28_gram188_left : Option (Grid 12) := box12112_28_gram188_leftRows.map Grid.ofRows
private theorem box12112_28_gram188_left_eq : splitChild? row12112Orientation.signs box12112_28_gram188_run0 0 0 2 3 (39663178208327) false = box12112_28_gram188_left := by decide +kernel

private def box12112_28_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram188_run0 0 0 2 3 (39663178208327) true).map Grid.toRows)
private def box12112_28_gram188_right : Option (Grid 12) := box12112_28_gram188_rightRows.map Grid.ofRows
private theorem box12112_28_gram188_right_eq : splitChild? row12112Orientation.signs box12112_28_gram188_run0 0 0 2 3 (39663178208327) true = box12112_28_gram188_right := by decide +kernel

private def box12112_28_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram188_left.bind (run row12112Orientation.signs 32 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031619781969176a28572859365b26381637163216376327532653261979586917690767285a1947283756353829172506265328132713261328032703260322130))).map Grid.toRows)
private def box12112_28_gram189_run0 : Option (Grid 12) := box12112_28_gram189_run0Rows.map Grid.ofRows
private theorem box12112_28_gram189_run0_eq : (box12112_28_gram188_left.bind (run row12112Orientation.signs 32 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031619781969176a28572859365b26381637163216376327532653261979586917690767285a1947283756353829172506265328132713261328032703260322130)) = box12112_28_gram189_run0 := by decide +kernel

private def box12112_28_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram189_run0.bind (run row12112Orientation.signs 23 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031))).map Grid.toRows)
private def box12112_28_gram189_run32 : Option (Grid 12) := box12112_28_gram189_run32Rows.map Grid.ofRows
private theorem box12112_28_gram189_run32_eq : (box12112_28_gram189_run0.bind (run row12112Orientation.signs 23 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031)) = box12112_28_gram189_run32 := by decide +kernel

private theorem box12112_28_gram189_run : box12112_28_gram188_left.bind (run row12112Orientation.signs 55 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031619781969176a28572859365b26381637163216376327532653261979586917690767285a1947283756353829172506265328132713261328032703260322130) = box12112_28_gram189_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031619781969176a28572859365b26381637163216376327532653261979586917690767285a1947283756353829172506265328132713261328032703260322130 box12112_28_gram189_run0_eq (box12112_28_gram189_run32_eq)

private def box12112_28_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram189_run32 0 0 2 8 (-172366984286601) false).map Grid.toRows)
private def box12112_28_gram189_left : Option (Grid 12) := box12112_28_gram189_leftRows.map Grid.ofRows
private theorem box12112_28_gram189_left_eq : splitChild? row12112Orientation.signs box12112_28_gram189_run32 0 0 2 8 (-172366984286601) false = box12112_28_gram189_left := by decide +kernel

private def box12112_28_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram189_run32 0 0 2 8 (-172366984286601) true).map Grid.toRows)
private def box12112_28_gram189_right : Option (Grid 12) := box12112_28_gram189_rightRows.map Grid.ofRows
private theorem box12112_28_gram189_right_eq : splitChild? row12112Orientation.signs box12112_28_gram189_run32 0 0 2 8 (-172366984286601) true = box12112_28_gram189_right := by decide +kernel

private def box12112_28_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram189_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram190_run0 : Option (Grid 12) := box12112_28_gram190_run0Rows.map Grid.ofRows
private theorem box12112_28_gram190_run0_eq : (box12112_28_gram189_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram190_run0 := by decide +kernel

private theorem box12112_28_gram190_run : box12112_28_gram189_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram190_run0 :=
  box12112_28_gram190_run0_eq

def box12112_28_gram190 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram190_checked : box12112_28_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram190_run (by decide +kernel)

private def box12112_28_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram189_right.bind (run row12112Orientation.signs 32 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783b87342639582a172917275326532713240819271a721432184906098b3879286a2857285a87593659065a1947583b873426395825382508281328032a7214321))).map Grid.toRows)
private def box12112_28_gram191_run0 : Option (Grid 12) := box12112_28_gram191_run0Rows.map Grid.ofRows
private theorem box12112_28_gram191_run0_eq : (box12112_28_gram189_right.bind (run row12112Orientation.signs 32 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783b87342639582a172917275326532713240819271a721432184906098b3879286a2857285a87593659065a1947583b873426395825382508281328032a7214321)) = box12112_28_gram191_run0 := by decide +kernel

private def box12112_28_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram191_run0.bind (run row12112Orientation.signs 32 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783))).map Grid.toRows)
private def box12112_28_gram191_run32 : Option (Grid 12) := box12112_28_gram191_run32Rows.map Grid.ofRows
private theorem box12112_28_gram191_run32_eq : (box12112_28_gram191_run0.bind (run row12112Orientation.signs 32 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783)) = box12112_28_gram191_run32 := by decide +kernel

private def box12112_28_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram191_run32.bind (run row12112Orientation.signs 11 0x719691a4a972a172a73271329271a321a1632163a653))).map Grid.toRows)
private def box12112_28_gram191_run64 : Option (Grid 12) := box12112_28_gram191_run64Rows.map Grid.ofRows
private theorem box12112_28_gram191_run64_eq : (box12112_28_gram191_run32.bind (run row12112Orientation.signs 11 0x719691a4a972a172a73271329271a321a1632163a653)) = box12112_28_gram191_run64 := by decide +kernel

private theorem box12112_28_gram191_run : box12112_28_gram189_right.bind (run row12112Orientation.signs 75 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783b87342639582a172917275326532713240819271a721432184906098b3879286a2857285a87593659065a1947583b873426395825382508281328032a7214321) = box12112_28_gram191_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783b87342639582a172917275326532713240819271a721432184906098b3879286a2857285a87593659065a1947583b873426395825382508281328032a7214321 box12112_28_gram191_run0_eq (run_from_eq row12112Orientation.signs 32 11 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783 box12112_28_gram191_run32_eq (box12112_28_gram191_run64_eq))

def box12112_28_gram191 : Tree 12 := .close 75 0x719691a4a972a172a73271329271a321a1632163a653a253a372a7327132a321a3b761977285a194a98497832163a253a17275327132a341a721432184904398a3b76197b387a2857285a87593659065a194a9849783b87342639582a172917275326532713240819271a721432184906098b3879286a2857285a87593659065a1947583b873426395825382508281328032a7214321
private theorem box12112_28_gram191_checked : box12112_28_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram191_run (by decide +kernel)

def box12112_28_gram189 : Tree 12 := .split 55 0x42969176a285a8757163216364814081a721849064808491439140819271907181967082b3728132703284916031619781969176a28572859365b26381637163216376327532653261979586917690767285a1947283756353829172506265328132713261328032703260322130 2 8 (-172366984286601) box12112_28_gram190 box12112_28_gram191
private theorem box12112_28_gram189_checked : box12112_28_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram189_run box12112_28_gram189_left_eq box12112_28_gram189_right_eq box12112_28_gram190_checked box12112_28_gram191_checked

private def box12112_28_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram188_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram192_run0 : Option (Grid 12) := box12112_28_gram192_run0Rows.map Grid.ofRows
private theorem box12112_28_gram192_run0_eq : (box12112_28_gram188_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram192_run0 := by decide +kernel

private theorem box12112_28_gram192_run : box12112_28_gram188_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram192_run0 :=
  box12112_28_gram192_run0_eq

def box12112_28_gram192 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram192_checked : box12112_28_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram192_run (by decide +kernel)

def box12112_28_gram188 : Tree 12 := .split 8 0x72857563653292867683728386738632 2 3 (39663178208327) box12112_28_gram189 box12112_28_gram192
private theorem box12112_28_gram188_checked : box12112_28_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram188_run box12112_28_gram188_left_eq box12112_28_gram188_right_eq box12112_28_gram189_checked box12112_28_gram192_checked

private def box12112_28_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram187_right.bind (run row12112Orientation.signs 2 0x7683b173))).map Grid.toRows)
private def box12112_28_gram193_run0 : Option (Grid 12) := box12112_28_gram193_run0Rows.map Grid.ofRows
private theorem box12112_28_gram193_run0_eq : (box12112_28_gram187_right.bind (run row12112Orientation.signs 2 0x7683b173)) = box12112_28_gram193_run0 := by decide +kernel

private theorem box12112_28_gram193_run : box12112_28_gram187_right.bind (run row12112Orientation.signs 2 0x7683b173) = box12112_28_gram193_run0 :=
  box12112_28_gram193_run0_eq

private def box12112_28_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram193_run0 0 0 2 3 (39663178208327) false).map Grid.toRows)
private def box12112_28_gram193_left : Option (Grid 12) := box12112_28_gram193_leftRows.map Grid.ofRows
private theorem box12112_28_gram193_left_eq : splitChild? row12112Orientation.signs box12112_28_gram193_run0 0 0 2 3 (39663178208327) false = box12112_28_gram193_left := by decide +kernel

private def box12112_28_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram193_run0 0 0 2 3 (39663178208327) true).map Grid.toRows)
private def box12112_28_gram193_right : Option (Grid 12) := box12112_28_gram193_rightRows.map Grid.ofRows
private theorem box12112_28_gram193_right_eq : splitChild? row12112Orientation.signs box12112_28_gram193_run0 0 0 2 3 (39663178208327) true = box12112_28_gram193_right := by decide +kernel

private def box12112_28_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram193_left.bind (run row12112Orientation.signs 32 0xb387b873b387b873b387b873b387b873b082b387b873b372b263b372b387a194b873b263b3879176b863b372917276327132b38772857283b8637563b2635382506265326132513260322130))).map Grid.toRows)
private def box12112_28_gram194_run0 : Option (Grid 12) := box12112_28_gram194_run0Rows.map Grid.ofRows
private theorem box12112_28_gram194_run0_eq : (box12112_28_gram193_left.bind (run row12112Orientation.signs 32 0xb387b873b387b873b387b873b387b873b082b387b873b372b263b372b387a194b873b263b3879176b863b372917276327132b38772857283b8637563b2635382506265326132513260322130)) = box12112_28_gram194_run0 := by decide +kernel

private def box12112_28_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram194_run0.bind (run row12112Orientation.signs 6 0xb387b873b387b873b387b873))).map Grid.toRows)
private def box12112_28_gram194_run32 : Option (Grid 12) := box12112_28_gram194_run32Rows.map Grid.ofRows
private theorem box12112_28_gram194_run32_eq : (box12112_28_gram194_run0.bind (run row12112Orientation.signs 6 0xb387b873b387b873b387b873)) = box12112_28_gram194_run32 := by decide +kernel

private theorem box12112_28_gram194_run : box12112_28_gram193_left.bind (run row12112Orientation.signs 38 0xb387b873b387b873b387b873b387b873b082b387b873b372b263b372b387a194b873b263b3879176b863b372917276327132b38772857283b8637563b2635382506265326132513260322130) = box12112_28_gram194_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb387b873b387b873b387b873b387b873b082b387b873b372b263b372b387a194b873b263b3879176b863b372917276327132b38772857283b8637563b2635382506265326132513260322130 box12112_28_gram194_run0_eq (box12112_28_gram194_run32_eq)

private def box12112_28_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram194_run32 0 0 2 8 (-172366984286601) false).map Grid.toRows)
private def box12112_28_gram194_left : Option (Grid 12) := box12112_28_gram194_leftRows.map Grid.ofRows
private theorem box12112_28_gram194_left_eq : splitChild? row12112Orientation.signs box12112_28_gram194_run32 0 0 2 8 (-172366984286601) false = box12112_28_gram194_left := by decide +kernel

private def box12112_28_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram194_run32 0 0 2 8 (-172366984286601) true).map Grid.toRows)
private def box12112_28_gram194_right : Option (Grid 12) := box12112_28_gram194_rightRows.map Grid.ofRows
private theorem box12112_28_gram194_right_eq : splitChild? row12112Orientation.signs box12112_28_gram194_run32 0 0 2 8 (-172366984286601) true = box12112_28_gram194_right := by decide +kernel

private def box12112_28_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram194_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram195_run0 : Option (Grid 12) := box12112_28_gram195_run0Rows.map Grid.ofRows
private theorem box12112_28_gram195_run0_eq : (box12112_28_gram194_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram195_run0 := by decide +kernel

private theorem box12112_28_gram195_run : box12112_28_gram194_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram195_run0 :=
  box12112_28_gram195_run0_eq

def box12112_28_gram195 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram195_checked : box12112_28_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram194_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram195_run (by decide +kernel)

private def box12112_28_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram194_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051a721a3b761979286a2857285a8758673b263b37291727632753271329271a7219286a28572858673b2635163b37276327532653272857583b263538250828032))).map Grid.toRows)
private def box12112_28_gram196_run0 : Option (Grid 12) := box12112_28_gram196_run0Rows.map Grid.ofRows
private theorem box12112_28_gram196_run0_eq : (box12112_28_gram194_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051a721a3b761979286a2857285a8758673b263b37291727632753271329271a7219286a28572858673b2635163b37276327532653272857583b263538250828032)) = box12112_28_gram196_run0 := by decide +kernel

private def box12112_28_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram196_run0.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051))).map Grid.toRows)
private def box12112_28_gram196_run32 : Option (Grid 12) := box12112_28_gram196_run32Rows.map Grid.ofRows
private theorem box12112_28_gram196_run32_eq : (box12112_28_gram196_run0.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051)) = box12112_28_gram196_run32 := by decide +kernel

private def box12112_28_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram196_run32.bind (run row12112Orientation.signs 14 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563))).map Grid.toRows)
private def box12112_28_gram196_run64 : Option (Grid 12) := box12112_28_gram196_run64Rows.map Grid.ofRows
private theorem box12112_28_gram196_run64_eq : (box12112_28_gram196_run32.bind (run row12112Orientation.signs 14 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563)) = box12112_28_gram196_run64 := by decide +kernel

private theorem box12112_28_gram196_run : box12112_28_gram194_right.bind (run row12112Orientation.signs 78 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051a721a3b761979286a2857285a8758673b263b37291727632753271329271a7219286a28572858673b2635163b37276327532653272857583b263538250828032) = box12112_28_gram196_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051a721a3b761979286a2857285a8758673b263b37291727632753271329271a7219286a28572858673b2635163b37276327532653272857583b263538250828032 box12112_28_gram196_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051 box12112_28_gram196_run32_eq (box12112_28_gram196_run64_eq))

def box12112_28_gram196 : Tree 12 := .close 78 0x51baa1b6b1a5a194a653b132a941a321a150a310a0b8a285a194b563b063b872b372a051a941a850a150a0b8b263b063b872b372a850a0b8b2635163b063b872b37291729271a850a0b8b263b063b872b372a875b263a053b372a051a721a3b761979286a2857285a8758673b263b37291727632753271329271a7219286a28572858673b2635163b37276327532653272857583b263538250828032
private theorem box12112_28_gram196_checked : box12112_28_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram194_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram196_run (by decide +kernel)

def box12112_28_gram194 : Tree 12 := .split 38 0xb387b873b387b873b387b873b387b873b082b387b873b372b263b372b387a194b873b263b3879176b863b372917276327132b38772857283b8637563b2635382506265326132513260322130 2 8 (-172366984286601) box12112_28_gram195 box12112_28_gram196
private theorem box12112_28_gram194_checked : box12112_28_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram193_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram194_run box12112_28_gram194_left_eq box12112_28_gram194_right_eq box12112_28_gram195_checked box12112_28_gram196_checked

private def box12112_28_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram193_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram197_run0 : Option (Grid 12) := box12112_28_gram197_run0Rows.map Grid.ofRows
private theorem box12112_28_gram197_run0_eq : (box12112_28_gram193_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram197_run0 := by decide +kernel

private theorem box12112_28_gram197_run : box12112_28_gram193_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram197_run0 :=
  box12112_28_gram197_run0_eq

def box12112_28_gram197 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram197_checked : box12112_28_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram193_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram197_run (by decide +kernel)

def box12112_28_gram193 : Tree 12 := .split 2 0x7683b173 2 3 (39663178208327) box12112_28_gram194 box12112_28_gram197
private theorem box12112_28_gram193_checked : box12112_28_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram193_run box12112_28_gram193_left_eq box12112_28_gram193_right_eq box12112_28_gram194_checked box12112_28_gram197_checked

def box12112_28_gram187 : Tree 12 := .split 0 0x0 3 6 (-14329785043531) box12112_28_gram188 box12112_28_gram193
private theorem box12112_28_gram187_checked : box12112_28_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram187_run box12112_28_gram187_left_eq box12112_28_gram187_right_eq box12112_28_gram188_checked box12112_28_gram193_checked

def box12112_28_gram185 : Tree 12 := .split 1 0x8632 2 8 (-180680850166745) box12112_28_gram186 box12112_28_gram187
private theorem box12112_28_gram185_checked : box12112_28_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram185_run box12112_28_gram185_left_eq box12112_28_gram185_right_eq box12112_28_gram186_checked box12112_28_gram187_checked

private theorem box12112_28_gram198_run : box12112_28_gram184_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram184_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram184_right

private def box12112_28_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram184_right 0 0 2 8 (-184374339376372) false).map Grid.toRows)
private def box12112_28_gram198_left : Option (Grid 12) := box12112_28_gram198_leftRows.map Grid.ofRows
private theorem box12112_28_gram198_left_eq : splitChild? row12112Orientation.signs box12112_28_gram184_right 0 0 2 8 (-184374339376372) false = box12112_28_gram198_left := by decide +kernel

private def box12112_28_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram184_right 0 0 2 8 (-184374339376372) true).map Grid.toRows)
private def box12112_28_gram198_right : Option (Grid 12) := box12112_28_gram198_rightRows.map Grid.ofRows
private theorem box12112_28_gram198_right_eq : splitChild? row12112Orientation.signs box12112_28_gram184_right 0 0 2 8 (-184374339376372) true = box12112_28_gram198_right := by decide +kernel

private def box12112_28_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram198_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram199_run0 : Option (Grid 12) := box12112_28_gram199_run0Rows.map Grid.ofRows
private theorem box12112_28_gram199_run0_eq : (box12112_28_gram198_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram199_run0 := by decide +kernel

private theorem box12112_28_gram199_run : box12112_28_gram198_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram199_run0 :=
  box12112_28_gram199_run0_eq

def box12112_28_gram199 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram199_checked : box12112_28_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram199_run (by decide +kernel)

private theorem box12112_28_gram200_run : box12112_28_gram198_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram198_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram198_right

private def box12112_28_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram198_right 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram200_left : Option (Grid 12) := box12112_28_gram200_leftRows.map Grid.ofRows
private theorem box12112_28_gram200_left_eq : splitChild? row12112Orientation.signs box12112_28_gram198_right 0 0 3 6 (9193845359897) false = box12112_28_gram200_left := by decide +kernel

private def box12112_28_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram198_right 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram200_right : Option (Grid 12) := box12112_28_gram200_rightRows.map Grid.ofRows
private theorem box12112_28_gram200_right_eq : splitChild? row12112Orientation.signs box12112_28_gram198_right 0 0 3 6 (9193845359897) true = box12112_28_gram200_right := by decide +kernel

private def box12112_28_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram200_left.bind (run row12112Orientation.signs 3 0xb387b8638632))).map Grid.toRows)
private def box12112_28_gram201_run0 : Option (Grid 12) := box12112_28_gram201_run0Rows.map Grid.ofRows
private theorem box12112_28_gram201_run0_eq : (box12112_28_gram200_left.bind (run row12112Orientation.signs 3 0xb387b8638632)) = box12112_28_gram201_run0 := by decide +kernel

private theorem box12112_28_gram201_run : box12112_28_gram200_left.bind (run row12112Orientation.signs 3 0xb387b8638632) = box12112_28_gram201_run0 :=
  box12112_28_gram201_run0_eq

private def box12112_28_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram201_run0 0 0 2 3 (40004281471059) false).map Grid.toRows)
private def box12112_28_gram201_left : Option (Grid 12) := box12112_28_gram201_leftRows.map Grid.ofRows
private theorem box12112_28_gram201_left_eq : splitChild? row12112Orientation.signs box12112_28_gram201_run0 0 0 2 3 (40004281471059) false = box12112_28_gram201_left := by decide +kernel

private def box12112_28_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram201_run0 0 0 2 3 (40004281471059) true).map Grid.toRows)
private def box12112_28_gram201_right : Option (Grid 12) := box12112_28_gram201_rightRows.map Grid.ofRows
private theorem box12112_28_gram201_right_eq : splitChild? row12112Orientation.signs box12112_28_gram201_run0 0 0 2 3 (40004281471059) true = box12112_28_gram201_right := by decide +kernel

private def box12112_28_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram201_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2637632b3877283b8635382506265326132513260322130))).map Grid.toRows)
private def box12112_28_gram202_run0 : Option (Grid 12) := box12112_28_gram202_run0Rows.map Grid.ofRows
private theorem box12112_28_gram202_run0_eq : (box12112_28_gram201_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2637632b3877283b8635382506265326132513260322130)) = box12112_28_gram202_run0 := by decide +kernel

private def box12112_28_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram202_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_28_gram202_run32 : Option (Grid 12) := box12112_28_gram202_run32Rows.map Grid.ofRows
private theorem box12112_28_gram202_run32_eq : (box12112_28_gram202_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_28_gram202_run32 := by decide +kernel

private theorem box12112_28_gram202_run : box12112_28_gram201_left.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2637632b3877283b8635382506265326132513260322130) = box12112_28_gram202_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2637632b3877283b8635382506265326132513260322130 box12112_28_gram202_run0_eq (box12112_28_gram202_run32_eq)

private def box12112_28_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram202_run32 0 0 2 8 (-174213728891415) false).map Grid.toRows)
private def box12112_28_gram202_left : Option (Grid 12) := box12112_28_gram202_leftRows.map Grid.ofRows
private theorem box12112_28_gram202_left_eq : splitChild? row12112Orientation.signs box12112_28_gram202_run32 0 0 2 8 (-174213728891415) false = box12112_28_gram202_left := by decide +kernel

private def box12112_28_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram202_run32 0 0 2 8 (-174213728891415) true).map Grid.toRows)
private def box12112_28_gram202_right : Option (Grid 12) := box12112_28_gram202_rightRows.map Grid.ofRows
private theorem box12112_28_gram202_right_eq : splitChild? row12112Orientation.signs box12112_28_gram202_run32 0 0 2 8 (-174213728891415) true = box12112_28_gram202_right := by decide +kernel

private def box12112_28_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram202_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram203_run0 : Option (Grid 12) := box12112_28_gram203_run0Rows.map Grid.ofRows
private theorem box12112_28_gram203_run0_eq : (box12112_28_gram202_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram203_run0 := by decide +kernel

private theorem box12112_28_gram203_run : box12112_28_gram202_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram203_run0 :=
  box12112_28_gram203_run0_eq

def box12112_28_gram203 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram203_checked : box12112_28_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram203_run (by decide +kernel)

private def box12112_28_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram202_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285b563b263b063b0827082b872b3729172763275329271a051a194b263b1635163b372917265327132703292867285b8637563b2638653a7b253825082b3728032))).map Grid.toRows)
private def box12112_28_gram204_run0 : Option (Grid 12) := box12112_28_gram204_run0Rows.map Grid.ofRows
private theorem box12112_28_gram204_run0_eq : (box12112_28_gram202_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285b563b263b063b0827082b872b3729172763275329271a051a194b263b1635163b372917265327132703292867285b8637563b2638653a7b253825082b3728032)) = box12112_28_gram204_run0 := by decide +kernel

private def box12112_28_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram204_run0.bind (run row12112Orientation.signs 28 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285))).map Grid.toRows)
private def box12112_28_gram204_run32 : Option (Grid 12) := box12112_28_gram204_run32Rows.map Grid.ofRows
private theorem box12112_28_gram204_run32_eq : (box12112_28_gram204_run0.bind (run row12112Orientation.signs 28 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285)) = box12112_28_gram204_run32 := by decide +kernel

private theorem box12112_28_gram204_run : box12112_28_gram202_right.bind (run row12112Orientation.signs 60 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285b563b263b063b0827082b872b3729172763275329271a051a194b263b1635163b372917265327132703292867285b8637563b2638653a7b253825082b3728032) = box12112_28_gram204_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285b563b263b063b0827082b872b3729172763275329271a051a194b263b1635163b372917265327132703292867285b8637563b2638653a7b253825082b3728032 box12112_28_gram204_run0_eq (box12112_28_gram204_run32_eq)

def box12112_28_gram204 : Tree 12 := .close 60 0x51baa1b6b1a5a194b563a653b3729172b132a321a150a310a0b8a3b79286a285a1948673b263b063b872b372a850a150a0b8a0b7a8b57285b563b263b063b0827082b872b3729172763275329271a051a194b263b1635163b372917265327132703292867285b8637563b2638653a7b253825082b3728032
private theorem box12112_28_gram204_checked : box12112_28_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram204_run (by decide +kernel)

def box12112_28_gram202 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2637632b3877283b8635382506265326132513260322130 2 8 (-174213728891415) box12112_28_gram203 box12112_28_gram204
private theorem box12112_28_gram202_checked : box12112_28_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram202_run box12112_28_gram202_left_eq box12112_28_gram202_right_eq box12112_28_gram203_checked box12112_28_gram204_checked

private def box12112_28_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram201_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram205_run0 : Option (Grid 12) := box12112_28_gram205_run0Rows.map Grid.ofRows
private theorem box12112_28_gram205_run0_eq : (box12112_28_gram201_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram205_run0 := by decide +kernel

private theorem box12112_28_gram205_run : box12112_28_gram201_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram205_run0 :=
  box12112_28_gram205_run0_eq

def box12112_28_gram205 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram205_checked : box12112_28_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram205_run (by decide +kernel)

def box12112_28_gram201 : Tree 12 := .split 3 0xb387b8638632 2 3 (40004281471059) box12112_28_gram202 box12112_28_gram205
private theorem box12112_28_gram201_checked : box12112_28_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram201_run box12112_28_gram201_left_eq box12112_28_gram201_right_eq box12112_28_gram202_checked box12112_28_gram205_checked

private def box12112_28_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram200_right.bind (run row12112Orientation.signs 9 0x60323280806276838673b173863260323280))).map Grid.toRows)
private def box12112_28_gram206_run0 : Option (Grid 12) := box12112_28_gram206_run0Rows.map Grid.ofRows
private theorem box12112_28_gram206_run0_eq : (box12112_28_gram200_right.bind (run row12112Orientation.signs 9 0x60323280806276838673b173863260323280)) = box12112_28_gram206_run0 := by decide +kernel

private theorem box12112_28_gram206_run : box12112_28_gram200_right.bind (run row12112Orientation.signs 9 0x60323280806276838673b173863260323280) = box12112_28_gram206_run0 :=
  box12112_28_gram206_run0_eq

private def box12112_28_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram206_run0 0 0 2 8 (-174213728891415) false).map Grid.toRows)
private def box12112_28_gram206_left : Option (Grid 12) := box12112_28_gram206_leftRows.map Grid.ofRows
private theorem box12112_28_gram206_left_eq : splitChild? row12112Orientation.signs box12112_28_gram206_run0 0 0 2 8 (-174213728891415) false = box12112_28_gram206_left := by decide +kernel

private def box12112_28_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram206_run0 0 0 2 8 (-174213728891415) true).map Grid.toRows)
private def box12112_28_gram206_right : Option (Grid 12) := box12112_28_gram206_rightRows.map Grid.ofRows
private theorem box12112_28_gram206_right_eq : splitChild? row12112Orientation.signs box12112_28_gram206_run0 0 0 2 8 (-174213728891415) true = box12112_28_gram206_right := by decide +kernel

private def box12112_28_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram206_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram207_run0 : Option (Grid 12) := box12112_28_gram207_run0Rows.map Grid.ofRows
private theorem box12112_28_gram207_run0_eq : (box12112_28_gram206_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram207_run0 := by decide +kernel

private theorem box12112_28_gram207_run : box12112_28_gram206_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram207_run0 :=
  box12112_28_gram207_run0_eq

def box12112_28_gram207 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram207_checked : box12112_28_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram207_run (by decide +kernel)

private def box12112_28_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram206_right.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b372806260528632763265323280728590657683728386737563b2639582538290628062605286327632653232802130b387928692857285b863756353825082806286326532))).map Grid.toRows)
private def box12112_28_gram208_run0 : Option (Grid 12) := box12112_28_gram208_run0Rows.map Grid.ofRows
private theorem box12112_28_gram208_run0_eq : (box12112_28_gram206_right.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b372806260528632763265323280728590657683728386737563b2639582538290628062605286327632653232802130b387928692857285b863756353825082806286326532)) = box12112_28_gram208_run0 := by decide +kernel

private def box12112_28_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run0.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b37280626052))).map Grid.toRows)
private def box12112_28_gram208_run32 : Option (Grid 12) := box12112_28_gram208_run32Rows.map Grid.ofRows
private theorem box12112_28_gram208_run32_eq : (box12112_28_gram208_run0.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b37280626052)) = box12112_28_gram208_run32 := by decide +kernel

private def box12112_28_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run32.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280))).map Grid.toRows)
private def box12112_28_gram208_run64 : Option (Grid 12) := box12112_28_gram208_run64Rows.map Grid.ofRows
private theorem box12112_28_gram208_run64_eq : (box12112_28_gram208_run32.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280)) = box12112_28_gram208_run64 := by decide +kernel

private def box12112_28_gram208_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run64.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673))).map Grid.toRows)
private def box12112_28_gram208_run96 : Option (Grid 12) := box12112_28_gram208_run96Rows.map Grid.ofRows
private theorem box12112_28_gram208_run96_eq : (box12112_28_gram208_run64.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673)) = box12112_28_gram208_run96 := by decide +kernel

private def box12112_28_gram208_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run96.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a172806250626052763265327132703260329071))).map Grid.toRows)
private def box12112_28_gram208_run128 : Option (Grid 12) := box12112_28_gram208_run128Rows.map Grid.ofRows
private theorem box12112_28_gram208_run128_eq : (box12112_28_gram208_run96.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a172806250626052763265327132703260329071)) = box12112_28_gram208_run128 := by decide +kernel

private def box12112_28_gram208_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run128.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a194))).map Grid.toRows)
private def box12112_28_gram208_run160 : Option (Grid 12) := box12112_28_gram208_run160Rows.map Grid.ofRows
private theorem box12112_28_gram208_run160_eq : (box12112_28_gram208_run128.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a194)) = box12112_28_gram208_run160 := by decide +kernel

private def box12112_28_gram208_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run160.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a194))).map Grid.toRows)
private def box12112_28_gram208_run192 : Option (Grid 12) := box12112_28_gram208_run192Rows.map Grid.ofRows
private theorem box12112_28_gram208_run192_eq : (box12112_28_gram208_run160.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a194)) = box12112_28_gram208_run192 := by decide +kernel

private def box12112_28_gram208_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run192.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563))).map Grid.toRows)
private def box12112_28_gram208_run224 : Option (Grid 12) := box12112_28_gram208_run224Rows.map Grid.ofRows
private theorem box12112_28_gram208_run224_eq : (box12112_28_gram208_run192.bind (run row12112Orientation.signs 32 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563)) = box12112_28_gram208_run224 := by decide +kernel

private def box12112_28_gram208_run256Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_run224.bind (run row12112Orientation.signs 12 0xa0b8a3b79286a8b572859265a19472838673b563b2635163))).map Grid.toRows)
private def box12112_28_gram208_run256 : Option (Grid 12) := box12112_28_gram208_run256Rows.map Grid.ofRows
private theorem box12112_28_gram208_run256_eq : (box12112_28_gram208_run224.bind (run row12112Orientation.signs 12 0xa0b8a3b79286a8b572859265a19472838673b563b2635163)) = box12112_28_gram208_run256 := by decide +kernel

private theorem box12112_28_gram208_run : box12112_28_gram206_right.bind (run row12112Orientation.signs 268 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b372806260528632763265323280728590657683728386737563b2639582538290628062605286327632653232802130b387928692857285b863756353825082806286326532) = box12112_28_gram208_run256 :=
  run_from_eq row12112Orientation.signs 32 236 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b372806260528632763265323280728590657683728386737563b2639582538290628062605286327632653232802130b387928692857285b863756353825082806286326532 box12112_28_gram208_run0_eq (run_from_eq row12112Orientation.signs 32 204 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b37280626052 box12112_28_gram208_run32_eq (run_from_eq row12112Orientation.signs 32 172 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280 box12112_28_gram208_run64_eq (run_from_eq row12112Orientation.signs 32 140 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673 box12112_28_gram208_run96_eq (run_from_eq row12112Orientation.signs 32 108 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a172806250626052763265327132703260329071 box12112_28_gram208_run128_eq (run_from_eq row12112Orientation.signs 32 76 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a194 box12112_28_gram208_run160_eq (run_from_eq row12112Orientation.signs 32 44 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a194 box12112_28_gram208_run192_eq (run_from_eq row12112Orientation.signs 32 12 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563 box12112_28_gram208_run224_eq (box12112_28_gram208_run256_eq))))))))

private def box12112_28_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram208_run256 0 0 2 3 (35951518144021) false).map Grid.toRows)
private def box12112_28_gram208_left : Option (Grid 12) := box12112_28_gram208_leftRows.map Grid.ofRows
private theorem box12112_28_gram208_left_eq : splitChild? row12112Orientation.signs box12112_28_gram208_run256 0 0 2 3 (35951518144021) false = box12112_28_gram208_left := by decide +kernel

private def box12112_28_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram208_run256 0 0 2 3 (35951518144021) true).map Grid.toRows)
private def box12112_28_gram208_right : Option (Grid 12) := box12112_28_gram208_rightRows.map Grid.ofRows
private theorem box12112_28_gram208_right_eq : splitChild? row12112Orientation.signs box12112_28_gram208_run256 0 0 2 3 (35951518144021) true = box12112_28_gram208_right := by decide +kernel

private def box12112_28_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_left.bind (run row12112Orientation.signs 32 0x10a3a3b2b3a2b372a2b1a251a051a321a150215051baa3b8a2b8a0b8a8b5a3b5b1a5a2857285a1947583b563b2635163b0635382b37291725062b8326532b13271326132513280326032a051a15051302130))).map Grid.toRows)
private def box12112_28_gram209_run0 : Option (Grid 12) := box12112_28_gram209_run0Rows.map Grid.ofRows
private theorem box12112_28_gram209_run0_eq : (box12112_28_gram208_left.bind (run row12112Orientation.signs 32 0x10a3a3b2b3a2b372a2b1a251a051a321a150215051baa3b8a2b8a0b8a8b5a3b5b1a5a2857285a1947583b563b2635163b0635382b37291725062b8326532b13271326132513280326032a051a15051302130)) = box12112_28_gram209_run0 := by decide +kernel

private def box12112_28_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram209_run0.bind (run row12112Orientation.signs 9 0x10a3a3b2b3a2b372a2b1a251a051a321a150))).map Grid.toRows)
private def box12112_28_gram209_run32 : Option (Grid 12) := box12112_28_gram209_run32Rows.map Grid.ofRows
private theorem box12112_28_gram209_run32_eq : (box12112_28_gram209_run0.bind (run row12112Orientation.signs 9 0x10a3a3b2b3a2b372a2b1a251a051a321a150)) = box12112_28_gram209_run32 := by decide +kernel

private theorem box12112_28_gram209_run : box12112_28_gram208_left.bind (run row12112Orientation.signs 41 0x10a3a3b2b3a2b372a2b1a251a051a321a150215051baa3b8a2b8a0b8a8b5a3b5b1a5a2857285a1947583b563b2635163b0635382b37291725062b8326532b13271326132513280326032a051a15051302130) = box12112_28_gram209_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x10a3a3b2b3a2b372a2b1a251a051a321a150215051baa3b8a2b8a0b8a8b5a3b5b1a5a2857285a1947583b563b2635163b0635382b37291725062b8326532b13271326132513280326032a051a15051302130 box12112_28_gram209_run0_eq (box12112_28_gram209_run32_eq)

def box12112_28_gram209 : Tree 12 := .close 41 0x10a3a3b2b3a2b372a2b1a251a051a321a150215051baa3b8a2b8a0b8a8b5a3b5b1a5a2857285a1947583b563b2635163b0635382b37291725062b8326532b13271326132513280326032a051a15051302130
private theorem box12112_28_gram209_checked : box12112_28_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram209_run (by decide +kernel)

private def box12112_28_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram208_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram210_run0 : Option (Grid 12) := box12112_28_gram210_run0Rows.map Grid.ofRows
private theorem box12112_28_gram210_run0_eq : (box12112_28_gram208_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram210_run0 := by decide +kernel

private theorem box12112_28_gram210_run : box12112_28_gram208_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram210_run0 :=
  box12112_28_gram210_run0_eq

def box12112_28_gram210 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram210_checked : box12112_28_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram210_run (by decide +kernel)

def box12112_28_gram208 : Tree 12 := .split 268 0xa0b8a3b79286a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b832863276326532713261326032a051a721958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280a15051302130a0b892869086a8b572859265a19472838673b563b2635163b0635382b3729172806250626052b83286327632653271326132703260329071a051958075803280513021309286908672859265a19472838673b263b3729172806250626052863276326532713270326032758032807285926572838673b263b372a17280625062605276326532713270326032907195807580328092869086a285728572838673b26351635382b37291728062506260528632763265327132613270326032907175803280a8b57285926572838673b563b263b872b372917280625062605276326532713270326032958075803280728572838673b263b37280625062a05260527632653270326032907175803280513021307285728386737563b263a7b25382b372917280625062605276326532703260323280928690867285768372838673b8637563b2635382b372806260528632763265323280728590657683728386737563b2639582538290628062605286327632653232802130b387928692857285b863756353825082806286326532 2 3 (35951518144021) box12112_28_gram209 box12112_28_gram210
private theorem box12112_28_gram208_checked : box12112_28_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram208_run box12112_28_gram208_left_eq box12112_28_gram208_right_eq box12112_28_gram209_checked box12112_28_gram210_checked

def box12112_28_gram206 : Tree 12 := .split 9 0x60323280806276838673b173863260323280 2 8 (-174213728891415) box12112_28_gram207 box12112_28_gram208
private theorem box12112_28_gram206_checked : box12112_28_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram206_run box12112_28_gram206_left_eq box12112_28_gram206_right_eq box12112_28_gram207_checked box12112_28_gram208_checked

def box12112_28_gram200 : Tree 12 := .split 0 0x0 3 6 (9193845359897) box12112_28_gram201 box12112_28_gram206
private theorem box12112_28_gram200_checked : box12112_28_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram200_run box12112_28_gram200_left_eq box12112_28_gram200_right_eq box12112_28_gram201_checked box12112_28_gram206_checked

def box12112_28_gram198 : Tree 12 := .split 0 0x0 2 8 (-184374339376372) box12112_28_gram199 box12112_28_gram200
private theorem box12112_28_gram198_checked : box12112_28_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram198_run box12112_28_gram198_left_eq box12112_28_gram198_right_eq box12112_28_gram199_checked box12112_28_gram200_checked

def box12112_28_gram184 : Tree 12 := .split 1 0xb082 3 6 (-2567969841817) box12112_28_gram185 box12112_28_gram198
theorem box12112_28_gram184_checked : box12112_28_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram184_run box12112_28_gram184_left_eq box12112_28_gram184_right_eq box12112_28_gram185_checked box12112_28_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
