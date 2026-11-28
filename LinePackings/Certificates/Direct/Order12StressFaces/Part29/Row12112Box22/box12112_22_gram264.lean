module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram218_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_22_gram264_run0 : Option (Grid 12) := box12112_22_gram264_run0Rows.map Grid.ofRows
private theorem box12112_22_gram264_run0_eq : (box12112_22_gram218_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_22_gram264_run0 := by decide +kernel

private theorem box12112_22_gram264_run : box12112_22_gram218_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_22_gram264_run0 :=
  box12112_22_gram264_run0_eq

private def box12112_22_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram264_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram264_left : Option (Grid 12) := box12112_22_gram264_leftRows.map Grid.ofRows
private theorem box12112_22_gram264_left_eq : splitChild? row12112Orientation.signs box12112_22_gram264_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram264_left := by decide +kernel

private def box12112_22_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram264_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram264_right : Option (Grid 12) := box12112_22_gram264_rightRows.map Grid.ofRows
private theorem box12112_22_gram264_right_eq : splitChild? row12112Orientation.signs box12112_22_gram264_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram264_right := by decide +kernel

private theorem box12112_22_gram265_run : box12112_22_gram264_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram264_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram264_left

private def box12112_22_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram264_left 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram265_left : Option (Grid 12) := box12112_22_gram265_leftRows.map Grid.ofRows
private theorem box12112_22_gram265_left_eq : splitChild? row12112Orientation.signs box12112_22_gram264_left 0 0 2 3 (38569662837059) false = box12112_22_gram265_left := by decide +kernel

private def box12112_22_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram264_left 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram265_right : Option (Grid 12) := box12112_22_gram265_rightRows.map Grid.ofRows
private theorem box12112_22_gram265_right_eq : splitChild? row12112Orientation.signs box12112_22_gram264_left 0 0 2 3 (38569662837059) true = box12112_22_gram265_right := by decide +kernel

private def box12112_22_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram265_left.bind (run row12112Orientation.signs 4 0x7632421072832130))).map Grid.toRows)
private def box12112_22_gram266_run0 : Option (Grid 12) := box12112_22_gram266_run0Rows.map Grid.ofRows
private theorem box12112_22_gram266_run0_eq : (box12112_22_gram265_left.bind (run row12112Orientation.signs 4 0x7632421072832130)) = box12112_22_gram266_run0 := by decide +kernel

private theorem box12112_22_gram266_run : box12112_22_gram265_left.bind (run row12112Orientation.signs 4 0x7632421072832130) = box12112_22_gram266_run0 :=
  box12112_22_gram266_run0_eq

private def box12112_22_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram266_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram266_left : Option (Grid 12) := box12112_22_gram266_leftRows.map Grid.ofRows
private theorem box12112_22_gram266_left_eq : splitChild? row12112Orientation.signs box12112_22_gram266_run0 0 0 3 6 (6571999275863) false = box12112_22_gram266_left := by decide +kernel

private def box12112_22_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram266_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram266_right : Option (Grid 12) := box12112_22_gram266_rightRows.map Grid.ofRows
private theorem box12112_22_gram266_right_eq : splitChild? row12112Orientation.signs box12112_22_gram266_run0 0 0 3 6 (6571999275863) true = box12112_22_gram266_right := by decide +kernel

private def box12112_22_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram266_left.bind (run row12112Orientation.signs 4 0x7285756376326132))).map Grid.toRows)
private def box12112_22_gram267_run0 : Option (Grid 12) := box12112_22_gram267_run0Rows.map Grid.ofRows
private theorem box12112_22_gram267_run0_eq : (box12112_22_gram266_left.bind (run row12112Orientation.signs 4 0x7285756376326132)) = box12112_22_gram267_run0 := by decide +kernel

private theorem box12112_22_gram267_run : box12112_22_gram266_left.bind (run row12112Orientation.signs 4 0x7285756376326132) = box12112_22_gram267_run0 :=
  box12112_22_gram267_run0_eq

private def box12112_22_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram267_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram267_left : Option (Grid 12) := box12112_22_gram267_leftRows.map Grid.ofRows
private theorem box12112_22_gram267_left_eq : splitChild? row12112Orientation.signs box12112_22_gram267_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram267_left := by decide +kernel

private def box12112_22_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram267_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram267_right : Option (Grid 12) := box12112_22_gram267_rightRows.map Grid.ofRows
private theorem box12112_22_gram267_right_eq : splitChild? row12112Orientation.signs box12112_22_gram267_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram267_right := by decide +kernel

private def box12112_22_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram267_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26391727532728575327283))).map Grid.toRows)
private def box12112_22_gram268_run0 : Option (Grid 12) := box12112_22_gram268_run0Rows.map Grid.ofRows
private theorem box12112_22_gram268_run0_eq : (box12112_22_gram267_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26391727532728575327283)) = box12112_22_gram268_run0 := by decide +kernel

private theorem box12112_22_gram268_run : box12112_22_gram267_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26391727532728575327283) = box12112_22_gram268_run0 :=
  box12112_22_gram268_run0_eq

private def box12112_22_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram268_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram268_left : Option (Grid 12) := box12112_22_gram268_leftRows.map Grid.ofRows
private theorem box12112_22_gram268_left_eq : splitChild? row12112Orientation.signs box12112_22_gram268_run0 0 0 2 3 (32032816621078) false = box12112_22_gram268_left := by decide +kernel

private def box12112_22_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram268_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram268_right : Option (Grid 12) := box12112_22_gram268_rightRows.map Grid.ofRows
private theorem box12112_22_gram268_right_eq : splitChild? row12112Orientation.signs box12112_22_gram268_run0 0 0 2 3 (32032816621078) true = box12112_22_gram268_right := by decide +kernel

private def box12112_22_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram268_left.bind (run row12112Orientation.signs 28 0xb1a4a154b432431054bab563b432b1324251405154bab263b372b4324251421054ba7283b563b2635163b372506265326132513260322130))).map Grid.toRows)
private def box12112_22_gram269_run0 : Option (Grid 12) := box12112_22_gram269_run0Rows.map Grid.ofRows
private theorem box12112_22_gram269_run0_eq : (box12112_22_gram268_left.bind (run row12112Orientation.signs 28 0xb1a4a154b432431054bab563b432b1324251405154bab263b372b4324251421054ba7283b563b2635163b372506265326132513260322130)) = box12112_22_gram269_run0 := by decide +kernel

private theorem box12112_22_gram269_run : box12112_22_gram268_left.bind (run row12112Orientation.signs 28 0xb1a4a154b432431054bab563b432b1324251405154bab263b372b4324251421054ba7283b563b2635163b372506265326132513260322130) = box12112_22_gram269_run0 :=
  box12112_22_gram269_run0_eq

def box12112_22_gram269 : Tree 12 := .close 28 0xb1a4a154b432431054bab563b432b1324251405154bab263b372b4324251421054ba7283b563b2635163b372506265326132513260322130
private theorem box12112_22_gram269_checked : box12112_22_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram269_run (by decide +kernel)

private def box12112_22_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram268_right.bind (run row12112Orientation.signs 12 0xb231b1a5a1949183b563b372936265328132513292712130))).map Grid.toRows)
private def box12112_22_gram270_run0 : Option (Grid 12) := box12112_22_gram270_run0Rows.map Grid.ofRows
private theorem box12112_22_gram270_run0_eq : (box12112_22_gram268_right.bind (run row12112Orientation.signs 12 0xb231b1a5a1949183b563b372936265328132513292712130)) = box12112_22_gram270_run0 := by decide +kernel

private theorem box12112_22_gram270_run : box12112_22_gram268_right.bind (run row12112Orientation.signs 12 0xb231b1a5a1949183b563b372936265328132513292712130) = box12112_22_gram270_run0 :=
  box12112_22_gram270_run0_eq

def box12112_22_gram270 : Tree 12 := .close 12 0xb231b1a5a1949183b563b372936265328132513292712130
private theorem box12112_22_gram270_checked : box12112_22_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram270_run (by decide +kernel)

def box12112_22_gram268 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26391727532728575327283 2 3 (32032816621078) box12112_22_gram269 box12112_22_gram270
private theorem box12112_22_gram268_checked : box12112_22_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram268_run box12112_22_gram268_left_eq box12112_22_gram268_right_eq box12112_22_gram269_checked box12112_22_gram270_checked

private def box12112_22_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram267_right.bind (run row12112Orientation.signs 21 0xb372a2b8a8b5b873b563b263b372b832b263b372a285b263b372b2635163b3726532b263b16572835382))).map Grid.toRows)
private def box12112_22_gram271_run0 : Option (Grid 12) := box12112_22_gram271_run0Rows.map Grid.ofRows
private theorem box12112_22_gram271_run0_eq : (box12112_22_gram267_right.bind (run row12112Orientation.signs 21 0xb372a2b8a8b5b873b563b263b372b832b263b372a285b263b372b2635163b3726532b263b16572835382)) = box12112_22_gram271_run0 := by decide +kernel

private theorem box12112_22_gram271_run : box12112_22_gram267_right.bind (run row12112Orientation.signs 21 0xb372a2b8a8b5b873b563b263b372b832b263b372a285b263b372b2635163b3726532b263b16572835382) = box12112_22_gram271_run0 :=
  box12112_22_gram271_run0_eq

private def box12112_22_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram271_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram271_left : Option (Grid 12) := box12112_22_gram271_leftRows.map Grid.ofRows
private theorem box12112_22_gram271_left_eq : splitChild? row12112Orientation.signs box12112_22_gram271_run0 0 0 2 3 (32032816621078) false = box12112_22_gram271_left := by decide +kernel

private def box12112_22_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram271_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram271_right : Option (Grid 12) := box12112_22_gram271_rightRows.map Grid.ofRows
private theorem box12112_22_gram271_right_eq : splitChild? row12112Orientation.signs box12112_22_gram271_run0 0 0 2 3 (32032816621078) true = box12112_22_gram271_right := by decide +kernel

private def box12112_22_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram271_left.bind (run row12112Orientation.signs 12 0x51bab1a5b56351635382b372a1526532b132613251322130))).map Grid.toRows)
private def box12112_22_gram272_run0 : Option (Grid 12) := box12112_22_gram272_run0Rows.map Grid.ofRows
private theorem box12112_22_gram272_run0_eq : (box12112_22_gram271_left.bind (run row12112Orientation.signs 12 0x51bab1a5b56351635382b372a1526532b132613251322130)) = box12112_22_gram272_run0 := by decide +kernel

private theorem box12112_22_gram272_run : box12112_22_gram271_left.bind (run row12112Orientation.signs 12 0x51bab1a5b56351635382b372a1526532b132613251322130) = box12112_22_gram272_run0 :=
  box12112_22_gram272_run0_eq

def box12112_22_gram272 : Tree 12 := .close 12 0x51bab1a5b56351635382b372a1526532b132613251322130
private theorem box12112_22_gram272_checked : box12112_22_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram271_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram272_run (by decide +kernel)

private def box12112_22_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram271_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_22_gram273_run0 : Option (Grid 12) := box12112_22_gram273_run0Rows.map Grid.ofRows
private theorem box12112_22_gram273_run0_eq : (box12112_22_gram271_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_22_gram273_run0 := by decide +kernel

private theorem box12112_22_gram273_run : box12112_22_gram271_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_22_gram273_run0 :=
  box12112_22_gram273_run0_eq

def box12112_22_gram273 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_22_gram273_checked : box12112_22_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram271_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram273_run (by decide +kernel)

def box12112_22_gram271 : Tree 12 := .split 21 0xb372a2b8a8b5b873b563b263b372b832b263b372a285b263b372b2635163b3726532b263b16572835382 2 3 (32032816621078) box12112_22_gram272 box12112_22_gram273
private theorem box12112_22_gram271_checked : box12112_22_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram271_run box12112_22_gram271_left_eq box12112_22_gram271_right_eq box12112_22_gram272_checked box12112_22_gram273_checked

def box12112_22_gram267 : Tree 12 := .split 4 0x7285756376326132 2 8 (-150992513048509) box12112_22_gram268 box12112_22_gram271
private theorem box12112_22_gram267_checked : box12112_22_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram267_run box12112_22_gram267_left_eq box12112_22_gram267_right_eq box12112_22_gram268_checked box12112_22_gram271_checked

private def box12112_22_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram266_right.bind (run row12112Orientation.signs 10 0xb165b263b3727285753272857563b26386526532))).map Grid.toRows)
private def box12112_22_gram274_run0 : Option (Grid 12) := box12112_22_gram274_run0Rows.map Grid.ofRows
private theorem box12112_22_gram274_run0_eq : (box12112_22_gram266_right.bind (run row12112Orientation.signs 10 0xb165b263b3727285753272857563b26386526532)) = box12112_22_gram274_run0 := by decide +kernel

private theorem box12112_22_gram274_run : box12112_22_gram266_right.bind (run row12112Orientation.signs 10 0xb165b263b3727285753272857563b26386526532) = box12112_22_gram274_run0 :=
  box12112_22_gram274_run0_eq

private def box12112_22_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram274_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram274_left : Option (Grid 12) := box12112_22_gram274_leftRows.map Grid.ofRows
private theorem box12112_22_gram274_left_eq : splitChild? row12112Orientation.signs box12112_22_gram274_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram274_left := by decide +kernel

private def box12112_22_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram274_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram274_right : Option (Grid 12) := box12112_22_gram274_rightRows.map Grid.ofRows
private theorem box12112_22_gram274_right_eq : splitChild? row12112Orientation.signs box12112_22_gram274_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram274_right := by decide +kernel

private def box12112_22_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram274_left.bind (run row12112Orientation.signs 12 0xb3729172b263b3727285b263b37275327283b2635082b372))).map Grid.toRows)
private def box12112_22_gram275_run0 : Option (Grid 12) := box12112_22_gram275_run0Rows.map Grid.ofRows
private theorem box12112_22_gram275_run0_eq : (box12112_22_gram274_left.bind (run row12112Orientation.signs 12 0xb3729172b263b3727285b263b37275327283b2635082b372)) = box12112_22_gram275_run0 := by decide +kernel

private theorem box12112_22_gram275_run : box12112_22_gram274_left.bind (run row12112Orientation.signs 12 0xb3729172b263b3727285b263b37275327283b2635082b372) = box12112_22_gram275_run0 :=
  box12112_22_gram275_run0_eq

private def box12112_22_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram275_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram275_left : Option (Grid 12) := box12112_22_gram275_leftRows.map Grid.ofRows
private theorem box12112_22_gram275_left_eq : splitChild? row12112Orientation.signs box12112_22_gram275_run0 0 0 2 3 (32032816621078) false = box12112_22_gram275_left := by decide +kernel

private def box12112_22_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram275_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram275_right : Option (Grid 12) := box12112_22_gram275_rightRows.map Grid.ofRows
private theorem box12112_22_gram275_right_eq : splitChild? row12112Orientation.signs box12112_22_gram275_run0 0 0 2 3 (32032816621078) true = box12112_22_gram275_right := by decide +kernel

private def box12112_22_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram275_left.bind (run row12112Orientation.signs 32 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372b832b432b132b03242514031431054baa3b6b563b26343b2b3728062a0528632b43242514051421054ba7283b563b2635163b372506286526532613251322130))).map Grid.toRows)
private def box12112_22_gram276_run0 : Option (Grid 12) := box12112_22_gram276_run0Rows.map Grid.ofRows
private theorem box12112_22_gram276_run0_eq : (box12112_22_gram275_left.bind (run row12112Orientation.signs 32 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372b832b432b132b03242514031431054baa3b6b563b26343b2b3728062a0528632b43242514051421054ba7283b563b2635163b372506286526532613251322130)) = box12112_22_gram276_run0 := by decide +kernel

private def box12112_22_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram276_run0.bind (run row12112Orientation.signs 15 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372))).map Grid.toRows)
private def box12112_22_gram276_run32 : Option (Grid 12) := box12112_22_gram276_run32Rows.map Grid.ofRows
private theorem box12112_22_gram276_run32_eq : (box12112_22_gram276_run0.bind (run row12112Orientation.signs 15 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372)) = box12112_22_gram276_run32 := by decide +kernel

private theorem box12112_22_gram276_run : box12112_22_gram275_left.bind (run row12112Orientation.signs 47 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372b832b432b132b03242514031431054baa3b6b563b26343b2b3728062a0528632b43242514051421054ba7283b563b2635163b372506286526532613251322130) = box12112_22_gram276_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372b832b432b132b03242514031431054baa3b6b563b26343b2b3728062a0528632b43242514051421054ba7283b563b2635163b372506286526532613251322130 box12112_22_gram276_run0_eq (box12112_22_gram276_run32_eq)

def box12112_22_gram276 : Tree 12 := .close 47 0xb2a3a253a341a150431051baa0b8a8b5a3b5b1a4a154b563b06343b2b372b832b432b132b03242514031431054baa3b6b563b26343b2b3728062a0528632b43242514051421054ba7283b563b2635163b372506286526532613251322130
private theorem box12112_22_gram276_checked : box12112_22_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram276_run (by decide +kernel)

private def box12112_22_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram275_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram277_run0 : Option (Grid 12) := box12112_22_gram277_run0Rows.map Grid.ofRows
private theorem box12112_22_gram277_run0_eq : (box12112_22_gram275_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_22_gram277_run0 := by decide +kernel

private theorem box12112_22_gram277_run : box12112_22_gram275_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_22_gram277_run0 :=
  box12112_22_gram277_run0_eq

def box12112_22_gram277 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_22_gram277_checked : box12112_22_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram277_run (by decide +kernel)

def box12112_22_gram275 : Tree 12 := .split 12 0xb3729172b263b3727285b263b37275327283b2635082b372 2 3 (32032816621078) box12112_22_gram276 box12112_22_gram277
private theorem box12112_22_gram275_checked : box12112_22_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram275_run box12112_22_gram275_left_eq box12112_22_gram275_right_eq box12112_22_gram276_checked box12112_22_gram277_checked

private def box12112_22_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram274_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b542a543b2a1524251405154baa2b8a8b5b873b372b832b432425154bab563b263b372a3b6a285b263b3726532513253867283b26351635082b3728632))).map Grid.toRows)
private def box12112_22_gram278_run0 : Option (Grid 12) := box12112_22_gram278_run0Rows.map Grid.ofRows
private theorem box12112_22_gram278_run0_eq : (box12112_22_gram274_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b542a543b2a1524251405154baa2b8a8b5b873b372b832b432425154bab563b263b372a3b6a285b263b3726532513253867283b26351635082b3728632)) = box12112_22_gram278_run0 := by decide +kernel

private def box12112_22_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram278_run0.bind (run row12112Orientation.signs 6 0xb1a4b432b132a132a3414231))).map Grid.toRows)
private def box12112_22_gram278_run32 : Option (Grid 12) := box12112_22_gram278_run32Rows.map Grid.ofRows
private theorem box12112_22_gram278_run32_eq : (box12112_22_gram278_run0.bind (run row12112Orientation.signs 6 0xb1a4b432b132a132a3414231)) = box12112_22_gram278_run32 := by decide +kernel

private theorem box12112_22_gram278_run : box12112_22_gram274_right.bind (run row12112Orientation.signs 38 0xb1a4b432b132a132a34142314310a3b542a543b2a1524251405154baa2b8a8b5b873b372b832b432425154bab563b263b372a3b6a285b263b3726532513253867283b26351635082b3728632) = box12112_22_gram278_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4b432b132a132a34142314310a3b542a543b2a1524251405154baa2b8a8b5b873b372b832b432425154bab563b263b372a3b6a285b263b3726532513253867283b26351635082b3728632 box12112_22_gram278_run0_eq (box12112_22_gram278_run32_eq)

def box12112_22_gram278 : Tree 12 := .close 38 0xb1a4b432b132a132a34142314310a3b542a543b2a1524251405154baa2b8a8b5b873b372b832b432425154bab563b263b372a3b6a285b263b3726532513253867283b26351635082b3728632
private theorem box12112_22_gram278_checked : box12112_22_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram278_run (by decide +kernel)

def box12112_22_gram274 : Tree 12 := .split 10 0xb165b263b3727285753272857563b26386526532 2 8 (-150992513048509) box12112_22_gram275 box12112_22_gram278
private theorem box12112_22_gram274_checked : box12112_22_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram274_run box12112_22_gram274_left_eq box12112_22_gram274_right_eq box12112_22_gram275_checked box12112_22_gram278_checked

def box12112_22_gram266 : Tree 12 := .split 4 0x7632421072832130 3 6 (6571999275863) box12112_22_gram267 box12112_22_gram274
private theorem box12112_22_gram266_checked : box12112_22_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram266_run box12112_22_gram266_left_eq box12112_22_gram266_right_eq box12112_22_gram267_checked box12112_22_gram274_checked

private def box12112_22_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram265_right.bind (run row12112Orientation.signs 16 0x753272857532927172857532728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_22_gram279_run0 : Option (Grid 12) := box12112_22_gram279_run0Rows.map Grid.ofRows
private theorem box12112_22_gram279_run0_eq : (box12112_22_gram265_right.bind (run row12112Orientation.signs 16 0x753272857532927172857532728575327285752172837263b162613251322130)) = box12112_22_gram279_run0 := by decide +kernel

private theorem box12112_22_gram279_run : box12112_22_gram265_right.bind (run row12112Orientation.signs 16 0x753272857532927172857532728575327285752172837263b162613251322130) = box12112_22_gram279_run0 :=
  box12112_22_gram279_run0_eq

private def box12112_22_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram279_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram279_left : Option (Grid 12) := box12112_22_gram279_leftRows.map Grid.ofRows
private theorem box12112_22_gram279_left_eq : splitChild? row12112Orientation.signs box12112_22_gram279_run0 0 0 3 6 (6571999275863) false = box12112_22_gram279_left := by decide +kernel

private def box12112_22_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram279_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram279_right : Option (Grid 12) := box12112_22_gram279_rightRows.map Grid.ofRows
private theorem box12112_22_gram279_right_eq : splitChild? row12112Orientation.signs box12112_22_gram279_run0 0 0 3 6 (6571999275863) true = box12112_22_gram279_right := by decide +kernel

private def box12112_22_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram279_left.bind (run row12112Orientation.signs 5 0x86735063936276326032))).map Grid.toRows)
private def box12112_22_gram280_run0 : Option (Grid 12) := box12112_22_gram280_run0Rows.map Grid.ofRows
private theorem box12112_22_gram280_run0_eq : (box12112_22_gram279_left.bind (run row12112Orientation.signs 5 0x86735063936276326032)) = box12112_22_gram280_run0 := by decide +kernel

private theorem box12112_22_gram280_run : box12112_22_gram279_left.bind (run row12112Orientation.signs 5 0x86735063936276326032) = box12112_22_gram280_run0 :=
  box12112_22_gram280_run0_eq

private def box12112_22_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram280_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram280_left : Option (Grid 12) := box12112_22_gram280_leftRows.map Grid.ofRows
private theorem box12112_22_gram280_left_eq : splitChild? row12112Orientation.signs box12112_22_gram280_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram280_left := by decide +kernel

private def box12112_22_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram280_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram280_right : Option (Grid 12) := box12112_22_gram280_rightRows.map Grid.ofRows
private theorem box12112_22_gram280_right_eq : splitChild? row12112Orientation.signs box12112_22_gram280_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram280_right := by decide +kernel

private def box12112_22_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram280_left.bind (run row12112Orientation.signs 32 0x619464916481869064808196908691838673936280527632613250328491927190714031728590659183958293627532713270324391927190719286728391835082815286328132))).map Grid.toRows)
private def box12112_22_gram281_run0 : Option (Grid 12) := box12112_22_gram281_run0Rows.map Grid.ofRows
private theorem box12112_22_gram281_run0_eq : (box12112_22_gram280_left.bind (run row12112Orientation.signs 32 0x619464916481869064808196908691838673936280527632613250328491927190714031728590659183958293627532713270324391927190719286728391835082815286328132)) = box12112_22_gram281_run0 := by decide +kernel

private def box12112_22_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram281_run0.bind (run row12112Orientation.signs 4 0x6194649164818690))).map Grid.toRows)
private def box12112_22_gram281_run32 : Option (Grid 12) := box12112_22_gram281_run32Rows.map Grid.ofRows
private theorem box12112_22_gram281_run32_eq : (box12112_22_gram281_run0.bind (run row12112Orientation.signs 4 0x6194649164818690)) = box12112_22_gram281_run32 := by decide +kernel

private theorem box12112_22_gram281_run : box12112_22_gram280_left.bind (run row12112Orientation.signs 36 0x619464916481869064808196908691838673936280527632613250328491927190714031728590659183958293627532713270324391927190719286728391835082815286328132) = box12112_22_gram281_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464916481869064808196908691838673936280527632613250328491927190714031728590659183958293627532713270324391927190719286728391835082815286328132 box12112_22_gram281_run0_eq (box12112_22_gram281_run32_eq)

def box12112_22_gram281 : Tree 12 := .close 36 0x619464916481869064808196908691838673936280527632613250328491927190714031728590659183958293627532713270324391927190719286728391835082815286328132
private theorem box12112_22_gram281_checked : box12112_22_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram281_run (by decide +kernel)

private def box12112_22_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram280_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_22_gram282_run0 : Option (Grid 12) := box12112_22_gram282_run0Rows.map Grid.ofRows
private theorem box12112_22_gram282_run0_eq : (box12112_22_gram280_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b26375327285)) = box12112_22_gram282_run0 := by decide +kernel

private theorem box12112_22_gram282_run : box12112_22_gram280_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b26375327285) = box12112_22_gram282_run0 :=
  box12112_22_gram282_run0_eq

private def box12112_22_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram282_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram282_left : Option (Grid 12) := box12112_22_gram282_leftRows.map Grid.ofRows
private theorem box12112_22_gram282_left_eq : splitChild? row12112Orientation.signs box12112_22_gram282_run0 0 0 2 3 (45106509053039) false = box12112_22_gram282_left := by decide +kernel

private def box12112_22_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram282_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram282_right : Option (Grid 12) := box12112_22_gram282_rightRows.map Grid.ofRows
private theorem box12112_22_gram282_right_eq : splitChild? row12112Orientation.signs box12112_22_gram282_run0 0 0 2 3 (45106509053039) true = box12112_22_gram282_right := by decide +kernel

private def box12112_22_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram282_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b263b372936265328132713251322130))).map Grid.toRows)
private def box12112_22_gram283_run0 : Option (Grid 12) := box12112_22_gram283_run0Rows.map Grid.ofRows
private theorem box12112_22_gram283_run0_eq : (box12112_22_gram282_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b263b372936265328132713251322130)) = box12112_22_gram283_run0 := by decide +kernel

private theorem box12112_22_gram283_run : box12112_22_gram282_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b263b372936265328132713251322130) = box12112_22_gram283_run0 :=
  box12112_22_gram283_run0_eq

def box12112_22_gram283 : Tree 12 := .close 14 0x21b7b1a5a19472839183b563b263b372936265328132713251322130
private theorem box12112_22_gram283_checked : box12112_22_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram283_run (by decide +kernel)

private def box12112_22_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram282_right.bind (run row12112Orientation.signs 11 0x523151bab1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_22_gram284_run0 : Option (Grid 12) := box12112_22_gram284_run0Rows.map Grid.ofRows
private theorem box12112_22_gram284_run0_eq : (box12112_22_gram282_right.bind (run row12112Orientation.signs 11 0x523151bab1a5a1949183b5636532b132813251322130)) = box12112_22_gram284_run0 := by decide +kernel

private theorem box12112_22_gram284_run : box12112_22_gram282_right.bind (run row12112Orientation.signs 11 0x523151bab1a5a1949183b5636532b132813251322130) = box12112_22_gram284_run0 :=
  box12112_22_gram284_run0_eq

def box12112_22_gram284 : Tree 12 := .close 11 0x523151bab1a5a1949183b5636532b132813251322130
private theorem box12112_22_gram284_checked : box12112_22_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram284_run (by decide +kernel)

def box12112_22_gram282 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b26375327285 2 3 (45106509053039) box12112_22_gram283 box12112_22_gram284
private theorem box12112_22_gram282_checked : box12112_22_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram282_run box12112_22_gram282_left_eq box12112_22_gram282_right_eq box12112_22_gram283_checked box12112_22_gram284_checked

def box12112_22_gram280 : Tree 12 := .split 5 0x86735063936276326032 2 8 (-150992513048509) box12112_22_gram281 box12112_22_gram282
private theorem box12112_22_gram280_checked : box12112_22_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram280_run box12112_22_gram280_left_eq box12112_22_gram280_right_eq box12112_22_gram281_checked box12112_22_gram282_checked

private def box12112_22_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram279_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2636532))).map Grid.toRows)
private def box12112_22_gram285_run0 : Option (Grid 12) := box12112_22_gram285_run0Rows.map Grid.ofRows
private theorem box12112_22_gram285_run0_eq : (box12112_22_gram279_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2636532)) = box12112_22_gram285_run0 := by decide +kernel

private theorem box12112_22_gram285_run : box12112_22_gram279_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2636532) = box12112_22_gram285_run0 :=
  box12112_22_gram285_run0_eq

private def box12112_22_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram285_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram285_left : Option (Grid 12) := box12112_22_gram285_leftRows.map Grid.ofRows
private theorem box12112_22_gram285_left_eq : splitChild? row12112Orientation.signs box12112_22_gram285_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram285_left := by decide +kernel

private def box12112_22_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram285_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram285_right : Option (Grid 12) := box12112_22_gram285_rightRows.map Grid.ofRows
private theorem box12112_22_gram285_right_eq : splitChild? row12112Orientation.signs box12112_22_gram285_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram285_right := by decide +kernel

private def box12112_22_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram285_left.bind (run row12112Orientation.signs 9 0x51baa152a2b1b1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_22_gram286_run0 : Option (Grid 12) := box12112_22_gram286_run0Rows.map Grid.ofRows
private theorem box12112_22_gram286_run0_eq : (box12112_22_gram285_left.bind (run row12112Orientation.signs 9 0x51baa152a2b1b1a5a1949183b563b1328132)) = box12112_22_gram286_run0 := by decide +kernel

private theorem box12112_22_gram286_run : box12112_22_gram285_left.bind (run row12112Orientation.signs 9 0x51baa152a2b1b1a5a1949183b563b1328132) = box12112_22_gram286_run0 :=
  box12112_22_gram286_run0_eq

def box12112_22_gram286 : Tree 12 := .close 9 0x51baa152a2b1b1a5a1949183b563b1328132
private theorem box12112_22_gram286_checked : box12112_22_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram286_run (by decide +kernel)

private def box12112_22_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram285_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b13292719183b263b37293627132927172859183b263b37293627532713292717285b263b37275327285b263b3728132))).map Grid.toRows)
private def box12112_22_gram287_run0 : Option (Grid 12) := box12112_22_gram287_run0Rows.map Grid.ofRows
private theorem box12112_22_gram287_run0_eq : (box12112_22_gram285_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b13292719183b263b37293627132927172859183b263b37293627532713292717285b263b37275327285b263b3728132)) = box12112_22_gram287_run0 := by decide +kernel

private def box12112_22_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram287_run0.bind (run row12112Orientation.signs 26 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b1))).map Grid.toRows)
private def box12112_22_gram287_run32 : Option (Grid 12) := box12112_22_gram287_run32Rows.map Grid.ofRows
private theorem box12112_22_gram287_run32_eq : (box12112_22_gram287_run0.bind (run row12112Orientation.signs 26 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b1)) = box12112_22_gram287_run32 := by decide +kernel

private theorem box12112_22_gram287_run : box12112_22_gram285_right.bind (run row12112Orientation.signs 58 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b13292719183b263b37293627132927172859183b263b37293627532713292717285b263b37275327285b263b3728132) = box12112_22_gram287_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b13292719183b263b37293627132927172859183b263b37293627532713292717285b263b37275327285b263b3728132 box12112_22_gram287_run0_eq (box12112_22_gram287_run32_eq)

def box12112_22_gram287 : Tree 12 := .close 58 0x325151bab1a5b563b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b13292719183b263b37293627132927172859183b263b37293627532713292717285b263b37275327285b263b3728132
private theorem box12112_22_gram287_checked : box12112_22_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram287_run (by decide +kernel)

def box12112_22_gram285 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2636532 2 8 (-150992513048509) box12112_22_gram286 box12112_22_gram287
private theorem box12112_22_gram285_checked : box12112_22_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram285_run box12112_22_gram285_left_eq box12112_22_gram285_right_eq box12112_22_gram286_checked box12112_22_gram287_checked

def box12112_22_gram279 : Tree 12 := .split 16 0x753272857532927172857532728575327285752172837263b162613251322130 3 6 (6571999275863) box12112_22_gram280 box12112_22_gram285
private theorem box12112_22_gram279_checked : box12112_22_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram279_run box12112_22_gram279_left_eq box12112_22_gram279_right_eq box12112_22_gram280_checked box12112_22_gram285_checked

def box12112_22_gram265 : Tree 12 := .split 0 0x0 2 3 (38569662837059) box12112_22_gram266 box12112_22_gram279
private theorem box12112_22_gram265_checked : box12112_22_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram265_run box12112_22_gram265_left_eq box12112_22_gram265_right_eq box12112_22_gram266_checked box12112_22_gram279_checked

private def box12112_22_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram264_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_22_gram288_run0 : Option (Grid 12) := box12112_22_gram288_run0Rows.map Grid.ofRows
private theorem box12112_22_gram288_run0_eq : (box12112_22_gram264_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_22_gram288_run0 := by decide +kernel

private theorem box12112_22_gram288_run : box12112_22_gram264_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_22_gram288_run0 :=
  box12112_22_gram288_run0_eq

private def box12112_22_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram288_run0 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram288_left : Option (Grid 12) := box12112_22_gram288_leftRows.map Grid.ofRows
private theorem box12112_22_gram288_left_eq : splitChild? row12112Orientation.signs box12112_22_gram288_run0 0 0 2 3 (38569662837059) false = box12112_22_gram288_left := by decide +kernel

private def box12112_22_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram288_run0 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram288_right : Option (Grid 12) := box12112_22_gram288_rightRows.map Grid.ofRows
private theorem box12112_22_gram288_right_eq : splitChild? row12112Orientation.signs box12112_22_gram288_run0 0 0 2 3 (38569662837059) true = box12112_22_gram288_right := by decide +kernel

private def box12112_22_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram288_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b2635163b372b8326532b263b372b263b37281325386b276b16576837283726381638632653261322130))).map Grid.toRows)
private def box12112_22_gram289_run0 : Option (Grid 12) := box12112_22_gram289_run0Rows.map Grid.ofRows
private theorem box12112_22_gram289_run0_eq : (box12112_22_gram288_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b2635163b372b8326532b263b372b263b37281325386b276b16576837283726381638632653261322130)) = box12112_22_gram289_run0 := by decide +kernel

private def box12112_22_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram289_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873))).map Grid.toRows)
private def box12112_22_gram289_run32 : Option (Grid 12) := box12112_22_gram289_run32Rows.map Grid.ofRows
private theorem box12112_22_gram289_run32_eq : (box12112_22_gram289_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873)) = box12112_22_gram289_run32 := by decide +kernel

private theorem box12112_22_gram289_run : box12112_22_gram288_left.bind (run row12112Orientation.signs 36 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b2635163b372b8326532b263b372b263b37281325386b276b16576837283726381638632653261322130) = box12112_22_gram289_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b2635163b372b8326532b263b372b263b37281325386b276b16576837283726381638632653261322130 box12112_22_gram289_run0_eq (box12112_22_gram289_run32_eq)

def box12112_22_gram289 : Tree 12 := .close 36 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b2635163b372b8326532b263b372b263b37281325386b276b16576837283726381638632653261322130
private theorem box12112_22_gram289_checked : box12112_22_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram289_run (by decide +kernel)

private def box12112_22_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram288_right.bind (run row12112Orientation.signs 3 0x421076832130))).map Grid.toRows)
private def box12112_22_gram290_run0 : Option (Grid 12) := box12112_22_gram290_run0Rows.map Grid.ofRows
private theorem box12112_22_gram290_run0_eq : (box12112_22_gram288_right.bind (run row12112Orientation.signs 3 0x421076832130)) = box12112_22_gram290_run0 := by decide +kernel

private theorem box12112_22_gram290_run : box12112_22_gram288_right.bind (run row12112Orientation.signs 3 0x421076832130) = box12112_22_gram290_run0 :=
  box12112_22_gram290_run0_eq

private def box12112_22_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram290_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram290_left : Option (Grid 12) := box12112_22_gram290_leftRows.map Grid.ofRows
private theorem box12112_22_gram290_left_eq : splitChild? row12112Orientation.signs box12112_22_gram290_run0 0 0 3 6 (6571999275863) false = box12112_22_gram290_left := by decide +kernel

private def box12112_22_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram290_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram290_right : Option (Grid 12) := box12112_22_gram290_rightRows.map Grid.ofRows
private theorem box12112_22_gram290_right_eq : splitChild? row12112Orientation.signs box12112_22_gram290_run0 0 0 3 6 (6571999275863) true = box12112_22_gram290_right := by decide +kernel

private def box12112_22_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram290_left.bind (run row12112Orientation.signs 12 0xb263b372b263b163b372b276768372837263816386326132))).map Grid.toRows)
private def box12112_22_gram291_run0 : Option (Grid 12) := box12112_22_gram291_run0Rows.map Grid.ofRows
private theorem box12112_22_gram291_run0_eq : (box12112_22_gram290_left.bind (run row12112Orientation.signs 12 0xb263b372b263b163b372b276768372837263816386326132)) = box12112_22_gram291_run0 := by decide +kernel

private theorem box12112_22_gram291_run : box12112_22_gram290_left.bind (run row12112Orientation.signs 12 0xb263b372b263b163b372b276768372837263816386326132) = box12112_22_gram291_run0 :=
  box12112_22_gram291_run0_eq

private def box12112_22_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram291_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram291_left : Option (Grid 12) := box12112_22_gram291_leftRows.map Grid.ofRows
private theorem box12112_22_gram291_left_eq : splitChild? row12112Orientation.signs box12112_22_gram291_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram291_left := by decide +kernel

private def box12112_22_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram291_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram291_right : Option (Grid 12) := box12112_22_gram291_rightRows.map Grid.ofRows
private theorem box12112_22_gram291_right_eq : splitChild? row12112Orientation.signs box12112_22_gram291_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram291_right := by decide +kernel

private def box12112_22_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram291_left.bind (run row12112Orientation.signs 25 0x825151bab1a5b563b372a152a2b1b1a5a152b132a2b8a8b5a285b873b563b263b372b832653251327283b2635382b3728132))).map Grid.toRows)
private def box12112_22_gram292_run0 : Option (Grid 12) := box12112_22_gram292_run0Rows.map Grid.ofRows
private theorem box12112_22_gram292_run0_eq : (box12112_22_gram291_left.bind (run row12112Orientation.signs 25 0x825151bab1a5b563b372a152a2b1b1a5a152b132a2b8a8b5a285b873b563b263b372b832653251327283b2635382b3728132)) = box12112_22_gram292_run0 := by decide +kernel

private theorem box12112_22_gram292_run : box12112_22_gram291_left.bind (run row12112Orientation.signs 25 0x825151bab1a5b563b372a152a2b1b1a5a152b132a2b8a8b5a285b873b563b263b372b832653251327283b2635382b3728132) = box12112_22_gram292_run0 :=
  box12112_22_gram292_run0_eq

def box12112_22_gram292 : Tree 12 := .close 25 0x825151bab1a5b563b372a152a2b1b1a5a152b132a2b8a8b5a285b873b563b263b372b832653251327283b2635382b3728132
private theorem box12112_22_gram292_checked : box12112_22_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram292_run (by decide +kernel)

private def box12112_22_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram291_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b263b372b83286326532))).map Grid.toRows)
private def box12112_22_gram293_run0 : Option (Grid 12) := box12112_22_gram293_run0Rows.map Grid.ofRows
private theorem box12112_22_gram293_run0_eq : (box12112_22_gram291_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b263b372b83286326532)) = box12112_22_gram293_run0 := by decide +kernel

private theorem box12112_22_gram293_run : box12112_22_gram291_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b263b372b83286326532) = box12112_22_gram293_run0 :=
  box12112_22_gram293_run0_eq

def box12112_22_gram293 : Tree 12 := .close 19 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b263b372b83286326532
private theorem box12112_22_gram293_checked : box12112_22_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram293_run (by decide +kernel)

def box12112_22_gram291 : Tree 12 := .split 12 0xb263b372b263b163b372b276768372837263816386326132 2 8 (-128174959840616) box12112_22_gram292 box12112_22_gram293
private theorem box12112_22_gram291_checked : box12112_22_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram291_run box12112_22_gram291_left_eq box12112_22_gram291_right_eq box12112_22_gram292_checked box12112_22_gram293_checked

private def box12112_22_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram290_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532b1325132425154baa2b85386a8b5b873b563b2637263b372b832653276b3b263b372b263b372b263b163b372513253867283726386327683b263865265326132))).map Grid.toRows)
private def box12112_22_gram294_run0 : Option (Grid 12) := box12112_22_gram294_run0Rows.map Grid.ofRows
private theorem box12112_22_gram294_run0_eq : (box12112_22_gram290_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532b1325132425154baa2b85386a8b5b873b563b2637263b372b832653276b3b263b372b263b372b263b163b372513253867283726386327683b263865265326132)) = box12112_22_gram294_run0 := by decide +kernel

private def box12112_22_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram294_run0.bind (run row12112Orientation.signs 20 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532))).map Grid.toRows)
private def box12112_22_gram294_run32 : Option (Grid 12) := box12112_22_gram294_run32Rows.map Grid.ofRows
private theorem box12112_22_gram294_run32_eq : (box12112_22_gram294_run0.bind (run row12112Orientation.signs 20 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532)) = box12112_22_gram294_run32 := by decide +kernel

private theorem box12112_22_gram294_run : box12112_22_gram290_right.bind (run row12112Orientation.signs 52 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532b1325132425154baa2b85386a8b5b873b563b2637263b372b832653276b3b263b372b263b372b263b163b372513253867283726386327683b263865265326132) = box12112_22_gram294_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532b1325132425154baa2b85386a8b5b873b563b2637263b372b832653276b3b263b372b263b372b263b163b372513253867283726386327683b263865265326132 box12112_22_gram294_run0_eq (box12112_22_gram294_run32_eq)

def box12112_22_gram294 : Tree 12 := .close 52 0xb1a4a154b432543242b154614251431051baa152b132a2b14031b1a5b563b26343b2b372a1526532b1325132425154baa2b85386a8b5b873b563b2637263b372b832653276b3b263b372b263b372b263b163b372513253867283726386327683b263865265326132
private theorem box12112_22_gram294_checked : box12112_22_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram294_run (by decide +kernel)

def box12112_22_gram290 : Tree 12 := .split 3 0x421076832130 3 6 (6571999275863) box12112_22_gram291 box12112_22_gram294
private theorem box12112_22_gram290_checked : box12112_22_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram290_run box12112_22_gram290_left_eq box12112_22_gram290_right_eq box12112_22_gram291_checked box12112_22_gram294_checked

def box12112_22_gram288 : Tree 12 := .split 1 0x8652 2 3 (38569662837059) box12112_22_gram289 box12112_22_gram290
private theorem box12112_22_gram288_checked : box12112_22_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram288_run box12112_22_gram288_left_eq box12112_22_gram288_right_eq box12112_22_gram289_checked box12112_22_gram290_checked

def box12112_22_gram264 : Tree 12 := .split 4 0x5163516265326132 2 8 (-139583736444562) box12112_22_gram265 box12112_22_gram288
theorem box12112_22_gram264_checked : box12112_22_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram218_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram264_run box12112_22_gram264_left_eq box12112_22_gram264_right_eq box12112_22_gram265_checked box12112_22_gram288_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
