module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram264_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_15_gram265_run0 : Option (Grid 12) := box12112_15_gram265_run0Rows.map Grid.ofRows
private theorem box12112_15_gram265_run0_eq : (box12112_15_gram264_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_15_gram265_run0 := by decide +kernel

private theorem box12112_15_gram265_run : box12112_15_gram264_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_15_gram265_run0 :=
  box12112_15_gram265_run0_eq

private def box12112_15_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram265_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram265_left : Option (Grid 12) := box12112_15_gram265_leftRows.map Grid.ofRows
private theorem box12112_15_gram265_left_eq : splitChild? row12112Orientation.signs box12112_15_gram265_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram265_left := by decide +kernel

private def box12112_15_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram265_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram265_right : Option (Grid 12) := box12112_15_gram265_rightRows.map Grid.ofRows
private theorem box12112_15_gram265_right_eq : splitChild? row12112Orientation.signs box12112_15_gram265_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram265_right := by decide +kernel

private theorem box12112_15_gram266_run : box12112_15_gram265_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram265_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram265_left

private def box12112_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram265_left 0 0 2 3 (54195746474102) false).map Grid.toRows)
private def box12112_15_gram266_left : Option (Grid 12) := box12112_15_gram266_leftRows.map Grid.ofRows
private theorem box12112_15_gram266_left_eq : splitChild? row12112Orientation.signs box12112_15_gram265_left 0 0 2 3 (54195746474102) false = box12112_15_gram266_left := by decide +kernel

private def box12112_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram265_left 0 0 2 3 (54195746474102) true).map Grid.toRows)
private def box12112_15_gram266_right : Option (Grid 12) := box12112_15_gram266_rightRows.map Grid.ofRows
private theorem box12112_15_gram266_right_eq : splitChild? row12112Orientation.signs box12112_15_gram265_left 0 0 2 3 (54195746474102) true = box12112_15_gram266_right := by decide +kernel

private def box12112_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram266_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_15_gram267_run0 : Option (Grid 12) := box12112_15_gram267_run0Rows.map Grid.ofRows
private theorem box12112_15_gram267_run0_eq : (box12112_15_gram266_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_15_gram267_run0 := by decide +kernel

private theorem box12112_15_gram267_run : box12112_15_gram266_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_15_gram267_run0 :=
  box12112_15_gram267_run0_eq

private def box12112_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram267_run0 0 0 3 6 (-56193265633395) false).map Grid.toRows)
private def box12112_15_gram267_left : Option (Grid 12) := box12112_15_gram267_leftRows.map Grid.ofRows
private theorem box12112_15_gram267_left_eq : splitChild? row12112Orientation.signs box12112_15_gram267_run0 0 0 3 6 (-56193265633395) false = box12112_15_gram267_left := by decide +kernel

private def box12112_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram267_run0 0 0 3 6 (-56193265633395) true).map Grid.toRows)
private def box12112_15_gram267_right : Option (Grid 12) := box12112_15_gram267_rightRows.map Grid.ofRows
private theorem box12112_15_gram267_right_eq : splitChild? row12112Orientation.signs box12112_15_gram267_run0 0 0 3 6 (-56193265633395) true = box12112_15_gram267_right := by decide +kernel

private def box12112_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram267_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_15_gram268_run0 : Option (Grid 12) := box12112_15_gram268_run0Rows.map Grid.ofRows
private theorem box12112_15_gram268_run0_eq : (box12112_15_gram267_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_15_gram268_run0 := by decide +kernel

private theorem box12112_15_gram268_run : box12112_15_gram267_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_15_gram268_run0 :=
  box12112_15_gram268_run0_eq

private def box12112_15_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram268_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram268_left : Option (Grid 12) := box12112_15_gram268_leftRows.map Grid.ofRows
private theorem box12112_15_gram268_left_eq : splitChild? row12112Orientation.signs box12112_15_gram268_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram268_left := by decide +kernel

private def box12112_15_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram268_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram268_right : Option (Grid 12) := box12112_15_gram268_rightRows.map Grid.ofRows
private theorem box12112_15_gram268_right_eq : splitChild? row12112Orientation.signs box12112_15_gram268_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram268_right := by decide +kernel

private def box12112_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram268_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram269_run0 : Option (Grid 12) := box12112_15_gram269_run0Rows.map Grid.ofRows
private theorem box12112_15_gram269_run0_eq : (box12112_15_gram268_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram269_run0 := by decide +kernel

private theorem box12112_15_gram269_run : box12112_15_gram268_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram269_run0 :=
  box12112_15_gram269_run0_eq

private def box12112_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram269_run0 0 0 2 3 (37942160983611) false).map Grid.toRows)
private def box12112_15_gram269_left : Option (Grid 12) := box12112_15_gram269_leftRows.map Grid.ofRows
private theorem box12112_15_gram269_left_eq : splitChild? row12112Orientation.signs box12112_15_gram269_run0 0 0 2 3 (37942160983611) false = box12112_15_gram269_left := by decide +kernel

private def box12112_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram269_run0 0 0 2 3 (37942160983611) true).map Grid.toRows)
private def box12112_15_gram269_right : Option (Grid 12) := box12112_15_gram269_rightRows.map Grid.ofRows
private theorem box12112_15_gram269_right_eq : splitChild? row12112Orientation.signs box12112_15_gram269_run0 0 0 2 3 (37942160983611) true = box12112_15_gram269_right := by decide +kernel

private def box12112_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram269_left.bind (run row12112Orientation.signs 31 0x4283426364824382843243214263438242818431431042964231403164804310429684314031648043104031438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_15_gram270_run0 : Option (Grid 12) := box12112_15_gram270_run0Rows.map Grid.ofRows
private theorem box12112_15_gram270_run0_eq : (box12112_15_gram269_left.bind (run row12112Orientation.signs 31 0x4283426364824382843243214263438242818431431042964231403164804310429684314031648043104031438192839362813292868163863261322130)) = box12112_15_gram270_run0 := by decide +kernel

private theorem box12112_15_gram270_run : box12112_15_gram269_left.bind (run row12112Orientation.signs 31 0x4283426364824382843243214263438242818431431042964231403164804310429684314031648043104031438192839362813292868163863261322130) = box12112_15_gram270_run0 :=
  box12112_15_gram270_run0_eq

def box12112_15_gram270 : Tree 12 := .close 31 0x4283426364824382843243214263438242818431431042964231403164804310429684314031648043104031438192839362813292868163863261322130
private theorem box12112_15_gram270_checked : box12112_15_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram270_run (by decide +kernel)

private def box12112_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram269_right.bind (run row12112Orientation.signs 10 0x92837283b2639362516261325132503292712130))).map Grid.toRows)
private def box12112_15_gram271_run0 : Option (Grid 12) := box12112_15_gram271_run0Rows.map Grid.ofRows
private theorem box12112_15_gram271_run0_eq : (box12112_15_gram269_right.bind (run row12112Orientation.signs 10 0x92837283b2639362516261325132503292712130)) = box12112_15_gram271_run0 := by decide +kernel

private theorem box12112_15_gram271_run : box12112_15_gram269_right.bind (run row12112Orientation.signs 10 0x92837283b2639362516261325132503292712130) = box12112_15_gram271_run0 :=
  box12112_15_gram271_run0_eq

private def box12112_15_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram271_run0 0 0 3 6 (-68144930907366) false).map Grid.toRows)
private def box12112_15_gram271_left : Option (Grid 12) := box12112_15_gram271_leftRows.map Grid.ofRows
private theorem box12112_15_gram271_left_eq : splitChild? row12112Orientation.signs box12112_15_gram271_run0 0 0 3 6 (-68144930907366) false = box12112_15_gram271_left := by decide +kernel

private def box12112_15_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram271_run0 0 0 3 6 (-68144930907366) true).map Grid.toRows)
private def box12112_15_gram271_right : Option (Grid 12) := box12112_15_gram271_rightRows.map Grid.ofRows
private theorem box12112_15_gram271_right_eq : splitChild? row12112Orientation.signs box12112_15_gram271_run0 0 0 3 6 (-68144930907366) true = box12112_15_gram271_right := by decide +kernel

private def box12112_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram271_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632))).map Grid.toRows)
private def box12112_15_gram272_run0 : Option (Grid 12) := box12112_15_gram272_run0Rows.map Grid.ofRows
private theorem box12112_15_gram272_run0_eq : (box12112_15_gram271_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632)) = box12112_15_gram272_run0 := by decide +kernel

private theorem box12112_15_gram272_run : box12112_15_gram271_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632) = box12112_15_gram272_run0 :=
  box12112_15_gram272_run0_eq

def box12112_15_gram272 : Tree 12 := .close 6 0x829692869276768392638632
private theorem box12112_15_gram272_checked : box12112_15_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram271_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram272_run (by decide +kernel)

private def box12112_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram271_right.bind (run row12112Orientation.signs 2 0x65326032))).map Grid.toRows)
private def box12112_15_gram273_run0 : Option (Grid 12) := box12112_15_gram273_run0Rows.map Grid.ofRows
private theorem box12112_15_gram273_run0_eq : (box12112_15_gram271_right.bind (run row12112Orientation.signs 2 0x65326032)) = box12112_15_gram273_run0 := by decide +kernel

private theorem box12112_15_gram273_run : box12112_15_gram271_right.bind (run row12112Orientation.signs 2 0x65326032) = box12112_15_gram273_run0 :=
  box12112_15_gram273_run0_eq

private def box12112_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram273_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram273_left : Option (Grid 12) := box12112_15_gram273_leftRows.map Grid.ofRows
private theorem box12112_15_gram273_left_eq : splitChild? row12112Orientation.signs box12112_15_gram273_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram273_left := by decide +kernel

private def box12112_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram273_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram273_right : Option (Grid 12) := box12112_15_gram273_rightRows.map Grid.ofRows
private theorem box12112_15_gram273_right_eq : splitChild? row12112Orientation.signs box12112_15_gram273_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram273_right := by decide +kernel

private def box12112_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram273_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632))).map Grid.toRows)
private def box12112_15_gram274_run0 : Option (Grid 12) := box12112_15_gram274_run0Rows.map Grid.ofRows
private theorem box12112_15_gram274_run0_eq : (box12112_15_gram273_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632)) = box12112_15_gram274_run0 := by decide +kernel

private theorem box12112_15_gram274_run : box12112_15_gram273_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632) = box12112_15_gram274_run0 :=
  box12112_15_gram274_run0_eq

def box12112_15_gram274 : Tree 12 := .close 7 0x8296928595639582658253828632
private theorem box12112_15_gram274_checked : box12112_15_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram274_run (by decide +kernel)

private def box12112_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram273_right.bind (run row12112Orientation.signs 32 0x80646483869284928462845286328032423140316480431082969276928576b3b37243814251405154969286b276428576837283956365825382518286328132))).map Grid.toRows)
private def box12112_15_gram275_run0 : Option (Grid 12) := box12112_15_gram275_run0Rows.map Grid.ofRows
private theorem box12112_15_gram275_run0_eq : (box12112_15_gram273_right.bind (run row12112Orientation.signs 32 0x80646483869284928462845286328032423140316480431082969276928576b3b37243814251405154969286b276428576837283956365825382518286328132)) = box12112_15_gram275_run0 := by decide +kernel

private theorem box12112_15_gram275_run : box12112_15_gram273_right.bind (run row12112Orientation.signs 32 0x80646483869284928462845286328032423140316480431082969276928576b3b37243814251405154969286b276428576837283956365825382518286328132) = box12112_15_gram275_run0 :=
  box12112_15_gram275_run0_eq

def box12112_15_gram275 : Tree 12 := .close 32 0x80646483869284928462845286328032423140316480431082969276928576b3b37243814251405154969286b276428576837283956365825382518286328132
private theorem box12112_15_gram275_checked : box12112_15_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram275_run (by decide +kernel)

def box12112_15_gram273 : Tree 12 := .split 2 0x65326032 2 8 (-102650048262245) box12112_15_gram274 box12112_15_gram275
private theorem box12112_15_gram273_checked : box12112_15_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram271_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram273_run box12112_15_gram273_left_eq box12112_15_gram273_right_eq box12112_15_gram274_checked box12112_15_gram275_checked

def box12112_15_gram271 : Tree 12 := .split 10 0x92837283b2639362516261325132503292712130 3 6 (-68144930907366) box12112_15_gram272 box12112_15_gram273
private theorem box12112_15_gram271_checked : box12112_15_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram269_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram271_run box12112_15_gram271_left_eq box12112_15_gram271_right_eq box12112_15_gram272_checked box12112_15_gram273_checked

def box12112_15_gram269 : Tree 12 := .split 1 0x7283 2 3 (37942160983611) box12112_15_gram270 box12112_15_gram271
private theorem box12112_15_gram269_checked : box12112_15_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram268_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram269_run box12112_15_gram269_left_eq box12112_15_gram269_right_eq box12112_15_gram270_checked box12112_15_gram271_checked

private def box12112_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram268_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_15_gram276_run0 : Option (Grid 12) := box12112_15_gram276_run0Rows.map Grid.ofRows
private theorem box12112_15_gram276_run0_eq : (box12112_15_gram268_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_15_gram276_run0 := by decide +kernel

private theorem box12112_15_gram276_run : box12112_15_gram268_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_15_gram276_run0 :=
  box12112_15_gram276_run0_eq

private def box12112_15_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram276_run0 0 0 2 3 (37942160983611) false).map Grid.toRows)
private def box12112_15_gram276_left : Option (Grid 12) := box12112_15_gram276_leftRows.map Grid.ofRows
private theorem box12112_15_gram276_left_eq : splitChild? row12112Orientation.signs box12112_15_gram276_run0 0 0 2 3 (37942160983611) false = box12112_15_gram276_left := by decide +kernel

private def box12112_15_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram276_run0 0 0 2 3 (37942160983611) true).map Grid.toRows)
private def box12112_15_gram276_right : Option (Grid 12) := box12112_15_gram276_rightRows.map Grid.ofRows
private theorem box12112_15_gram276_right_eq : splitChild? row12112Orientation.signs box12112_15_gram276_run0 0 0 2 3 (37942160983611) true = box12112_15_gram276_right := by decide +kernel

private def box12112_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram276_left.bind (run row12112Orientation.signs 16 0xb273b263b36263b7b3877683b273b372b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_15_gram277_run0 : Option (Grid 12) := box12112_15_gram277_run0Rows.map Grid.ofRows
private theorem box12112_15_gram277_run0_eq : (box12112_15_gram276_left.bind (run row12112Orientation.signs 16 0xb273b263b36263b7b3877683b273b372b832863263b7b376b276768372838632)) = box12112_15_gram277_run0 := by decide +kernel

private theorem box12112_15_gram277_run : box12112_15_gram276_left.bind (run row12112Orientation.signs 16 0xb273b263b36263b7b3877683b273b372b832863263b7b376b276768372838632) = box12112_15_gram277_run0 :=
  box12112_15_gram277_run0_eq

def box12112_15_gram277 : Tree 12 := .close 16 0xb273b263b36263b7b3877683b273b372b832863263b7b376b276768372838632
private theorem box12112_15_gram277_checked : box12112_15_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram276_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram277_run (by decide +kernel)

private def box12112_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram276_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_15_gram278_run0 : Option (Grid 12) := box12112_15_gram278_run0Rows.map Grid.ofRows
private theorem box12112_15_gram278_run0_eq : (box12112_15_gram276_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130)) = box12112_15_gram278_run0 := by decide +kernel

private theorem box12112_15_gram278_run : box12112_15_gram276_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130) = box12112_15_gram278_run0 :=
  box12112_15_gram278_run0_eq

def box12112_15_gram278 : Tree 12 := .close 10 0x8642428184314321431042104031438181322130
private theorem box12112_15_gram278_checked : box12112_15_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram276_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram278_run (by decide +kernel)

def box12112_15_gram276 : Tree 12 := .split 3 0x863242858652 2 3 (37942160983611) box12112_15_gram277 box12112_15_gram278
private theorem box12112_15_gram276_checked : box12112_15_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram276_run box12112_15_gram276_left_eq box12112_15_gram276_right_eq box12112_15_gram277_checked box12112_15_gram278_checked

def box12112_15_gram268 : Tree 12 := .split 2 0x61306032 2 8 (-91084123580941) box12112_15_gram269 box12112_15_gram276
private theorem box12112_15_gram268_checked : box12112_15_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram268_run box12112_15_gram268_left_eq box12112_15_gram268_right_eq box12112_15_gram269_checked box12112_15_gram276_checked

private def box12112_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram267_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_15_gram279_run0 : Option (Grid 12) := box12112_15_gram279_run0Rows.map Grid.ofRows
private theorem box12112_15_gram279_run0_eq : (box12112_15_gram267_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_15_gram279_run0 := by decide +kernel

private theorem box12112_15_gram279_run : box12112_15_gram267_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_15_gram279_run0 :=
  box12112_15_gram279_run0_eq

private def box12112_15_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram279_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram279_left : Option (Grid 12) := box12112_15_gram279_leftRows.map Grid.ofRows
private theorem box12112_15_gram279_left_eq : splitChild? row12112Orientation.signs box12112_15_gram279_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram279_left := by decide +kernel

private def box12112_15_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram279_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram279_right : Option (Grid 12) := box12112_15_gram279_rightRows.map Grid.ofRows
private theorem box12112_15_gram279_right_eq : splitChild? row12112Orientation.signs box12112_15_gram279_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram279_right := by decide +kernel

private def box12112_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram279_left.bind (run row12112Orientation.signs 3 0x768372838632))).map Grid.toRows)
private def box12112_15_gram280_run0 : Option (Grid 12) := box12112_15_gram280_run0Rows.map Grid.ofRows
private theorem box12112_15_gram280_run0_eq : (box12112_15_gram279_left.bind (run row12112Orientation.signs 3 0x768372838632)) = box12112_15_gram280_run0 := by decide +kernel

private theorem box12112_15_gram280_run : box12112_15_gram279_left.bind (run row12112Orientation.signs 3 0x768372838632) = box12112_15_gram280_run0 :=
  box12112_15_gram280_run0_eq

private def box12112_15_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram280_run0 0 0 2 3 (37942160983611) false).map Grid.toRows)
private def box12112_15_gram280_left : Option (Grid 12) := box12112_15_gram280_leftRows.map Grid.ofRows
private theorem box12112_15_gram280_left_eq : splitChild? row12112Orientation.signs box12112_15_gram280_run0 0 0 2 3 (37942160983611) false = box12112_15_gram280_left := by decide +kernel

private def box12112_15_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram280_run0 0 0 2 3 (37942160983611) true).map Grid.toRows)
private def box12112_15_gram280_right : Option (Grid 12) := box12112_15_gram280_rightRows.map Grid.ofRows
private theorem box12112_15_gram280_right_eq : splitChild? row12112Orientation.signs box12112_15_gram280_run0 0 0 2 3 (37942160983611) true = box12112_15_gram280_right := by decide +kernel

private def box12112_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram280_left.bind (run row12112Orientation.signs 32 0xb194b983b87391829362b1328132b4302130431032b7b387928686b3b873b263b082b8324031b387b873b273b863b263b0634381b387b873b173b073b863b37281327032b276768372838163863261322130))).map Grid.toRows)
private def box12112_15_gram281_run0 : Option (Grid 12) := box12112_15_gram281_run0Rows.map Grid.ofRows
private theorem box12112_15_gram281_run0_eq : (box12112_15_gram280_left.bind (run row12112Orientation.signs 32 0xb194b983b87391829362b1328132b4302130431032b7b387928686b3b873b263b082b8324031b387b873b273b863b263b0634381b387b873b173b073b863b37281327032b276768372838163863261322130)) = box12112_15_gram281_run0 := by decide +kernel

private def box12112_15_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram281_run0.bind (run row12112Orientation.signs 9 0xb194b983b87391829362b1328132b4302130))).map Grid.toRows)
private def box12112_15_gram281_run32 : Option (Grid 12) := box12112_15_gram281_run32Rows.map Grid.ofRows
private theorem box12112_15_gram281_run32_eq : (box12112_15_gram281_run0.bind (run row12112Orientation.signs 9 0xb194b983b87391829362b1328132b4302130)) = box12112_15_gram281_run32 := by decide +kernel

private theorem box12112_15_gram281_run : box12112_15_gram280_left.bind (run row12112Orientation.signs 41 0xb194b983b87391829362b1328132b4302130431032b7b387928686b3b873b263b082b8324031b387b873b273b863b263b0634381b387b873b173b073b863b37281327032b276768372838163863261322130) = box12112_15_gram281_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb194b983b87391829362b1328132b4302130431032b7b387928686b3b873b263b082b8324031b387b873b273b863b263b0634381b387b873b173b073b863b37281327032b276768372838163863261322130 box12112_15_gram281_run0_eq (box12112_15_gram281_run32_eq)

def box12112_15_gram281 : Tree 12 := .close 41 0xb194b983b87391829362b1328132b4302130431032b7b387928686b3b873b263b082b8324031b387b873b273b863b263b0634381b387b873b173b073b863b37281327032b276768372838163863261322130
private theorem box12112_15_gram281_checked : box12112_15_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram281_run (by decide +kernel)

private def box12112_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram280_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130))).map Grid.toRows)
private def box12112_15_gram282_run0 : Option (Grid 12) := box12112_15_gram282_run0Rows.map Grid.ofRows
private theorem box12112_15_gram282_run0_eq : (box12112_15_gram280_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130)) = box12112_15_gram282_run0 := by decide +kernel

private def box12112_15_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram282_run0.bind (run row12112Orientation.signs 19 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_15_gram282_run32 : Option (Grid 12) := box12112_15_gram282_run32Rows.map Grid.ofRows
private theorem box12112_15_gram282_run32_eq : (box12112_15_gram282_run0.bind (run row12112Orientation.signs 19 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873)) = box12112_15_gram282_run32 := by decide +kernel

private theorem box12112_15_gram282_run : box12112_15_gram280_right.bind (run row12112Orientation.signs 51 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130) = box12112_15_gram282_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130 box12112_15_gram282_run0_eq (box12112_15_gram282_run32_eq)

private def box12112_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram282_run32 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram282_left : Option (Grid 12) := box12112_15_gram282_leftRows.map Grid.ofRows
private theorem box12112_15_gram282_left_eq : splitChild? row12112Orientation.signs box12112_15_gram282_run32 0 0 3 6 (-44241600359424) false = box12112_15_gram282_left := by decide +kernel

private def box12112_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram282_run32 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram282_right : Option (Grid 12) := box12112_15_gram282_rightRows.map Grid.ofRows
private theorem box12112_15_gram282_right_eq : splitChild? row12112Orientation.signs box12112_15_gram282_run32 0 0 3 6 (-44241600359424) true = box12112_15_gram282_right := by decide +kernel

private def box12112_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram282_left.bind (run row12112Orientation.signs 12 0x82969286927676b3768386737263b38776b3b8739263b832))).map Grid.toRows)
private def box12112_15_gram283_run0 : Option (Grid 12) := box12112_15_gram283_run0Rows.map Grid.ofRows
private theorem box12112_15_gram283_run0_eq : (box12112_15_gram282_left.bind (run row12112Orientation.signs 12 0x82969286927676b3768386737263b38776b3b8739263b832)) = box12112_15_gram283_run0 := by decide +kernel

private theorem box12112_15_gram283_run : box12112_15_gram282_left.bind (run row12112Orientation.signs 12 0x82969286927676b3768386737263b38776b3b8739263b832) = box12112_15_gram283_run0 :=
  box12112_15_gram283_run0_eq

def box12112_15_gram283 : Tree 12 := .close 12 0x82969286927676b3768386737263b38776b3b8739263b832
private theorem box12112_15_gram283_checked : box12112_15_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram283_run (by decide +kernel)

private def box12112_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram282_right.bind (run row12112Orientation.signs 32 0x21b772969286b1a5a19486b376b3b873b563b2639182a152b532653271325132a2b8b38753869286a8b5b8738673b863b563b263726381636532b387538676b37683b8738673b86392639362863265326132))).map Grid.toRows)
private def box12112_15_gram284_run0 : Option (Grid 12) := box12112_15_gram284_run0Rows.map Grid.ofRows
private theorem box12112_15_gram284_run0_eq : (box12112_15_gram282_right.bind (run row12112Orientation.signs 32 0x21b772969286b1a5a19486b376b3b873b563b2639182a152b532653271325132a2b8b38753869286a8b5b8738673b863b563b263726381636532b387538676b37683b8738673b86392639362863265326132)) = box12112_15_gram284_run0 := by decide +kernel

private def box12112_15_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram284_run0.bind (run row12112Orientation.signs 9 0x21b772969286b1a5a19486b376b3b873b563))).map Grid.toRows)
private def box12112_15_gram284_run32 : Option (Grid 12) := box12112_15_gram284_run32Rows.map Grid.ofRows
private theorem box12112_15_gram284_run32_eq : (box12112_15_gram284_run0.bind (run row12112Orientation.signs 9 0x21b772969286b1a5a19486b376b3b873b563)) = box12112_15_gram284_run32 := by decide +kernel

private theorem box12112_15_gram284_run : box12112_15_gram282_right.bind (run row12112Orientation.signs 41 0x21b772969286b1a5a19486b376b3b873b563b2639182a152b532653271325132a2b8b38753869286a8b5b8738673b863b563b263726381636532b387538676b37683b8738673b86392639362863265326132) = box12112_15_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21b772969286b1a5a19486b376b3b873b563b2639182a152b532653271325132a2b8b38753869286a8b5b8738673b863b563b263726381636532b387538676b37683b8738673b86392639362863265326132 box12112_15_gram284_run0_eq (box12112_15_gram284_run32_eq)

def box12112_15_gram284 : Tree 12 := .close 41 0x21b772969286b1a5a19486b376b3b873b563b2639182a152b532653271325132a2b8b38753869286a8b5b8738673b863b563b263726381636532b387538676b37683b8738673b86392639362863265326132
private theorem box12112_15_gram284_checked : box12112_15_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram284_run (by decide +kernel)

def box12112_15_gram282 : Tree 12 := .split 51 0xb38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130 3 6 (-44241600359424) box12112_15_gram283 box12112_15_gram284
private theorem box12112_15_gram282_checked : box12112_15_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram282_run box12112_15_gram282_left_eq box12112_15_gram282_right_eq box12112_15_gram283_checked box12112_15_gram284_checked

def box12112_15_gram280 : Tree 12 := .split 3 0x768372838632 2 3 (37942160983611) box12112_15_gram281 box12112_15_gram282
private theorem box12112_15_gram280_checked : box12112_15_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram280_run box12112_15_gram280_left_eq box12112_15_gram280_right_eq box12112_15_gram281_checked box12112_15_gram282_checked

private def box12112_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram279_right.bind (run row12112Orientation.signs 9 0x63b77683863263b77683863263b776838632))).map Grid.toRows)
private def box12112_15_gram285_run0 : Option (Grid 12) := box12112_15_gram285_run0Rows.map Grid.ofRows
private theorem box12112_15_gram285_run0_eq : (box12112_15_gram279_right.bind (run row12112Orientation.signs 9 0x63b77683863263b77683863263b776838632)) = box12112_15_gram285_run0 := by decide +kernel

private theorem box12112_15_gram285_run : box12112_15_gram279_right.bind (run row12112Orientation.signs 9 0x63b77683863263b77683863263b776838632) = box12112_15_gram285_run0 :=
  box12112_15_gram285_run0_eq

def box12112_15_gram285 : Tree 12 := .close 9 0x63b77683863263b77683863263b776838632
private theorem box12112_15_gram285_checked : box12112_15_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram285_run (by decide +kernel)

def box12112_15_gram279 : Tree 12 := .split 3 0x865265326130 2 8 (-91084123580941) box12112_15_gram280 box12112_15_gram285
private theorem box12112_15_gram279_checked : box12112_15_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram279_run box12112_15_gram279_left_eq box12112_15_gram279_right_eq box12112_15_gram280_checked box12112_15_gram285_checked

def box12112_15_gram267 : Tree 12 := .split 3 0x865265326032 3 6 (-56193265633395) box12112_15_gram268 box12112_15_gram279
private theorem box12112_15_gram267_checked : box12112_15_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram267_run box12112_15_gram267_left_eq box12112_15_gram267_right_eq box12112_15_gram268_checked box12112_15_gram279_checked

private theorem box12112_15_gram286_run : box12112_15_gram266_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram266_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram266_right

private def box12112_15_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram266_right 0 0 3 6 (-56193265633395) false).map Grid.toRows)
private def box12112_15_gram286_left : Option (Grid 12) := box12112_15_gram286_leftRows.map Grid.ofRows
private theorem box12112_15_gram286_left_eq : splitChild? row12112Orientation.signs box12112_15_gram266_right 0 0 3 6 (-56193265633395) false = box12112_15_gram286_left := by decide +kernel

private def box12112_15_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram266_right 0 0 3 6 (-56193265633395) true).map Grid.toRows)
private def box12112_15_gram286_right : Option (Grid 12) := box12112_15_gram286_rightRows.map Grid.ofRows
private theorem box12112_15_gram286_right_eq : splitChild? row12112Orientation.signs box12112_15_gram266_right 0 0 3 6 (-56193265633395) true = box12112_15_gram286_right := by decide +kernel

private def box12112_15_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram286_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_15_gram287_run0 : Option (Grid 12) := box12112_15_gram287_run0Rows.map Grid.ofRows
private theorem box12112_15_gram287_run0_eq : (box12112_15_gram286_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_15_gram287_run0 := by decide +kernel

private theorem box12112_15_gram287_run : box12112_15_gram286_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_15_gram287_run0 :=
  box12112_15_gram287_run0_eq

private def box12112_15_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram287_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram287_left : Option (Grid 12) := box12112_15_gram287_leftRows.map Grid.ofRows
private theorem box12112_15_gram287_left_eq : splitChild? row12112Orientation.signs box12112_15_gram287_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram287_left := by decide +kernel

private def box12112_15_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram287_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram287_right : Option (Grid 12) := box12112_15_gram287_rightRows.map Grid.ofRows
private theorem box12112_15_gram287_right_eq : splitChild? row12112Orientation.signs box12112_15_gram287_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram287_right := by decide +kernel

private def box12112_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram287_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram288_run0 : Option (Grid 12) := box12112_15_gram288_run0Rows.map Grid.ofRows
private theorem box12112_15_gram288_run0_eq : (box12112_15_gram287_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram288_run0 := by decide +kernel

private theorem box12112_15_gram288_run : box12112_15_gram287_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram288_run0 :=
  box12112_15_gram288_run0_eq

private def box12112_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram288_run0 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram288_left : Option (Grid 12) := box12112_15_gram288_leftRows.map Grid.ofRows
private theorem box12112_15_gram288_left_eq : splitChild? row12112Orientation.signs box12112_15_gram288_run0 0 0 2 3 (70449331964593) false = box12112_15_gram288_left := by decide +kernel

private def box12112_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram288_run0 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram288_right : Option (Grid 12) := box12112_15_gram288_rightRows.map Grid.ofRows
private theorem box12112_15_gram288_right_eq : splitChild? row12112Orientation.signs box12112_15_gram288_run0 0 0 2 3 (70449331964593) true = box12112_15_gram288_right := by decide +kernel

private def box12112_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram288_left.bind (run row12112Orientation.signs 7 0x9562927172835382863265322130))).map Grid.toRows)
private def box12112_15_gram289_run0 : Option (Grid 12) := box12112_15_gram289_run0Rows.map Grid.ofRows
private theorem box12112_15_gram289_run0_eq : (box12112_15_gram288_left.bind (run row12112Orientation.signs 7 0x9562927172835382863265322130)) = box12112_15_gram289_run0 := by decide +kernel

private theorem box12112_15_gram289_run : box12112_15_gram288_left.bind (run row12112Orientation.signs 7 0x9562927172835382863265322130) = box12112_15_gram289_run0 :=
  box12112_15_gram289_run0_eq

private def box12112_15_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram289_run0 0 0 3 6 (-68144930907366) false).map Grid.toRows)
private def box12112_15_gram289_left : Option (Grid 12) := box12112_15_gram289_leftRows.map Grid.ofRows
private theorem box12112_15_gram289_left_eq : splitChild? row12112Orientation.signs box12112_15_gram289_run0 0 0 3 6 (-68144930907366) false = box12112_15_gram289_left := by decide +kernel

private def box12112_15_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram289_run0 0 0 3 6 (-68144930907366) true).map Grid.toRows)
private def box12112_15_gram289_right : Option (Grid 12) := box12112_15_gram289_rightRows.map Grid.ofRows
private theorem box12112_15_gram289_right_eq : splitChild? row12112Orientation.signs box12112_15_gram289_run0 0 0 3 6 (-68144930907366) true = box12112_15_gram289_right := by decide +kernel

private def box12112_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram289_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_15_gram290_run0 : Option (Grid 12) := box12112_15_gram290_run0Rows.map Grid.ofRows
private theorem box12112_15_gram290_run0_eq : (box12112_15_gram289_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_15_gram290_run0 := by decide +kernel

private theorem box12112_15_gram290_run : box12112_15_gram289_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_15_gram290_run0 :=
  box12112_15_gram290_run0_eq

def box12112_15_gram290 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_15_gram290_checked : box12112_15_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram290_run (by decide +kernel)

private def box12112_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram289_right.bind (run row12112Orientation.signs 13 0x9285926595826582956286326598829692858673956393626532))).map Grid.toRows)
private def box12112_15_gram291_run0 : Option (Grid 12) := box12112_15_gram291_run0Rows.map Grid.ofRows
private theorem box12112_15_gram291_run0_eq : (box12112_15_gram289_right.bind (run row12112Orientation.signs 13 0x9285926595826582956286326598829692858673956393626532)) = box12112_15_gram291_run0 := by decide +kernel

private theorem box12112_15_gram291_run : box12112_15_gram289_right.bind (run row12112Orientation.signs 13 0x9285926595826582956286326598829692858673956393626532) = box12112_15_gram291_run0 :=
  box12112_15_gram291_run0_eq

def box12112_15_gram291 : Tree 12 := .close 13 0x9285926595826582956286326598829692858673956393626532
private theorem box12112_15_gram291_checked : box12112_15_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram291_run (by decide +kernel)

def box12112_15_gram289 : Tree 12 := .split 7 0x9562927172835382863265322130 3 6 (-68144930907366) box12112_15_gram290 box12112_15_gram291
private theorem box12112_15_gram289_checked : box12112_15_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram289_run box12112_15_gram289_left_eq box12112_15_gram289_right_eq box12112_15_gram290_checked box12112_15_gram291_checked

private def box12112_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram288_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_15_gram292_run0 : Option (Grid 12) := box12112_15_gram292_run0Rows.map Grid.ofRows
private theorem box12112_15_gram292_run0_eq : (box12112_15_gram288_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_15_gram292_run0 := by decide +kernel

private theorem box12112_15_gram292_run : box12112_15_gram288_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_15_gram292_run0 :=
  box12112_15_gram292_run0_eq

def box12112_15_gram292 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_15_gram292_checked : box12112_15_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram292_run (by decide +kernel)

def box12112_15_gram288 : Tree 12 := .split 1 0x7283 2 3 (70449331964593) box12112_15_gram289 box12112_15_gram292
private theorem box12112_15_gram288_checked : box12112_15_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram288_run box12112_15_gram288_left_eq box12112_15_gram288_right_eq box12112_15_gram289_checked box12112_15_gram292_checked

private theorem box12112_15_gram293_run : box12112_15_gram287_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram287_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram287_right

private def box12112_15_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram287_right 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram293_left : Option (Grid 12) := box12112_15_gram293_leftRows.map Grid.ofRows
private theorem box12112_15_gram293_left_eq : splitChild? row12112Orientation.signs box12112_15_gram287_right 0 0 2 3 (70449331964593) false = box12112_15_gram293_left := by decide +kernel

private def box12112_15_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram287_right 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram293_right : Option (Grid 12) := box12112_15_gram293_rightRows.map Grid.ofRows
private theorem box12112_15_gram293_right_eq : splitChild? row12112Orientation.signs box12112_15_gram287_right 0 0 2 3 (70449331964593) true = box12112_15_gram293_right := by decide +kernel

private def box12112_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram293_left.bind (run row12112Orientation.signs 17 0x63216194648091824031928680738632703243816130728386526532813260322130))).map Grid.toRows)
private def box12112_15_gram294_run0 : Option (Grid 12) := box12112_15_gram294_run0Rows.map Grid.ofRows
private theorem box12112_15_gram294_run0_eq : (box12112_15_gram293_left.bind (run row12112Orientation.signs 17 0x63216194648091824031928680738632703243816130728386526532813260322130)) = box12112_15_gram294_run0 := by decide +kernel

private theorem box12112_15_gram294_run : box12112_15_gram293_left.bind (run row12112Orientation.signs 17 0x63216194648091824031928680738632703243816130728386526532813260322130) = box12112_15_gram294_run0 :=
  box12112_15_gram294_run0_eq

def box12112_15_gram294 : Tree 12 := .close 17 0x63216194648091824031928680738632703243816130728386526532813260322130
private theorem box12112_15_gram294_checked : box12112_15_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram294_run (by decide +kernel)

private def box12112_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram293_right.bind (run row12112Orientation.signs 10 0x9562703292717283718353828632653281322130))).map Grid.toRows)
private def box12112_15_gram295_run0 : Option (Grid 12) := box12112_15_gram295_run0Rows.map Grid.ofRows
private theorem box12112_15_gram295_run0_eq : (box12112_15_gram293_right.bind (run row12112Orientation.signs 10 0x9562703292717283718353828632653281322130)) = box12112_15_gram295_run0 := by decide +kernel

private theorem box12112_15_gram295_run : box12112_15_gram293_right.bind (run row12112Orientation.signs 10 0x9562703292717283718353828632653281322130) = box12112_15_gram295_run0 :=
  box12112_15_gram295_run0_eq

private def box12112_15_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram295_run0 0 0 3 6 (-68144930907366) false).map Grid.toRows)
private def box12112_15_gram295_left : Option (Grid 12) := box12112_15_gram295_leftRows.map Grid.ofRows
private theorem box12112_15_gram295_left_eq : splitChild? row12112Orientation.signs box12112_15_gram295_run0 0 0 3 6 (-68144930907366) false = box12112_15_gram295_left := by decide +kernel

private def box12112_15_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram295_run0 0 0 3 6 (-68144930907366) true).map Grid.toRows)
private def box12112_15_gram295_right : Option (Grid 12) := box12112_15_gram295_rightRows.map Grid.ofRows
private theorem box12112_15_gram295_right_eq : splitChild? row12112Orientation.signs box12112_15_gram295_run0 0 0 3 6 (-68144930907366) true = box12112_15_gram295_right := by decide +kernel

private def box12112_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram295_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_15_gram296_run0 : Option (Grid 12) := box12112_15_gram296_run0Rows.map Grid.ofRows
private theorem box12112_15_gram296_run0_eq : (box12112_15_gram295_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_15_gram296_run0 := by decide +kernel

private theorem box12112_15_gram296_run : box12112_15_gram295_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_15_gram296_run0 :=
  box12112_15_gram296_run0_eq

def box12112_15_gram296 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_15_gram296_checked : box12112_15_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram296_run (by decide +kernel)

private def box12112_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram295_right.bind (run row12112Orientation.signs 32 0x986286528690659882969286928595638692958290829362906280329071659882969286956392639182936286329021659892869285867395639362763265326032))).map Grid.toRows)
private def box12112_15_gram297_run0 : Option (Grid 12) := box12112_15_gram297_run0Rows.map Grid.ofRows
private theorem box12112_15_gram297_run0_eq : (box12112_15_gram295_right.bind (run row12112Orientation.signs 32 0x986286528690659882969286928595638692958290829362906280329071659882969286956392639182936286329021659892869285867395639362763265326032)) = box12112_15_gram297_run0 := by decide +kernel

private def box12112_15_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram297_run0.bind (run row12112Orientation.signs 1 0x9862))).map Grid.toRows)
private def box12112_15_gram297_run32 : Option (Grid 12) := box12112_15_gram297_run32Rows.map Grid.ofRows
private theorem box12112_15_gram297_run32_eq : (box12112_15_gram297_run0.bind (run row12112Orientation.signs 1 0x9862)) = box12112_15_gram297_run32 := by decide +kernel

private theorem box12112_15_gram297_run : box12112_15_gram295_right.bind (run row12112Orientation.signs 33 0x986286528690659882969286928595638692958290829362906280329071659882969286956392639182936286329021659892869285867395639362763265326032) = box12112_15_gram297_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x986286528690659882969286928595638692958290829362906280329071659882969286956392639182936286329021659892869285867395639362763265326032 box12112_15_gram297_run0_eq (box12112_15_gram297_run32_eq)

def box12112_15_gram297 : Tree 12 := .close 33 0x986286528690659882969286928595638692958290829362906280329071659882969286956392639182936286329021659892869285867395639362763265326032
private theorem box12112_15_gram297_checked : box12112_15_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram297_run (by decide +kernel)

def box12112_15_gram295 : Tree 12 := .split 10 0x9562703292717283718353828632653281322130 3 6 (-68144930907366) box12112_15_gram296 box12112_15_gram297
private theorem box12112_15_gram295_checked : box12112_15_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram293_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram295_run box12112_15_gram295_left_eq box12112_15_gram295_right_eq box12112_15_gram296_checked box12112_15_gram297_checked

def box12112_15_gram293 : Tree 12 := .split 0 0x0 2 3 (70449331964593) box12112_15_gram294 box12112_15_gram295
private theorem box12112_15_gram293_checked : box12112_15_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram293_run box12112_15_gram293_left_eq box12112_15_gram293_right_eq box12112_15_gram294_checked box12112_15_gram295_checked

def box12112_15_gram287 : Tree 12 := .split 1 0x7263 2 8 (-91084123580941) box12112_15_gram288 box12112_15_gram293
private theorem box12112_15_gram287_checked : box12112_15_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram287_run box12112_15_gram287_left_eq box12112_15_gram287_right_eq box12112_15_gram288_checked box12112_15_gram293_checked

private def box12112_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram286_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032))).map Grid.toRows)
private def box12112_15_gram298_run0 : Option (Grid 12) := box12112_15_gram298_run0Rows.map Grid.ofRows
private theorem box12112_15_gram298_run0_eq : (box12112_15_gram286_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032)) = box12112_15_gram298_run0 := by decide +kernel

private theorem box12112_15_gram298_run : box12112_15_gram286_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032) = box12112_15_gram298_run0 :=
  box12112_15_gram298_run0_eq

private def box12112_15_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram298_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram298_left : Option (Grid 12) := box12112_15_gram298_leftRows.map Grid.ofRows
private theorem box12112_15_gram298_left_eq : splitChild? row12112Orientation.signs box12112_15_gram298_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram298_left := by decide +kernel

private def box12112_15_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram298_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram298_right : Option (Grid 12) := box12112_15_gram298_rightRows.map Grid.ofRows
private theorem box12112_15_gram298_right_eq : splitChild? row12112Orientation.signs box12112_15_gram298_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram298_right := by decide +kernel

private theorem box12112_15_gram299_run : box12112_15_gram298_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram298_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram298_left

private def box12112_15_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram298_left 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram299_left : Option (Grid 12) := box12112_15_gram299_leftRows.map Grid.ofRows
private theorem box12112_15_gram299_left_eq : splitChild? row12112Orientation.signs box12112_15_gram298_left 0 0 2 3 (70449331964593) false = box12112_15_gram299_left := by decide +kernel

private def box12112_15_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram298_left 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram299_right : Option (Grid 12) := box12112_15_gram299_rightRows.map Grid.ofRows
private theorem box12112_15_gram299_right_eq : splitChild? row12112Orientation.signs box12112_15_gram298_left 0 0 2 3 (70449331964593) true = box12112_15_gram299_right := by decide +kernel

private def box12112_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram299_left.bind (run row12112Orientation.signs 9 0x865265328132927172835382815251322130))).map Grid.toRows)
private def box12112_15_gram300_run0 : Option (Grid 12) := box12112_15_gram300_run0Rows.map Grid.ofRows
private theorem box12112_15_gram300_run0_eq : (box12112_15_gram299_left.bind (run row12112Orientation.signs 9 0x865265328132927172835382815251322130)) = box12112_15_gram300_run0 := by decide +kernel

private theorem box12112_15_gram300_run : box12112_15_gram299_left.bind (run row12112Orientation.signs 9 0x865265328132927172835382815251322130) = box12112_15_gram300_run0 :=
  box12112_15_gram300_run0_eq

private def box12112_15_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram300_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram300_left : Option (Grid 12) := box12112_15_gram300_leftRows.map Grid.ofRows
private theorem box12112_15_gram300_left_eq : splitChild? row12112Orientation.signs box12112_15_gram300_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram300_left := by decide +kernel

private def box12112_15_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram300_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram300_right : Option (Grid 12) := box12112_15_gram300_rightRows.map Grid.ofRows
private theorem box12112_15_gram300_right_eq : splitChild? row12112Orientation.signs box12112_15_gram300_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram300_right := by decide +kernel

private def box12112_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram300_left.bind (run row12112Orientation.signs 4 0x9562936265326132))).map Grid.toRows)
private def box12112_15_gram301_run0 : Option (Grid 12) := box12112_15_gram301_run0Rows.map Grid.ofRows
private theorem box12112_15_gram301_run0_eq : (box12112_15_gram300_left.bind (run row12112Orientation.signs 4 0x9562936265326132)) = box12112_15_gram301_run0 := by decide +kernel

private theorem box12112_15_gram301_run : box12112_15_gram300_left.bind (run row12112Orientation.signs 4 0x9562936265326132) = box12112_15_gram301_run0 :=
  box12112_15_gram301_run0_eq

private def box12112_15_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram301_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram301_left : Option (Grid 12) := box12112_15_gram301_leftRows.map Grid.ofRows
private theorem box12112_15_gram301_left_eq : splitChild? row12112Orientation.signs box12112_15_gram301_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram301_left := by decide +kernel

private def box12112_15_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram301_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram301_right : Option (Grid 12) := box12112_15_gram301_rightRows.map Grid.ofRows
private theorem box12112_15_gram301_right_eq : splitChild? row12112Orientation.signs box12112_15_gram301_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram301_right := by decide +kernel

private def box12112_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram301_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_15_gram302_run0 : Option (Grid 12) := box12112_15_gram302_run0Rows.map Grid.ofRows
private theorem box12112_15_gram302_run0_eq : (box12112_15_gram301_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_15_gram302_run0 := by decide +kernel

private theorem box12112_15_gram302_run : box12112_15_gram301_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_15_gram302_run0 :=
  box12112_15_gram302_run0_eq

def box12112_15_gram302 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_15_gram302_checked : box12112_15_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram302_run (by decide +kernel)

private def box12112_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram301_right.bind (run row12112Orientation.signs 14 0x61946482849142515496918292864285956365825382518286328132))).map Grid.toRows)
private def box12112_15_gram303_run0 : Option (Grid 12) := box12112_15_gram303_run0Rows.map Grid.ofRows
private theorem box12112_15_gram303_run0_eq : (box12112_15_gram301_right.bind (run row12112Orientation.signs 14 0x61946482849142515496918292864285956365825382518286328132)) = box12112_15_gram303_run0 := by decide +kernel

private theorem box12112_15_gram303_run : box12112_15_gram301_right.bind (run row12112Orientation.signs 14 0x61946482849142515496918292864285956365825382518286328132) = box12112_15_gram303_run0 :=
  box12112_15_gram303_run0_eq

def box12112_15_gram303 : Tree 12 := .close 14 0x61946482849142515496918292864285956365825382518286328132
private theorem box12112_15_gram303_checked : box12112_15_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram303_run (by decide +kernel)

def box12112_15_gram301 : Tree 12 := .split 4 0x9562936265326132 2 8 (-102650048262245) box12112_15_gram302 box12112_15_gram303
private theorem box12112_15_gram301_checked : box12112_15_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram301_run box12112_15_gram301_left_eq box12112_15_gram301_right_eq box12112_15_gram302_checked box12112_15_gram303_checked

private def box12112_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram300_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_15_gram304_run0 : Option (Grid 12) := box12112_15_gram304_run0Rows.map Grid.ofRows
private theorem box12112_15_gram304_run0_eq : (box12112_15_gram300_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632)) = box12112_15_gram304_run0 := by decide +kernel

private theorem box12112_15_gram304_run : box12112_15_gram300_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632) = box12112_15_gram304_run0 :=
  box12112_15_gram304_run0_eq

private def box12112_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram304_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram304_left : Option (Grid 12) := box12112_15_gram304_leftRows.map Grid.ofRows
private theorem box12112_15_gram304_left_eq : splitChild? row12112Orientation.signs box12112_15_gram304_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram304_left := by decide +kernel

private def box12112_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram304_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram304_right : Option (Grid 12) := box12112_15_gram304_rightRows.map Grid.ofRows
private theorem box12112_15_gram304_right_eq : splitChild? row12112Orientation.signs box12112_15_gram304_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram304_right := by decide +kernel

private def box12112_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram304_left.bind (run row12112Orientation.signs 28 0x21b7b1a5a194b563b263a982b3729271a251a821b321b1a5a194b563b2639182b3727132a2519286a1947283658253829182518286328132))).map Grid.toRows)
private def box12112_15_gram305_run0 : Option (Grid 12) := box12112_15_gram305_run0Rows.map Grid.ofRows
private theorem box12112_15_gram305_run0_eq : (box12112_15_gram304_left.bind (run row12112Orientation.signs 28 0x21b7b1a5a194b563b263a982b3729271a251a821b321b1a5a194b563b2639182b3727132a2519286a1947283658253829182518286328132)) = box12112_15_gram305_run0 := by decide +kernel

private theorem box12112_15_gram305_run : box12112_15_gram304_left.bind (run row12112Orientation.signs 28 0x21b7b1a5a194b563b263a982b3729271a251a821b321b1a5a194b563b2639182b3727132a2519286a1947283658253829182518286328132) = box12112_15_gram305_run0 :=
  box12112_15_gram305_run0_eq

def box12112_15_gram305 : Tree 12 := .close 28 0x21b7b1a5a194b563b263a982b3729271a251a821b321b1a5a194b563b2639182b3727132a2519286a1947283658253829182518286328132
private theorem box12112_15_gram305_checked : box12112_15_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram305_run (by decide +kernel)

private def box12112_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram304_right.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281))).map Grid.toRows)
private def box12112_15_gram306_run0 : Option (Grid 12) := box12112_15_gram306_run0Rows.map Grid.ofRows
private theorem box12112_15_gram306_run0_eq : (box12112_15_gram304_right.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281)) = box12112_15_gram306_run0 := by decide +kernel

private theorem box12112_15_gram306_run : box12112_15_gram304_right.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281) = box12112_15_gram306_run0 :=
  box12112_15_gram306_run0_eq

def box12112_15_gram306 : Tree 12 := .close 22 0xb172713272b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281
private theorem box12112_15_gram306_checked : box12112_15_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram306_run (by decide +kernel)

def box12112_15_gram304 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632 2 8 (-102650048262245) box12112_15_gram305 box12112_15_gram306
private theorem box12112_15_gram304_checked : box12112_15_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram300_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram304_run box12112_15_gram304_left_eq box12112_15_gram304_right_eq box12112_15_gram305_checked box12112_15_gram306_checked

def box12112_15_gram300 : Tree 12 := .split 9 0x865265328132927172835382815251322130 3 6 (-44241600359424) box12112_15_gram301 box12112_15_gram304
private theorem box12112_15_gram300_checked : box12112_15_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram300_run box12112_15_gram300_left_eq box12112_15_gram300_right_eq box12112_15_gram301_checked box12112_15_gram304_checked

private def box12112_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram299_right.bind (run row12112Orientation.signs 10 0x9271918393627132927172837263863281322130))).map Grid.toRows)
private def box12112_15_gram307_run0 : Option (Grid 12) := box12112_15_gram307_run0Rows.map Grid.ofRows
private theorem box12112_15_gram307_run0_eq : (box12112_15_gram299_right.bind (run row12112Orientation.signs 10 0x9271918393627132927172837263863281322130)) = box12112_15_gram307_run0 := by decide +kernel

private theorem box12112_15_gram307_run : box12112_15_gram299_right.bind (run row12112Orientation.signs 10 0x9271918393627132927172837263863281322130) = box12112_15_gram307_run0 :=
  box12112_15_gram307_run0_eq

private def box12112_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram307_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram307_left : Option (Grid 12) := box12112_15_gram307_leftRows.map Grid.ofRows
private theorem box12112_15_gram307_left_eq : splitChild? row12112Orientation.signs box12112_15_gram307_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram307_left := by decide +kernel

private def box12112_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram307_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram307_right : Option (Grid 12) := box12112_15_gram307_rightRows.map Grid.ofRows
private theorem box12112_15_gram307_right_eq : splitChild? row12112Orientation.signs box12112_15_gram307_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram307_right := by decide +kernel

private def box12112_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram307_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532))).map Grid.toRows)
private def box12112_15_gram308_run0 : Option (Grid 12) := box12112_15_gram308_run0Rows.map Grid.ofRows
private theorem box12112_15_gram308_run0_eq : (box12112_15_gram307_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532)) = box12112_15_gram308_run0 := by decide +kernel

private theorem box12112_15_gram308_run : box12112_15_gram307_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532) = box12112_15_gram308_run0 :=
  box12112_15_gram308_run0_eq

def box12112_15_gram308 : Tree 12 := .close 9 0x829692869285867395639562936286326532
private theorem box12112_15_gram308_checked : box12112_15_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram308_run (by decide +kernel)

private def box12112_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram307_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_15_gram309_run0 : Option (Grid 12) := box12112_15_gram309_run0Rows.map Grid.ofRows
private theorem box12112_15_gram309_run0_eq : (box12112_15_gram307_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram309_run0 := by decide +kernel

private theorem box12112_15_gram309_run : box12112_15_gram307_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram309_run0 :=
  box12112_15_gram309_run0_eq

private def box12112_15_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram309_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram309_left : Option (Grid 12) := box12112_15_gram309_leftRows.map Grid.ofRows
private theorem box12112_15_gram309_left_eq : splitChild? row12112Orientation.signs box12112_15_gram309_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram309_left := by decide +kernel

private def box12112_15_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram309_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram309_right : Option (Grid 12) := box12112_15_gram309_rightRows.map Grid.ofRows
private theorem box12112_15_gram309_right_eq : splitChild? row12112Orientation.signs box12112_15_gram309_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram309_right := by decide +kernel

private def box12112_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram309_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_15_gram310_run0 : Option (Grid 12) := box12112_15_gram310_run0Rows.map Grid.ofRows
private theorem box12112_15_gram310_run0_eq : (box12112_15_gram309_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_15_gram310_run0 := by decide +kernel

private theorem box12112_15_gram310_run : box12112_15_gram309_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_15_gram310_run0 :=
  box12112_15_gram310_run0_eq

def box12112_15_gram310 : Tree 12 := .close 2 0x82968632
private theorem box12112_15_gram310_checked : box12112_15_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram310_run (by decide +kernel)

private def box12112_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram309_right.bind (run row12112Orientation.signs 21 0x986286328690829692869073936286328032907190318296928686737632703292717283718391828132))).map Grid.toRows)
private def box12112_15_gram311_run0 : Option (Grid 12) := box12112_15_gram311_run0Rows.map Grid.ofRows
private theorem box12112_15_gram311_run0_eq : (box12112_15_gram309_right.bind (run row12112Orientation.signs 21 0x986286328690829692869073936286328032907190318296928686737632703292717283718391828132)) = box12112_15_gram311_run0 := by decide +kernel

private theorem box12112_15_gram311_run : box12112_15_gram309_right.bind (run row12112Orientation.signs 21 0x986286328690829692869073936286328032907190318296928686737632703292717283718391828132) = box12112_15_gram311_run0 :=
  box12112_15_gram311_run0_eq

def box12112_15_gram311 : Tree 12 := .close 21 0x986286328690829692869073936286328032907190318296928686737632703292717283718391828132
private theorem box12112_15_gram311_checked : box12112_15_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram311_run (by decide +kernel)

def box12112_15_gram309 : Tree 12 := .split 1 0x6032 2 8 (-102650048262245) box12112_15_gram310 box12112_15_gram311
private theorem box12112_15_gram309_checked : box12112_15_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram309_run box12112_15_gram309_left_eq box12112_15_gram309_right_eq box12112_15_gram310_checked box12112_15_gram311_checked

def box12112_15_gram307 : Tree 12 := .split 10 0x9271918393627132927172837263863281322130 3 6 (-44241600359424) box12112_15_gram308 box12112_15_gram309
private theorem box12112_15_gram307_checked : box12112_15_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram307_run box12112_15_gram307_left_eq box12112_15_gram307_right_eq box12112_15_gram308_checked box12112_15_gram309_checked

def box12112_15_gram299 : Tree 12 := .split 0 0x0 2 3 (70449331964593) box12112_15_gram300 box12112_15_gram307
private theorem box12112_15_gram299_checked : box12112_15_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram299_run box12112_15_gram299_left_eq box12112_15_gram299_right_eq box12112_15_gram300_checked box12112_15_gram307_checked

private theorem box12112_15_gram312_run : box12112_15_gram298_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram298_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram298_right

private def box12112_15_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram298_right 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram312_left : Option (Grid 12) := box12112_15_gram312_leftRows.map Grid.ofRows
private theorem box12112_15_gram312_left_eq : splitChild? row12112Orientation.signs box12112_15_gram298_right 0 0 2 3 (70449331964593) false = box12112_15_gram312_left := by decide +kernel

private def box12112_15_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram298_right 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram312_right : Option (Grid 12) := box12112_15_gram312_rightRows.map Grid.ofRows
private theorem box12112_15_gram312_right_eq : splitChild? row12112Orientation.signs box12112_15_gram298_right 0 0 2 3 (70449331964593) true = box12112_15_gram312_right := by decide +kernel

private def box12112_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram312_left.bind (run row12112Orientation.signs 23 0x43818461436186214310619440316480431040318073863270324381708172839182865265328132613260322130))).map Grid.toRows)
private def box12112_15_gram313_run0 : Option (Grid 12) := box12112_15_gram313_run0Rows.map Grid.ofRows
private theorem box12112_15_gram313_run0_eq : (box12112_15_gram312_left.bind (run row12112Orientation.signs 23 0x43818461436186214310619440316480431040318073863270324381708172839182865265328132613260322130)) = box12112_15_gram313_run0 := by decide +kernel

private theorem box12112_15_gram313_run : box12112_15_gram312_left.bind (run row12112Orientation.signs 23 0x43818461436186214310619440316480431040318073863270324381708172839182865265328132613260322130) = box12112_15_gram313_run0 :=
  box12112_15_gram313_run0_eq

def box12112_15_gram313 : Tree 12 := .close 23 0x43818461436186214310619440316480431040318073863270324381708172839182865265328132613260322130
private theorem box12112_15_gram313_checked : box12112_15_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram313_run (by decide +kernel)

private def box12112_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram312_right.bind (run row12112Orientation.signs 4 0x8652421072832130))).map Grid.toRows)
private def box12112_15_gram314_run0 : Option (Grid 12) := box12112_15_gram314_run0Rows.map Grid.ofRows
private theorem box12112_15_gram314_run0_eq : (box12112_15_gram312_right.bind (run row12112Orientation.signs 4 0x8652421072832130)) = box12112_15_gram314_run0 := by decide +kernel

private theorem box12112_15_gram314_run : box12112_15_gram312_right.bind (run row12112Orientation.signs 4 0x8652421072832130) = box12112_15_gram314_run0 :=
  box12112_15_gram314_run0_eq

private def box12112_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram314_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram314_left : Option (Grid 12) := box12112_15_gram314_leftRows.map Grid.ofRows
private theorem box12112_15_gram314_left_eq : splitChild? row12112Orientation.signs box12112_15_gram314_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram314_left := by decide +kernel

private def box12112_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram314_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram314_right : Option (Grid 12) := box12112_15_gram314_rightRows.map Grid.ofRows
private theorem box12112_15_gram314_right_eq : splitChild? row12112Orientation.signs box12112_15_gram314_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram314_right := by decide +kernel

private def box12112_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram314_left.bind (run row12112Orientation.signs 4 0x9562936292716532))).map Grid.toRows)
private def box12112_15_gram315_run0 : Option (Grid 12) := box12112_15_gram315_run0Rows.map Grid.ofRows
private theorem box12112_15_gram315_run0_eq : (box12112_15_gram314_left.bind (run row12112Orientation.signs 4 0x9562936292716532)) = box12112_15_gram315_run0 := by decide +kernel

private theorem box12112_15_gram315_run : box12112_15_gram314_left.bind (run row12112Orientation.signs 4 0x9562936292716532) = box12112_15_gram315_run0 :=
  box12112_15_gram315_run0_eq

private def box12112_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram315_run0 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram315_left : Option (Grid 12) := box12112_15_gram315_leftRows.map Grid.ofRows
private theorem box12112_15_gram315_left_eq : splitChild? row12112Orientation.signs box12112_15_gram315_run0 0 0 2 8 (-79518198899638) false = box12112_15_gram315_left := by decide +kernel

private def box12112_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram315_run0 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram315_right : Option (Grid 12) := box12112_15_gram315_rightRows.map Grid.ofRows
private theorem box12112_15_gram315_right_eq : splitChild? row12112Orientation.signs box12112_15_gram315_run0 0 0 2 8 (-79518198899638) true = box12112_15_gram315_right := by decide +kernel

private def box12112_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram315_left.bind (run row12112Orientation.signs 11 0x82969285956393626598958692869563658253828632))).map Grid.toRows)
private def box12112_15_gram316_run0 : Option (Grid 12) := box12112_15_gram316_run0Rows.map Grid.ofRows
private theorem box12112_15_gram316_run0_eq : (box12112_15_gram315_left.bind (run row12112Orientation.signs 11 0x82969285956393626598958692869563658253828632)) = box12112_15_gram316_run0 := by decide +kernel

private theorem box12112_15_gram316_run : box12112_15_gram315_left.bind (run row12112Orientation.signs 11 0x82969285956393626598958692869563658253828632) = box12112_15_gram316_run0 :=
  box12112_15_gram316_run0_eq

def box12112_15_gram316 : Tree 12 := .close 11 0x82969285956393626598958692869563658253828632
private theorem box12112_15_gram316_checked : box12112_15_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram316_run (by decide +kernel)

private def box12112_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram315_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_15_gram317_run0 : Option (Grid 12) := box12112_15_gram317_run0Rows.map Grid.ofRows
private theorem box12112_15_gram317_run0_eq : (box12112_15_gram315_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_15_gram317_run0 := by decide +kernel

private theorem box12112_15_gram317_run : box12112_15_gram315_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_15_gram317_run0 :=
  box12112_15_gram317_run0_eq

def box12112_15_gram317 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_15_gram317_checked : box12112_15_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram317_run (by decide +kernel)

def box12112_15_gram315 : Tree 12 := .split 4 0x9562936292716532 2 8 (-79518198899638) box12112_15_gram316 box12112_15_gram317
private theorem box12112_15_gram315_checked : box12112_15_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram315_run box12112_15_gram315_left_eq box12112_15_gram315_right_eq box12112_15_gram316_checked box12112_15_gram317_checked

private def box12112_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram314_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_15_gram318_run0 : Option (Grid 12) := box12112_15_gram318_run0Rows.map Grid.ofRows
private theorem box12112_15_gram318_run0_eq : (box12112_15_gram314_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_15_gram318_run0 := by decide +kernel

private theorem box12112_15_gram318_run : box12112_15_gram314_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_15_gram318_run0 :=
  box12112_15_gram318_run0_eq

private def box12112_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram318_run0 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram318_left : Option (Grid 12) := box12112_15_gram318_leftRows.map Grid.ofRows
private theorem box12112_15_gram318_left_eq : splitChild? row12112Orientation.signs box12112_15_gram318_run0 0 0 2 8 (-79518198899638) false = box12112_15_gram318_left := by decide +kernel

private def box12112_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram318_run0 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram318_right : Option (Grid 12) := box12112_15_gram318_rightRows.map Grid.ofRows
private theorem box12112_15_gram318_right_eq : splitChild? row12112Orientation.signs box12112_15_gram318_run0 0 0 2 8 (-79518198899638) true = box12112_15_gram318_right := by decide +kernel

private def box12112_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram318_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132))).map Grid.toRows)
private def box12112_15_gram319_run0 : Option (Grid 12) := box12112_15_gram319_run0Rows.map Grid.ofRows
private theorem box12112_15_gram319_run0_eq : (box12112_15_gram318_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132)) = box12112_15_gram319_run0 := by decide +kernel

private theorem box12112_15_gram319_run : box12112_15_gram318_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132) = box12112_15_gram319_run0 :=
  box12112_15_gram319_run0_eq

def box12112_15_gram319 : Tree 12 := .close 9 0x619464838491439191829362928686328132
private theorem box12112_15_gram319_checked : box12112_15_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram319_run (by decide +kernel)

private def box12112_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram318_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032))).map Grid.toRows)
private def box12112_15_gram320_run0 : Option (Grid 12) := box12112_15_gram320_run0Rows.map Grid.ofRows
private theorem box12112_15_gram320_run0_eq : (box12112_15_gram318_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032)) = box12112_15_gram320_run0 := by decide +kernel

private theorem box12112_15_gram320_run : box12112_15_gram318_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032) = box12112_15_gram320_run0 :=
  box12112_15_gram320_run0_eq

def box12112_15_gram320 : Tree 12 := .close 9 0x619491848421648042859182863281328032
private theorem box12112_15_gram320_checked : box12112_15_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram320_run (by decide +kernel)

def box12112_15_gram318 : Tree 12 := .split 2 0x61326032 2 8 (-79518198899638) box12112_15_gram319 box12112_15_gram320
private theorem box12112_15_gram318_checked : box12112_15_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram314_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram318_run box12112_15_gram318_left_eq box12112_15_gram318_right_eq box12112_15_gram319_checked box12112_15_gram320_checked

def box12112_15_gram314 : Tree 12 := .split 4 0x8652421072832130 3 6 (-44241600359424) box12112_15_gram315 box12112_15_gram318
private theorem box12112_15_gram314_checked : box12112_15_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram314_run box12112_15_gram314_left_eq box12112_15_gram314_right_eq box12112_15_gram315_checked box12112_15_gram318_checked

def box12112_15_gram312 : Tree 12 := .split 0 0x0 2 3 (70449331964593) box12112_15_gram313 box12112_15_gram314
private theorem box12112_15_gram312_checked : box12112_15_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram312_run box12112_15_gram312_left_eq box12112_15_gram312_right_eq box12112_15_gram313_checked box12112_15_gram314_checked

def box12112_15_gram298 : Tree 12 := .split 6 0x613051207263506365326032 2 8 (-91084123580941) box12112_15_gram299 box12112_15_gram312
private theorem box12112_15_gram298_checked : box12112_15_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram298_run box12112_15_gram298_left_eq box12112_15_gram298_right_eq box12112_15_gram299_checked box12112_15_gram312_checked

def box12112_15_gram286 : Tree 12 := .split 0 0x0 3 6 (-56193265633395) box12112_15_gram287 box12112_15_gram298
private theorem box12112_15_gram286_checked : box12112_15_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram286_run box12112_15_gram286_left_eq box12112_15_gram286_right_eq box12112_15_gram287_checked box12112_15_gram298_checked

def box12112_15_gram266 : Tree 12 := .split 0 0x0 2 3 (54195746474102) box12112_15_gram267 box12112_15_gram286
private theorem box12112_15_gram266_checked : box12112_15_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram266_run box12112_15_gram266_left_eq box12112_15_gram266_right_eq box12112_15_gram267_checked box12112_15_gram286_checked

private def box12112_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram265_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_15_gram321_run0 : Option (Grid 12) := box12112_15_gram321_run0Rows.map Grid.ofRows
private theorem box12112_15_gram321_run0_eq : (box12112_15_gram265_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_15_gram321_run0 := by decide +kernel

private theorem box12112_15_gram321_run : box12112_15_gram265_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_15_gram321_run0 :=
  box12112_15_gram321_run0_eq

private def box12112_15_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram321_run0 0 0 2 3 (54195746474102) false).map Grid.toRows)
private def box12112_15_gram321_left : Option (Grid 12) := box12112_15_gram321_leftRows.map Grid.ofRows
private theorem box12112_15_gram321_left_eq : splitChild? row12112Orientation.signs box12112_15_gram321_run0 0 0 2 3 (54195746474102) false = box12112_15_gram321_left := by decide +kernel

private def box12112_15_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram321_run0 0 0 2 3 (54195746474102) true).map Grid.toRows)
private def box12112_15_gram321_right : Option (Grid 12) := box12112_15_gram321_rightRows.map Grid.ofRows
private theorem box12112_15_gram321_right_eq : splitChild? row12112Orientation.signs box12112_15_gram321_run0 0 0 2 3 (54195746474102) true = box12112_15_gram321_right := by decide +kernel

private def box12112_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram321_left.bind (run row12112Orientation.signs 8 0x93629283936292868632865265322130))).map Grid.toRows)
private def box12112_15_gram322_run0 : Option (Grid 12) := box12112_15_gram322_run0Rows.map Grid.ofRows
private theorem box12112_15_gram322_run0_eq : (box12112_15_gram321_left.bind (run row12112Orientation.signs 8 0x93629283936292868632865265322130)) = box12112_15_gram322_run0 := by decide +kernel

private theorem box12112_15_gram322_run : box12112_15_gram321_left.bind (run row12112Orientation.signs 8 0x93629283936292868632865265322130) = box12112_15_gram322_run0 :=
  box12112_15_gram322_run0_eq

private def box12112_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram322_run0 0 0 2 8 (-45719312520959) false).map Grid.toRows)
private def box12112_15_gram322_left : Option (Grid 12) := box12112_15_gram322_leftRows.map Grid.ofRows
private theorem box12112_15_gram322_left_eq : splitChild? row12112Orientation.signs box12112_15_gram322_run0 0 0 2 8 (-45719312520959) false = box12112_15_gram322_left := by decide +kernel

private def box12112_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram322_run0 0 0 2 8 (-45719312520959) true).map Grid.toRows)
private def box12112_15_gram322_right : Option (Grid 12) := box12112_15_gram322_rightRows.map Grid.ofRows
private theorem box12112_15_gram322_right_eq : splitChild? row12112Orientation.signs box12112_15_gram322_run0 0 0 2 8 (-45719312520959) true = box12112_15_gram322_right := by decide +kernel

private def box12112_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram322_left.bind (run row12112Orientation.signs 10 0x4321439842858421218081324298819391839382))).map Grid.toRows)
private def box12112_15_gram323_run0 : Option (Grid 12) := box12112_15_gram323_run0Rows.map Grid.ofRows
private theorem box12112_15_gram323_run0_eq : (box12112_15_gram322_left.bind (run row12112Orientation.signs 10 0x4321439842858421218081324298819391839382)) = box12112_15_gram323_run0 := by decide +kernel

private theorem box12112_15_gram323_run : box12112_15_gram322_left.bind (run row12112Orientation.signs 10 0x4321439842858421218081324298819391839382) = box12112_15_gram323_run0 :=
  box12112_15_gram323_run0_eq

def box12112_15_gram323 : Tree 12 := .close 10 0x4321439842858421218081324298819391839382
private theorem box12112_15_gram323_checked : box12112_15_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram323_run (by decide +kernel)

private def box12112_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram322_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_15_gram324_run0 : Option (Grid 12) := box12112_15_gram324_run0Rows.map Grid.ofRows
private theorem box12112_15_gram324_run0_eq : (box12112_15_gram322_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_15_gram324_run0 := by decide +kernel

private theorem box12112_15_gram324_run : box12112_15_gram322_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_15_gram324_run0 :=
  box12112_15_gram324_run0_eq

def box12112_15_gram324 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_15_gram324_checked : box12112_15_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram324_run (by decide +kernel)

def box12112_15_gram322 : Tree 12 := .split 8 0x93629283936292868632865265322130 2 8 (-45719312520959) box12112_15_gram323 box12112_15_gram324
private theorem box12112_15_gram322_checked : box12112_15_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram322_run box12112_15_gram322_left_eq box12112_15_gram322_right_eq box12112_15_gram323_checked box12112_15_gram324_checked

private def box12112_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram321_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_15_gram325_run0 : Option (Grid 12) := box12112_15_gram325_run0Rows.map Grid.ofRows
private theorem box12112_15_gram325_run0_eq : (box12112_15_gram321_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_15_gram325_run0 := by decide +kernel

private theorem box12112_15_gram325_run : box12112_15_gram321_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_15_gram325_run0 :=
  box12112_15_gram325_run0_eq

def box12112_15_gram325 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_15_gram325_checked : box12112_15_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram325_run (by decide +kernel)

def box12112_15_gram321 : Tree 12 := .split 1 0x4285 2 3 (54195746474102) box12112_15_gram322 box12112_15_gram325
private theorem box12112_15_gram321_checked : box12112_15_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram321_run box12112_15_gram321_left_eq box12112_15_gram321_right_eq box12112_15_gram322_checked box12112_15_gram325_checked

def box12112_15_gram265 : Tree 12 := .split 2 0xb2637263 2 8 (-67952274218334) box12112_15_gram266 box12112_15_gram321
theorem box12112_15_gram265_checked : box12112_15_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram265_run box12112_15_gram265_left_eq box12112_15_gram265_right_eq box12112_15_gram266_checked box12112_15_gram321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
