module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram262_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_3_gram263_run0 : Option (Grid 12) := box12112_3_gram263_run0Rows.map Grid.ofRows
private theorem box12112_3_gram263_run0_eq : (box12112_3_gram262_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_3_gram263_run0 := by decide +kernel

private theorem box12112_3_gram263_run : box12112_3_gram262_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_3_gram263_run0 :=
  box12112_3_gram263_run0_eq

private def box12112_3_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram263_run0 0 0 2 3 (46295951994433) false).map Grid.toRows)
private def box12112_3_gram263_left : Option (Grid 12) := box12112_3_gram263_leftRows.map Grid.ofRows
private theorem box12112_3_gram263_left_eq : splitChild? row12112Orientation.signs box12112_3_gram263_run0 0 0 2 3 (46295951994433) false = box12112_3_gram263_left := by decide +kernel

private def box12112_3_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram263_run0 0 0 2 3 (46295951994433) true).map Grid.toRows)
private def box12112_3_gram263_right : Option (Grid 12) := box12112_3_gram263_rightRows.map Grid.ofRows
private theorem box12112_3_gram263_right_eq : splitChild? row12112Orientation.signs box12112_3_gram263_run0 0 0 2 3 (46295951994433) true = box12112_3_gram263_right := by decide +kernel

private def box12112_3_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram263_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_3_gram264_run0 : Option (Grid 12) := box12112_3_gram264_run0Rows.map Grid.ofRows
private theorem box12112_3_gram264_run0_eq : (box12112_3_gram263_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_3_gram264_run0 := by decide +kernel

private theorem box12112_3_gram264_run : box12112_3_gram263_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_3_gram264_run0 :=
  box12112_3_gram264_run0_eq

private def box12112_3_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram264_run0 0 0 3 6 (34890056494875) false).map Grid.toRows)
private def box12112_3_gram264_left : Option (Grid 12) := box12112_3_gram264_leftRows.map Grid.ofRows
private theorem box12112_3_gram264_left_eq : splitChild? row12112Orientation.signs box12112_3_gram264_run0 0 0 3 6 (34890056494875) false = box12112_3_gram264_left := by decide +kernel

private def box12112_3_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram264_run0 0 0 3 6 (34890056494875) true).map Grid.toRows)
private def box12112_3_gram264_right : Option (Grid 12) := box12112_3_gram264_rightRows.map Grid.ofRows
private theorem box12112_3_gram264_right_eq : splitChild? row12112Orientation.signs box12112_3_gram264_run0 0 0 3 6 (34890056494875) true = box12112_3_gram264_right := by decide +kernel

private def box12112_3_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram264_left.bind (run row12112Orientation.signs 5 0x86535162653261326032))).map Grid.toRows)
private def box12112_3_gram265_run0 : Option (Grid 12) := box12112_3_gram265_run0Rows.map Grid.ofRows
private theorem box12112_3_gram265_run0_eq : (box12112_3_gram264_left.bind (run row12112Orientation.signs 5 0x86535162653261326032)) = box12112_3_gram265_run0 := by decide +kernel

private theorem box12112_3_gram265_run : box12112_3_gram264_left.bind (run row12112Orientation.signs 5 0x86535162653261326032) = box12112_3_gram265_run0 :=
  box12112_3_gram265_run0_eq

private def box12112_3_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram265_run0 0 0 2 8 (-180863021787638) false).map Grid.toRows)
private def box12112_3_gram265_left : Option (Grid 12) := box12112_3_gram265_leftRows.map Grid.ofRows
private theorem box12112_3_gram265_left_eq : splitChild? row12112Orientation.signs box12112_3_gram265_run0 0 0 2 8 (-180863021787638) false = box12112_3_gram265_left := by decide +kernel

private def box12112_3_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram265_run0 0 0 2 8 (-180863021787638) true).map Grid.toRows)
private def box12112_3_gram265_right : Option (Grid 12) := box12112_3_gram265_rightRows.map Grid.ofRows
private theorem box12112_3_gram265_right_eq : splitChild? row12112Orientation.signs box12112_3_gram265_run0 0 0 2 8 (-180863021787638) true = box12112_3_gram265_right := by decide +kernel

private def box12112_3_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram265_left.bind (run row12112Orientation.signs 4 0x5283328080628632))).map Grid.toRows)
private def box12112_3_gram266_run0 : Option (Grid 12) := box12112_3_gram266_run0Rows.map Grid.ofRows
private theorem box12112_3_gram266_run0_eq : (box12112_3_gram265_left.bind (run row12112Orientation.signs 4 0x5283328080628632)) = box12112_3_gram266_run0 := by decide +kernel

private theorem box12112_3_gram266_run : box12112_3_gram265_left.bind (run row12112Orientation.signs 4 0x5283328080628632) = box12112_3_gram266_run0 :=
  box12112_3_gram266_run0_eq

def box12112_3_gram266 : Tree 12 := .close 4 0x5283328080628632
private theorem box12112_3_gram266_checked : box12112_3_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram266_run (by decide +kernel)

private def box12112_3_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram265_right.bind (run row12112Orientation.signs 4 0x7285756376835082))).map Grid.toRows)
private def box12112_3_gram267_run0 : Option (Grid 12) := box12112_3_gram267_run0Rows.map Grid.ofRows
private theorem box12112_3_gram267_run0_eq : (box12112_3_gram265_right.bind (run row12112Orientation.signs 4 0x7285756376835082)) = box12112_3_gram267_run0 := by decide +kernel

private theorem box12112_3_gram267_run : box12112_3_gram265_right.bind (run row12112Orientation.signs 4 0x7285756376835082) = box12112_3_gram267_run0 :=
  box12112_3_gram267_run0_eq

private def box12112_3_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram267_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram267_left : Option (Grid 12) := box12112_3_gram267_leftRows.map Grid.ofRows
private theorem box12112_3_gram267_left_eq : splitChild? row12112Orientation.signs box12112_3_gram267_run0 0 0 2 3 (30756420814440) false = box12112_3_gram267_left := by decide +kernel

private def box12112_3_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram267_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram267_right : Option (Grid 12) := box12112_3_gram267_rightRows.map Grid.ofRows
private theorem box12112_3_gram267_right_eq : splitChild? row12112Orientation.signs box12112_3_gram267_run0 0 0 2 3 (30756420814440) true = box12112_3_gram267_right := by decide +kernel

private def box12112_3_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram267_left.bind (run row12112Orientation.signs 24 0xa8b57285b873b563b263b372b263b3727532b263b3727285b263b3727532728575324210728572837563b26365322130))).map Grid.toRows)
private def box12112_3_gram268_run0 : Option (Grid 12) := box12112_3_gram268_run0Rows.map Grid.ofRows
private theorem box12112_3_gram268_run0_eq : (box12112_3_gram267_left.bind (run row12112Orientation.signs 24 0xa8b57285b873b563b263b372b263b3727532b263b3727285b263b3727532728575324210728572837563b26365322130)) = box12112_3_gram268_run0 := by decide +kernel

private theorem box12112_3_gram268_run : box12112_3_gram267_left.bind (run row12112Orientation.signs 24 0xa8b57285b873b563b263b372b263b3727532b263b3727285b263b3727532728575324210728572837563b26365322130) = box12112_3_gram268_run0 :=
  box12112_3_gram268_run0_eq

private def box12112_3_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram268_run0 0 0 3 6 (22773149462196) false).map Grid.toRows)
private def box12112_3_gram268_left : Option (Grid 12) := box12112_3_gram268_leftRows.map Grid.ofRows
private theorem box12112_3_gram268_left_eq : splitChild? row12112Orientation.signs box12112_3_gram268_run0 0 0 3 6 (22773149462196) false = box12112_3_gram268_left := by decide +kernel

private def box12112_3_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram268_run0 0 0 3 6 (22773149462196) true).map Grid.toRows)
private def box12112_3_gram268_right : Option (Grid 12) := box12112_3_gram268_rightRows.map Grid.ofRows
private theorem box12112_3_gram268_right_eq : splitChild? row12112Orientation.signs box12112_3_gram268_run0 0 0 3 6 (22773149462196) true = box12112_3_gram268_right := by decide +kernel

private def box12112_3_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram268_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3b2b372a341a2314310a285b263a253a3b243b2b372a17271324251a341403154ba7285b5637563b263a7b243b2b372a172425154baa3b7a8b5a7b5a28576b3b563b2635163b37265326132))).map Grid.toRows)
private def box12112_3_gram269_run0 : Option (Grid 12) := box12112_3_gram269_run0Rows.map Grid.ofRows
private theorem box12112_3_gram269_run0_eq : (box12112_3_gram268_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3b2b372a341a2314310a285b263a253a3b243b2b372a17271324251a341403154ba7285b5637563b263a7b243b2b372a172425154baa3b7a8b5a7b5a28576b3b563b2635163b37265326132)) = box12112_3_gram269_run0 := by decide +kernel

private def box12112_3_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram269_run0.bind (run row12112Orientation.signs 8 0xb2a3a253a3b2b372a341a2314310a285))).map Grid.toRows)
private def box12112_3_gram269_run32 : Option (Grid 12) := box12112_3_gram269_run32Rows.map Grid.ofRows
private theorem box12112_3_gram269_run32_eq : (box12112_3_gram269_run0.bind (run row12112Orientation.signs 8 0xb2a3a253a3b2b372a341a2314310a285)) = box12112_3_gram269_run32 := by decide +kernel

private theorem box12112_3_gram269_run : box12112_3_gram268_left.bind (run row12112Orientation.signs 40 0xb2a3a253a3b2b372a341a2314310a285b263a253a3b243b2b372a17271324251a341403154ba7285b5637563b263a7b243b2b372a172425154baa3b7a8b5a7b5a28576b3b563b2635163b37265326132) = box12112_3_gram269_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb2a3a253a3b2b372a341a2314310a285b263a253a3b243b2b372a17271324251a341403154ba7285b5637563b263a7b243b2b372a172425154baa3b7a8b5a7b5a28576b3b563b2635163b37265326132 box12112_3_gram269_run0_eq (box12112_3_gram269_run32_eq)

def box12112_3_gram269 : Tree 12 := .close 40 0xb2a3a253a3b2b372a341a2314310a285b263a253a3b243b2b372a17271324251a341403154ba7285b5637563b263a7b243b2b372a172425154baa3b7a8b5a7b5a28576b3b563b2635163b37265326132
private theorem box12112_3_gram269_checked : box12112_3_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram269_run (by decide +kernel)

private def box12112_3_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram268_right.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a341a2314310a3b243b2b372a172a3414031a285b263a253a7b2a3b243b2b372a1727132425154baa3b7a8b5a7b5a285b563b2635163b37265326132))).map Grid.toRows)
private def box12112_3_gram270_run0 : Option (Grid 12) := box12112_3_gram270_run0Rows.map Grid.ofRows
private theorem box12112_3_gram270_run0_eq : (box12112_3_gram268_right.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a341a2314310a3b243b2b372a172a3414031a285b263a253a7b2a3b243b2b372a1727132425154baa3b7a8b5a7b5a285b563b2635163b37265326132)) = box12112_3_gram270_run0 := by decide +kernel

private def box12112_3_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram270_run0.bind (run row12112Orientation.signs 2 0x21a3a253))).map Grid.toRows)
private def box12112_3_gram270_run32 : Option (Grid 12) := box12112_3_gram270_run32Rows.map Grid.ofRows
private theorem box12112_3_gram270_run32_eq : (box12112_3_gram270_run0.bind (run row12112Orientation.signs 2 0x21a3a253)) = box12112_3_gram270_run32 := by decide +kernel

private theorem box12112_3_gram270_run : box12112_3_gram268_right.bind (run row12112Orientation.signs 34 0x21a3a253a352a132a341a2314310a3b243b2b372a172a3414031a285b263a253a7b2a3b243b2b372a1727132425154baa3b7a8b5a7b5a285b563b2635163b37265326132) = box12112_3_gram270_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x21a3a253a352a132a341a2314310a3b243b2b372a172a3414031a285b263a253a7b2a3b243b2b372a1727132425154baa3b7a8b5a7b5a285b563b2635163b37265326132 box12112_3_gram270_run0_eq (box12112_3_gram270_run32_eq)

def box12112_3_gram270 : Tree 12 := .close 34 0x21a3a253a352a132a341a2314310a3b243b2b372a172a3414031a285b263a253a7b2a3b243b2b372a1727132425154baa3b7a8b5a7b5a285b563b2635163b37265326132
private theorem box12112_3_gram270_checked : box12112_3_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram270_run (by decide +kernel)

def box12112_3_gram268 : Tree 12 := .split 24 0xa8b57285b873b563b263b372b263b3727532b263b3727285b263b3727532728575324210728572837563b26365322130 3 6 (22773149462196) box12112_3_gram269 box12112_3_gram270
private theorem box12112_3_gram268_checked : box12112_3_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram268_run box12112_3_gram268_left_eq box12112_3_gram268_right_eq box12112_3_gram269_checked box12112_3_gram270_checked

private def box12112_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram267_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251b321b1a57285b563b263b372a172753271327285a052805275325032a25175217285a194728391837563b26350639362b1627632813261325132603292712130))).map Grid.toRows)
private def box12112_3_gram271_run0 : Option (Grid 12) := box12112_3_gram271_run0Rows.map Grid.ofRows
private theorem box12112_3_gram271_run0_eq : (box12112_3_gram267_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251b321b1a57285b563b263b372a172753271327285a052805275325032a25175217285a194728391837563b26350639362b1627632813261325132603292712130)) = box12112_3_gram271_run0 := by decide +kernel

private def box12112_3_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram271_run0.bind (run row12112Orientation.signs 21 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251))).map Grid.toRows)
private def box12112_3_gram271_run32 : Option (Grid 12) := box12112_3_gram271_run32Rows.map Grid.ofRows
private theorem box12112_3_gram271_run32_eq : (box12112_3_gram271_run0.bind (run row12112Orientation.signs 21 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251)) = box12112_3_gram271_run32 := by decide +kernel

private theorem box12112_3_gram271_run : box12112_3_gram267_right.bind (run row12112Orientation.signs 53 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251b321b1a57285b563b263b372a172753271327285a052805275325032a25175217285a194728391837563b26350639362b1627632813261325132603292712130) = box12112_3_gram271_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251b321b1a57285b563b263b372a172753271327285a052805275325032a25175217285a194728391837563b26350639362b1627632813261325132603292712130 box12112_3_gram271_run0_eq (box12112_3_gram271_run32_eq)

def box12112_3_gram271 : Tree 12 := .close 53 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172a172b1327132b032a251b321b1a57285b563b263b372a172753271327285a052805275325032a25175217285a194728391837563b26350639362b1627632813261325132603292712130
private theorem box12112_3_gram271_checked : box12112_3_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram271_run (by decide +kernel)

def box12112_3_gram267 : Tree 12 := .split 4 0x7285756376835082 2 3 (30756420814440) box12112_3_gram268 box12112_3_gram271
private theorem box12112_3_gram267_checked : box12112_3_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram267_run box12112_3_gram267_left_eq box12112_3_gram267_right_eq box12112_3_gram268_checked box12112_3_gram271_checked

def box12112_3_gram265 : Tree 12 := .split 5 0x86535162653261326032 2 8 (-180863021787638) box12112_3_gram266 box12112_3_gram267
private theorem box12112_3_gram265_checked : box12112_3_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram265_run box12112_3_gram265_left_eq box12112_3_gram265_right_eq box12112_3_gram266_checked box12112_3_gram267_checked

private def box12112_3_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram264_right.bind (run row12112Orientation.signs 7 0x7563768351635162653261326032))).map Grid.toRows)
private def box12112_3_gram272_run0 : Option (Grid 12) := box12112_3_gram272_run0Rows.map Grid.ofRows
private theorem box12112_3_gram272_run0_eq : (box12112_3_gram264_right.bind (run row12112Orientation.signs 7 0x7563768351635162653261326032)) = box12112_3_gram272_run0 := by decide +kernel

private theorem box12112_3_gram272_run : box12112_3_gram264_right.bind (run row12112Orientation.signs 7 0x7563768351635162653261326032) = box12112_3_gram272_run0 :=
  box12112_3_gram272_run0_eq

private def box12112_3_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram272_run0 0 0 2 8 (-180863021787638) false).map Grid.toRows)
private def box12112_3_gram272_left : Option (Grid 12) := box12112_3_gram272_leftRows.map Grid.ofRows
private theorem box12112_3_gram272_left_eq : splitChild? row12112Orientation.signs box12112_3_gram272_run0 0 0 2 8 (-180863021787638) false = box12112_3_gram272_left := by decide +kernel

private def box12112_3_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram272_run0 0 0 2 8 (-180863021787638) true).map Grid.toRows)
private def box12112_3_gram272_right : Option (Grid 12) := box12112_3_gram272_rightRows.map Grid.ofRows
private theorem box12112_3_gram272_right_eq : splitChild? row12112Orientation.signs box12112_3_gram272_run0 0 0 2 8 (-180863021787638) true = box12112_3_gram272_right := by decide +kernel

private def box12112_3_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram272_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b26350638653a7b26082b37286327532653280327032603232805386728575837283b1737563b26386535382653280323280b387538686535382b08250828062b8328632))).map Grid.toRows)
private def box12112_3_gram273_run0 : Option (Grid 12) := box12112_3_gram273_run0Rows.map Grid.ofRows
private theorem box12112_3_gram273_run0_eq : (box12112_3_gram272_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b26350638653a7b26082b37286327532653280327032603232805386728575837283b1737563b26386535382653280323280b387538686535382b08250828062b8328632)) = box12112_3_gram273_run0 := by decide +kernel

private def box12112_3_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram273_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b2635063))).map Grid.toRows)
private def box12112_3_gram273_run32 : Option (Grid 12) := box12112_3_gram273_run32Rows.map Grid.ofRows
private theorem box12112_3_gram273_run32_eq : (box12112_3_gram273_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b2635063)) = box12112_3_gram273_run32 := by decide +kernel

private def box12112_3_gram273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram273_run32.bind (run row12112Orientation.signs 32 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b4328032))).map Grid.toRows)
private def box12112_3_gram273_run64 : Option (Grid 12) := box12112_3_gram273_run64Rows.map Grid.ofRows
private theorem box12112_3_gram273_run64_eq : (box12112_3_gram273_run32.bind (run row12112Orientation.signs 32 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b4328032)) = box12112_3_gram273_run64 := by decide +kernel

private def box12112_3_gram273_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram273_run64.bind (run row12112Orientation.signs 15 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a341))).map Grid.toRows)
private def box12112_3_gram273_run96 : Option (Grid 12) := box12112_3_gram273_run96Rows.map Grid.ofRows
private theorem box12112_3_gram273_run96_eq : (box12112_3_gram273_run64.bind (run row12112Orientation.signs 15 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a341)) = box12112_3_gram273_run96 := by decide +kernel

private theorem box12112_3_gram273_run : box12112_3_gram272_left.bind (run row12112Orientation.signs 111 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b26350638653a7b26082b37286327532653280327032603232805386728575837283b1737563b26386535382653280323280b387538686535382b08250828062b8328632) = box12112_3_gram273_run96 :=
  run_from_eq row12112Orientation.signs 32 79 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b26350638653a7b26082b37286327532653280327032603232805386728575837283b1737563b26386535382653280323280b387538686535382b08250828062b8328632 box12112_3_gram273_run0_eq (run_from_eq row12112Orientation.signs 32 47 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b2635063 box12112_3_gram273_run32_eq (run_from_eq row12112Orientation.signs 32 15 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b4328032 box12112_3_gram273_run64_eq (box12112_3_gram273_run96_eq)))

def box12112_3_gram273 : Tree 12 := .close 111 0xb1a4a1949183b45343b25382b3729362b532b432b132a13281324251a3413280a150513051204310421054baa0b8a0b753869286a8b5a3b5a2857285a875936582b3b873b5637563b263b063865376b243b25082b37286326532b432803240514280213051204310421054baa3b795865386a7b57285708572838273b563b2638653b37240517580328051302130512054ba538672857283b563b26350638653a7b26082b37286327532653280327032603232805386728575837283b1737563b26386535382653280323280b387538686535382b08250828062b8328632
private theorem box12112_3_gram273_checked : box12112_3_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram272_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram273_run (by decide +kernel)

private def box12112_3_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram272_right.bind (run row12112Orientation.signs 21 0x7285b263b37275327285b263b37275327285b173b263b37275327285b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_3_gram274_run0 : Option (Grid 12) := box12112_3_gram274_run0Rows.map Grid.ofRows
private theorem box12112_3_gram274_run0_eq : (box12112_3_gram272_right.bind (run row12112Orientation.signs 21 0x7285b263b37275327285b263b37275327285b173b263b37275327285b263b37275327285b26375327285)) = box12112_3_gram274_run0 := by decide +kernel

private theorem box12112_3_gram274_run : box12112_3_gram272_right.bind (run row12112Orientation.signs 21 0x7285b263b37275327285b263b37275327285b173b263b37275327285b263b37275327285b26375327285) = box12112_3_gram274_run0 :=
  box12112_3_gram274_run0_eq

private def box12112_3_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram274_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram274_left : Option (Grid 12) := box12112_3_gram274_leftRows.map Grid.ofRows
private theorem box12112_3_gram274_left_eq : splitChild? row12112Orientation.signs box12112_3_gram274_run0 0 0 2 3 (30756420814440) false = box12112_3_gram274_left := by decide +kernel

private def box12112_3_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram274_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram274_right : Option (Grid 12) := box12112_3_gram274_rightRows.map Grid.ofRows
private theorem box12112_3_gram274_right_eq : splitChild? row12112Orientation.signs box12112_3_gram274_run0 0 0 2 3 (30756420814440) true = box12112_3_gram274_right := by decide +kernel

private def box12112_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram274_left.bind (run row12112Orientation.signs 27 0xa3b6a285b263a6b276b2b372b362b263b372a8b5a2857285b873b563b263b372b3627532b263b3724210728572837532653251322130))).map Grid.toRows)
private def box12112_3_gram275_run0 : Option (Grid 12) := box12112_3_gram275_run0Rows.map Grid.ofRows
private theorem box12112_3_gram275_run0_eq : (box12112_3_gram274_left.bind (run row12112Orientation.signs 27 0xa3b6a285b263a6b276b2b372b362b263b372a8b5a2857285b873b563b263b372b3627532b263b3724210728572837532653251322130)) = box12112_3_gram275_run0 := by decide +kernel

private theorem box12112_3_gram275_run : box12112_3_gram274_left.bind (run row12112Orientation.signs 27 0xa3b6a285b263a6b276b2b372b362b263b372a8b5a2857285b873b563b263b372b3627532b263b3724210728572837532653251322130) = box12112_3_gram275_run0 :=
  box12112_3_gram275_run0_eq

private def box12112_3_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram275_run0 0 0 3 6 (47006963527554) false).map Grid.toRows)
private def box12112_3_gram275_left : Option (Grid 12) := box12112_3_gram275_leftRows.map Grid.ofRows
private theorem box12112_3_gram275_left_eq : splitChild? row12112Orientation.signs box12112_3_gram275_run0 0 0 3 6 (47006963527554) false = box12112_3_gram275_left := by decide +kernel

private def box12112_3_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram275_run0 0 0 3 6 (47006963527554) true).map Grid.toRows)
private def box12112_3_gram275_right : Option (Grid 12) := box12112_3_gram275_rightRows.map Grid.ofRows
private theorem box12112_3_gram275_right_eq : splitChild? row12112Orientation.signs box12112_3_gram275_run0 0 0 3 6 (47006963527554) true = box12112_3_gram275_right := by decide +kernel

private def box12112_3_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram275_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a341a2314310a3b243b2b372a1724251403154baa2b8a8b5a285b873b563b263a7b243b2b372b3627132425154baa8b5a7b5a3b57285a365b5637563b263516365326132))).map Grid.toRows)
private def box12112_3_gram276_run0 : Option (Grid 12) := box12112_3_gram276_run0Rows.map Grid.ofRows
private theorem box12112_3_gram276_run0_eq : (box12112_3_gram275_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a341a2314310a3b243b2b372a1724251403154baa2b8a8b5a285b873b563b263a7b243b2b372b3627132425154baa8b5a7b5a3b57285a365b5637563b263516365326132)) = box12112_3_gram276_run0 := by decide +kernel

private def box12112_3_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram276_run0.bind (run row12112Orientation.signs 6 0x21a3a253a352a132a341a231))).map Grid.toRows)
private def box12112_3_gram276_run32 : Option (Grid 12) := box12112_3_gram276_run32Rows.map Grid.ofRows
private theorem box12112_3_gram276_run32_eq : (box12112_3_gram276_run0.bind (run row12112Orientation.signs 6 0x21a3a253a352a132a341a231)) = box12112_3_gram276_run32 := by decide +kernel

private theorem box12112_3_gram276_run : box12112_3_gram275_left.bind (run row12112Orientation.signs 38 0x21a3a253a352a132a341a2314310a3b243b2b372a1724251403154baa2b8a8b5a285b873b563b263a7b243b2b372b3627132425154baa8b5a7b5a3b57285a365b5637563b263516365326132) = box12112_3_gram276_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21a3a253a352a132a341a2314310a3b243b2b372a1724251403154baa2b8a8b5a285b873b563b263a7b243b2b372b3627132425154baa8b5a7b5a3b57285a365b5637563b263516365326132 box12112_3_gram276_run0_eq (box12112_3_gram276_run32_eq)

def box12112_3_gram276 : Tree 12 := .close 38 0x21a3a253a352a132a341a2314310a3b243b2b372a1724251403154baa2b8a8b5a285b873b563b263a7b243b2b372b3627132425154baa8b5a7b5a3b57285a365b5637563b263516365326132
private theorem box12112_3_gram276_checked : box12112_3_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram276_run (by decide +kernel)

private def box12112_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram275_right.bind (run row12112Orientation.signs 16 0x21bab1a521a5a285b132a132a3b8a2b8a8b5a1b3b873b563b263a3b2b362b132))).map Grid.toRows)
private def box12112_3_gram277_run0 : Option (Grid 12) := box12112_3_gram277_run0Rows.map Grid.ofRows
private theorem box12112_3_gram277_run0_eq : (box12112_3_gram275_right.bind (run row12112Orientation.signs 16 0x21bab1a521a5a285b132a132a3b8a2b8a8b5a1b3b873b563b263a3b2b362b132)) = box12112_3_gram277_run0 := by decide +kernel

private theorem box12112_3_gram277_run : box12112_3_gram275_right.bind (run row12112Orientation.signs 16 0x21bab1a521a5a285b132a132a3b8a2b8a8b5a1b3b873b563b263a3b2b362b132) = box12112_3_gram277_run0 :=
  box12112_3_gram277_run0_eq

def box12112_3_gram277 : Tree 12 := .close 16 0x21bab1a521a5a285b132a132a3b8a2b8a8b5a1b3b873b563b263a3b2b362b132
private theorem box12112_3_gram277_checked : box12112_3_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram277_run (by decide +kernel)

def box12112_3_gram275 : Tree 12 := .split 27 0xa3b6a285b263a6b276b2b372b362b263b372a8b5a2857285b873b563b263b372b3627532b263b3724210728572837532653251322130 3 6 (47006963527554) box12112_3_gram276 box12112_3_gram277
private theorem box12112_3_gram275_checked : box12112_3_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram275_run box12112_3_gram275_left_eq box12112_3_gram275_right_eq box12112_3_gram276_checked box12112_3_gram277_checked

private def box12112_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram274_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_3_gram278_run0 : Option (Grid 12) := box12112_3_gram278_run0Rows.map Grid.ofRows
private theorem box12112_3_gram278_run0_eq : (box12112_3_gram274_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130)) = box12112_3_gram278_run0 := by decide +kernel

private def box12112_3_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram278_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b563b372b1729172a1527132))).map Grid.toRows)
private def box12112_3_gram278_run32 : Option (Grid 12) := box12112_3_gram278_run32Rows.map Grid.ofRows
private theorem box12112_3_gram278_run32_eq : (box12112_3_gram278_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b563b372b1729172a1527132)) = box12112_3_gram278_run32 := by decide +kernel

private theorem box12112_3_gram278_run : box12112_3_gram274_right.bind (run row12112Orientation.signs 40 0xb1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130) = box12112_3_gram278_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130 box12112_3_gram278_run0_eq (box12112_3_gram278_run32_eq)

def box12112_3_gram278 : Tree 12 := .close 40 0xb1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130
private theorem box12112_3_gram278_checked : box12112_3_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram278_run (by decide +kernel)

def box12112_3_gram274 : Tree 12 := .split 21 0x7285b263b37275327285b263b37275327285b173b263b37275327285b263b37275327285b26375327285 2 3 (30756420814440) box12112_3_gram275 box12112_3_gram278
private theorem box12112_3_gram274_checked : box12112_3_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram274_run box12112_3_gram274_left_eq box12112_3_gram274_right_eq box12112_3_gram275_checked box12112_3_gram278_checked

def box12112_3_gram272 : Tree 12 := .split 7 0x7563768351635162653261326032 2 8 (-180863021787638) box12112_3_gram273 box12112_3_gram274
private theorem box12112_3_gram272_checked : box12112_3_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram272_run box12112_3_gram272_left_eq box12112_3_gram272_right_eq box12112_3_gram273_checked box12112_3_gram274_checked

def box12112_3_gram264 : Tree 12 := .split 2 0x72832130 3 6 (34890056494875) box12112_3_gram265 box12112_3_gram272
private theorem box12112_3_gram264_checked : box12112_3_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram264_run box12112_3_gram264_left_eq box12112_3_gram264_right_eq box12112_3_gram265_checked box12112_3_gram272_checked

private def box12112_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram263_right.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_3_gram279_run0 : Option (Grid 12) := box12112_3_gram279_run0Rows.map Grid.ofRows
private theorem box12112_3_gram279_run0_eq : (box12112_3_gram263_right.bind (run row12112Orientation.signs 1 0x5283)) = box12112_3_gram279_run0 := by decide +kernel

private theorem box12112_3_gram279_run : box12112_3_gram263_right.bind (run row12112Orientation.signs 1 0x5283) = box12112_3_gram279_run0 :=
  box12112_3_gram279_run0_eq

def box12112_3_gram279 : Tree 12 := .close 1 0x5283
private theorem box12112_3_gram279_checked : box12112_3_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram279_run (by decide +kernel)

def box12112_3_gram263 : Tree 12 := .split 1 0x8652 2 3 (46295951994433) box12112_3_gram264 box12112_3_gram279
theorem box12112_3_gram263_checked : box12112_3_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram262_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram263_run box12112_3_gram263_left_eq box12112_3_gram263_right_eq box12112_3_gram264_checked box12112_3_gram279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
