module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1169_left.bind (run row12112Orientation.signs 7 0x7563726351207683506365326032))).map Grid.toRows)
private def box12112_31_gram1170_run0 : Option (Grid 12) := box12112_31_gram1170_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1170_run0_eq : (box12112_31_gram1169_left.bind (run row12112Orientation.signs 7 0x7563726351207683506365326032)) = box12112_31_gram1170_run0 := by decide +kernel

private theorem box12112_31_gram1170_run : box12112_31_gram1169_left.bind (run row12112Orientation.signs 7 0x7563726351207683506365326032) = box12112_31_gram1170_run0 :=
  box12112_31_gram1170_run0_eq

private def box12112_31_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1170_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1170_left : Option (Grid 12) := box12112_31_gram1170_leftRows.map Grid.ofRows
private theorem box12112_31_gram1170_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1170_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1170_left := by decide +kernel

private def box12112_31_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1170_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1170_right : Option (Grid 12) := box12112_31_gram1170_rightRows.map Grid.ofRows
private theorem box12112_31_gram1170_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1170_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1170_right := by decide +kernel

private def box12112_31_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1170_left.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_31_gram1171_run0 : Option (Grid 12) := box12112_31_gram1171_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1171_run0_eq : (box12112_31_gram1170_left.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_31_gram1171_run0 := by decide +kernel

private theorem box12112_31_gram1171_run : box12112_31_gram1170_left.bind (run row12112Orientation.signs 2 0x91727285) = box12112_31_gram1171_run0 :=
  box12112_31_gram1171_run0_eq

private def box12112_31_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1171_run0 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1171_left : Option (Grid 12) := box12112_31_gram1171_leftRows.map Grid.ofRows
private theorem box12112_31_gram1171_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1171_run0 0 0 2 3 (77678484929731) false = box12112_31_gram1171_left := by decide +kernel

private def box12112_31_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1171_run0 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1171_right : Option (Grid 12) := box12112_31_gram1171_rightRows.map Grid.ofRows
private theorem box12112_31_gram1171_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1171_run0 0 0 2 3 (77678484929731) true = box12112_31_gram1171_right := by decide +kernel

private def box12112_31_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1171_left.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_31_gram1172_run0 : Option (Grid 12) := box12112_31_gram1172_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1172_run0_eq : (box12112_31_gram1171_left.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_31_gram1172_run0 := by decide +kernel

private theorem box12112_31_gram1172_run : box12112_31_gram1171_left.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_31_gram1172_run0 :=
  box12112_31_gram1172_run0_eq

private def box12112_31_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1172_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram1172_left : Option (Grid 12) := box12112_31_gram1172_leftRows.map Grid.ofRows
private theorem box12112_31_gram1172_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1172_run0 0 0 3 6 (80818572367608) false = box12112_31_gram1172_left := by decide +kernel

private def box12112_31_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1172_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram1172_right : Option (Grid 12) := box12112_31_gram1172_rightRows.map Grid.ofRows
private theorem box12112_31_gram1172_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1172_run0 0 0 3 6 (80818572367608) true = box12112_31_gram1172_right := by decide +kernel

private def box12112_31_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1172_left.bind (run row12112Orientation.signs 4 0x7683756372636532))).map Grid.toRows)
private def box12112_31_gram1173_run0 : Option (Grid 12) := box12112_31_gram1173_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1173_run0_eq : (box12112_31_gram1172_left.bind (run row12112Orientation.signs 4 0x7683756372636532)) = box12112_31_gram1173_run0 := by decide +kernel

private theorem box12112_31_gram1173_run : box12112_31_gram1172_left.bind (run row12112Orientation.signs 4 0x7683756372636532) = box12112_31_gram1173_run0 :=
  box12112_31_gram1173_run0_eq

private def box12112_31_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1173_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1173_left : Option (Grid 12) := box12112_31_gram1173_leftRows.map Grid.ofRows
private theorem box12112_31_gram1173_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1173_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1173_left := by decide +kernel

private def box12112_31_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1173_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1173_right : Option (Grid 12) := box12112_31_gram1173_rightRows.map Grid.ofRows
private theorem box12112_31_gram1173_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1173_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1173_right := by decide +kernel

private def box12112_31_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1173_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_31_gram1174_run0 : Option (Grid 12) := box12112_31_gram1174_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1174_run0_eq : (box12112_31_gram1173_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_31_gram1174_run0 := by decide +kernel

private theorem box12112_31_gram1174_run : box12112_31_gram1173_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_31_gram1174_run0 :=
  box12112_31_gram1174_run0_eq

private def box12112_31_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1174_run0 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1174_left : Option (Grid 12) := box12112_31_gram1174_leftRows.map Grid.ofRows
private theorem box12112_31_gram1174_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1174_run0 0 0 2 3 (69803088129441) false = box12112_31_gram1174_left := by decide +kernel

private def box12112_31_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1174_run0 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1174_right : Option (Grid 12) := box12112_31_gram1174_rightRows.map Grid.ofRows
private theorem box12112_31_gram1174_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1174_run0 0 0 2 3 (69803088129441) true = box12112_31_gram1174_right := by decide +kernel

private def box12112_31_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1174_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132a1947283b2635382b3729162613292712130))).map Grid.toRows)
private def box12112_31_gram1175_run0 : Option (Grid 12) := box12112_31_gram1175_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1175_run0_eq : (box12112_31_gram1174_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132a1947283b2635382b3729162613292712130)) = box12112_31_gram1175_run0 := by decide +kernel

private theorem box12112_31_gram1175_run : box12112_31_gram1174_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132a1947283b2635382b3729162613292712130) = box12112_31_gram1175_run0 :=
  box12112_31_gram1175_run0_eq

def box12112_31_gram1175 : Tree 12 := .close 16 0xb1a5b563b372b172653271325132a1947283b2635382b3729162613292712130
private theorem box12112_31_gram1175_checked : box12112_31_gram1175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1174_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1175_run (by decide +kernel)

private def box12112_31_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1174_right.bind (run row12112Orientation.signs 32 0xb1a4b172a142b432a2b142b142514321421054bab263b372b172b4327132403143217283b563b263b372439142107285a1947563b2637263b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_31_gram1176_run0 : Option (Grid 12) := box12112_31_gram1176_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1176_run0_eq : (box12112_31_gram1174_right.bind (run row12112Orientation.signs 32 0xb1a4b172a142b432a2b142b142514321421054bab263b372b172b4327132403143217283b563b263b372439142107285a1947563b2637263b3729362916265326132513292712130)) = box12112_31_gram1176_run0 := by decide +kernel

private def box12112_31_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1176_run0.bind (run row12112Orientation.signs 4 0xb1a4b172a142b432))).map Grid.toRows)
private def box12112_31_gram1176_run32 : Option (Grid 12) := box12112_31_gram1176_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1176_run32_eq : (box12112_31_gram1176_run0.bind (run row12112Orientation.signs 4 0xb1a4b172a142b432)) = box12112_31_gram1176_run32 := by decide +kernel

private theorem box12112_31_gram1176_run : box12112_31_gram1174_right.bind (run row12112Orientation.signs 36 0xb1a4b172a142b432a2b142b142514321421054bab263b372b172b4327132403143217283b563b263b372439142107285a1947563b2637263b3729362916265326132513292712130) = box12112_31_gram1176_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b172a142b432a2b142b142514321421054bab263b372b172b4327132403143217283b563b263b372439142107285a1947563b2637263b3729362916265326132513292712130 box12112_31_gram1176_run0_eq (box12112_31_gram1176_run32_eq)

def box12112_31_gram1176 : Tree 12 := .close 36 0xb1a4b172a142b432a2b142b142514321421054bab263b372b172b4327132403143217283b563b263b372439142107285a1947563b2637263b3729362916265326132513292712130
private theorem box12112_31_gram1176_checked : box12112_31_gram1176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1174_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1176_run (by decide +kernel)

def box12112_31_gram1174 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (69803088129441) box12112_31_gram1175 box12112_31_gram1176
private theorem box12112_31_gram1174_checked : box12112_31_gram1174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1173_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1174_run box12112_31_gram1174_left_eq box12112_31_gram1174_right_eq box12112_31_gram1175_checked box12112_31_gram1176_checked

private def box12112_31_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1173_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_31_gram1177_run0 : Option (Grid 12) := box12112_31_gram1177_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1177_run0_eq : (box12112_31_gram1173_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_31_gram1177_run0 := by decide +kernel

private theorem box12112_31_gram1177_run : box12112_31_gram1173_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_31_gram1177_run0 :=
  box12112_31_gram1177_run0_eq

def box12112_31_gram1177 : Tree 12 := .close 2 0x86528632
private theorem box12112_31_gram1177_checked : box12112_31_gram1177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1173_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1177_run (by decide +kernel)

def box12112_31_gram1173 : Tree 12 := .split 4 0x7683756372636532 2 8 (-108857933793625) box12112_31_gram1174 box12112_31_gram1177
private theorem box12112_31_gram1173_checked : box12112_31_gram1173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1172_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1173_run box12112_31_gram1173_left_eq box12112_31_gram1173_right_eq box12112_31_gram1174_checked box12112_31_gram1177_checked

private def box12112_31_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1172_right.bind (run row12112Orientation.signs 4 0x7563726376836532))).map Grid.toRows)
private def box12112_31_gram1178_run0 : Option (Grid 12) := box12112_31_gram1178_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1178_run0_eq : (box12112_31_gram1172_right.bind (run row12112Orientation.signs 4 0x7563726376836532)) = box12112_31_gram1178_run0 := by decide +kernel

private theorem box12112_31_gram1178_run : box12112_31_gram1172_right.bind (run row12112Orientation.signs 4 0x7563726376836532) = box12112_31_gram1178_run0 :=
  box12112_31_gram1178_run0_eq

private def box12112_31_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1178_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1178_left : Option (Grid 12) := box12112_31_gram1178_leftRows.map Grid.ofRows
private theorem box12112_31_gram1178_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1178_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1178_left := by decide +kernel

private def box12112_31_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1178_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1178_right : Option (Grid 12) := box12112_31_gram1178_rightRows.map Grid.ofRows
private theorem box12112_31_gram1178_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1178_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1178_right := by decide +kernel

private def box12112_31_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1178_left.bind (run row12112Orientation.signs 4 0xb263b3727285b263))).map Grid.toRows)
private def box12112_31_gram1179_run0 : Option (Grid 12) := box12112_31_gram1179_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1179_run0_eq : (box12112_31_gram1178_left.bind (run row12112Orientation.signs 4 0xb263b3727285b263)) = box12112_31_gram1179_run0 := by decide +kernel

private theorem box12112_31_gram1179_run : box12112_31_gram1178_left.bind (run row12112Orientation.signs 4 0xb263b3727285b263) = box12112_31_gram1179_run0 :=
  box12112_31_gram1179_run0_eq

private def box12112_31_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1179_run0 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1179_left : Option (Grid 12) := box12112_31_gram1179_leftRows.map Grid.ofRows
private theorem box12112_31_gram1179_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1179_run0 0 0 2 3 (69803088129441) false = box12112_31_gram1179_left := by decide +kernel

private def box12112_31_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1179_run0 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1179_right : Option (Grid 12) := box12112_31_gram1179_rightRows.map Grid.ofRows
private theorem box12112_31_gram1179_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1179_run0 0 0 2 3 (69803088129441) true = box12112_31_gram1179_right := by decide +kernel

private def box12112_31_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1179_left.bind (run row12112Orientation.signs 7 0x3182816281528632613251322130))).map Grid.toRows)
private def box12112_31_gram1180_run0 : Option (Grid 12) := box12112_31_gram1180_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1180_run0_eq : (box12112_31_gram1179_left.bind (run row12112Orientation.signs 7 0x3182816281528632613251322130)) = box12112_31_gram1180_run0 := by decide +kernel

private theorem box12112_31_gram1180_run : box12112_31_gram1179_left.bind (run row12112Orientation.signs 7 0x3182816281528632613251322130) = box12112_31_gram1180_run0 :=
  box12112_31_gram1180_run0_eq

def box12112_31_gram1180 : Tree 12 := .close 7 0x3182816281528632613251322130
private theorem box12112_31_gram1180_checked : box12112_31_gram1180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1179_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1180_run (by decide +kernel)

private def box12112_31_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1179_right.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b263b372b172b362713243914210a1947283b2637263b372b362936291626132513292712130))).map Grid.toRows)
private def box12112_31_gram1181_run0 : Option (Grid 12) := box12112_31_gram1181_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1181_run0_eq : (box12112_31_gram1179_right.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b263b372b172b362713243914210a1947283b2637263b372b362936291626132513292712130)) = box12112_31_gram1181_run0 := by decide +kernel

private theorem box12112_31_gram1181_run : box12112_31_gram1179_right.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b263b372b172b362713243914210a1947283b2637263b372b362936291626132513292712130) = box12112_31_gram1181_run0 :=
  box12112_31_gram1181_run0_eq

def box12112_31_gram1181 : Tree 12 := .close 25 0xb1a4b172a152b432a2b14321b263b372b172b362713243914210a1947283b2637263b372b362936291626132513292712130
private theorem box12112_31_gram1181_checked : box12112_31_gram1181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1179_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1181_run (by decide +kernel)

def box12112_31_gram1179 : Tree 12 := .split 4 0xb263b3727285b263 2 3 (69803088129441) box12112_31_gram1180 box12112_31_gram1181
private theorem box12112_31_gram1179_checked : box12112_31_gram1179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1178_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1179_run box12112_31_gram1179_left_eq box12112_31_gram1179_right_eq box12112_31_gram1180_checked box12112_31_gram1181_checked

private def box12112_31_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1178_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_31_gram1182_run0 : Option (Grid 12) := box12112_31_gram1182_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1182_run0_eq : (box12112_31_gram1178_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_31_gram1182_run0 := by decide +kernel

private theorem box12112_31_gram1182_run : box12112_31_gram1178_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_31_gram1182_run0 :=
  box12112_31_gram1182_run0_eq

def box12112_31_gram1182 : Tree 12 := .close 3 0x836286528632
private theorem box12112_31_gram1182_checked : box12112_31_gram1182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1178_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1182_run (by decide +kernel)

def box12112_31_gram1178 : Tree 12 := .split 4 0x7563726376836532 2 8 (-108857933793625) box12112_31_gram1179 box12112_31_gram1182
private theorem box12112_31_gram1178_checked : box12112_31_gram1178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1172_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1178_run box12112_31_gram1178_left_eq box12112_31_gram1178_right_eq box12112_31_gram1179_checked box12112_31_gram1182_checked

def box12112_31_gram1172 : Tree 12 := .split 3 0xb16261322130 3 6 (80818572367608) box12112_31_gram1173 box12112_31_gram1178
private theorem box12112_31_gram1172_checked : box12112_31_gram1172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1171_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1172_run box12112_31_gram1172_left_eq box12112_31_gram1172_right_eq box12112_31_gram1173_checked box12112_31_gram1178_checked

private def box12112_31_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1171_right.bind (run row12112Orientation.signs 8 0x9271b160b06391626132513292712130))).map Grid.toRows)
private def box12112_31_gram1183_run0 : Option (Grid 12) := box12112_31_gram1183_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1183_run0_eq : (box12112_31_gram1171_right.bind (run row12112Orientation.signs 8 0x9271b160b06391626132513292712130)) = box12112_31_gram1183_run0 := by decide +kernel

private theorem box12112_31_gram1183_run : box12112_31_gram1171_right.bind (run row12112Orientation.signs 8 0x9271b160b06391626132513292712130) = box12112_31_gram1183_run0 :=
  box12112_31_gram1183_run0_eq

private def box12112_31_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1183_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram1183_left : Option (Grid 12) := box12112_31_gram1183_leftRows.map Grid.ofRows
private theorem box12112_31_gram1183_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1183_run0 0 0 3 6 (80818572367608) false = box12112_31_gram1183_left := by decide +kernel

private def box12112_31_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1183_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram1183_right : Option (Grid 12) := box12112_31_gram1183_rightRows.map Grid.ofRows
private theorem box12112_31_gram1183_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1183_run0 0 0 3 6 (80818572367608) true = box12112_31_gram1183_right := by decide +kernel

private def box12112_31_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1183_left.bind (run row12112Orientation.signs 5 0x7521b38772637683b863))).map Grid.toRows)
private def box12112_31_gram1184_run0 : Option (Grid 12) := box12112_31_gram1184_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1184_run0_eq : (box12112_31_gram1183_left.bind (run row12112Orientation.signs 5 0x7521b38772637683b863)) = box12112_31_gram1184_run0 := by decide +kernel

private theorem box12112_31_gram1184_run : box12112_31_gram1183_left.bind (run row12112Orientation.signs 5 0x7521b38772637683b863) = box12112_31_gram1184_run0 :=
  box12112_31_gram1184_run0_eq

private def box12112_31_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1184_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1184_left : Option (Grid 12) := box12112_31_gram1184_leftRows.map Grid.ofRows
private theorem box12112_31_gram1184_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1184_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1184_left := by decide +kernel

private def box12112_31_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1184_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1184_right : Option (Grid 12) := box12112_31_gram1184_rightRows.map Grid.ofRows
private theorem box12112_31_gram1184_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1184_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1184_right := by decide +kernel

private def box12112_31_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1184_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3727285b263752172857283))).map Grid.toRows)
private def box12112_31_gram1185_run0 : Option (Grid 12) := box12112_31_gram1185_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1185_run0_eq : (box12112_31_gram1184_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3727285b263752172857283)) = box12112_31_gram1185_run0 := by decide +kernel

private theorem box12112_31_gram1185_run : box12112_31_gram1184_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3727285b263752172857283) = box12112_31_gram1185_run0 :=
  box12112_31_gram1185_run0_eq

private def box12112_31_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1185_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1185_left : Option (Grid 12) := box12112_31_gram1185_leftRows.map Grid.ofRows
private theorem box12112_31_gram1185_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1185_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1185_left := by decide +kernel

private def box12112_31_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1185_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1185_right : Option (Grid 12) := box12112_31_gram1185_rightRows.map Grid.ofRows
private theorem box12112_31_gram1185_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1185_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1185_right := by decide +kernel

private def box12112_31_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1185_left.bind (run row12112Orientation.signs 32 0xb241b2634263b372b172b432432142304296b263b37240314321643042304210b263b37240314321b263439142514210728572839362916261325132603275212130))).map Grid.toRows)
private def box12112_31_gram1186_run0 : Option (Grid 12) := box12112_31_gram1186_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1186_run0_eq : (box12112_31_gram1185_left.bind (run row12112Orientation.signs 32 0xb241b2634263b372b172b432432142304296b263b37240314321643042304210b263b37240314321b263439142514210728572839362916261325132603275212130)) = box12112_31_gram1186_run0 := by decide +kernel

private def box12112_31_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1186_run0.bind (run row12112Orientation.signs 1 0xb241))).map Grid.toRows)
private def box12112_31_gram1186_run32 : Option (Grid 12) := box12112_31_gram1186_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1186_run32_eq : (box12112_31_gram1186_run0.bind (run row12112Orientation.signs 1 0xb241)) = box12112_31_gram1186_run32 := by decide +kernel

private theorem box12112_31_gram1186_run : box12112_31_gram1185_left.bind (run row12112Orientation.signs 33 0xb241b2634263b372b172b432432142304296b263b37240314321643042304210b263b37240314321b263439142514210728572839362916261325132603275212130) = box12112_31_gram1186_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb241b2634263b372b172b432432142304296b263b37240314321643042304210b263b37240314321b263439142514210728572839362916261325132603275212130 box12112_31_gram1186_run0_eq (box12112_31_gram1186_run32_eq)

def box12112_31_gram1186 : Tree 12 := .close 33 0xb241b2634263b372b172b432432142304296b263b37240314321643042304210b263b37240314321b263439142514210728572839362916261325132603275212130
private theorem box12112_31_gram1186_checked : box12112_31_gram1186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1185_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1186_run (by decide +kernel)

private def box12112_31_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1185_right.bind (run row12112Orientation.signs 32 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b37240314321b263b37243914251421072857283b263b3729362916261325132603275212130))).map Grid.toRows)
private def box12112_31_gram1187_run0 : Option (Grid 12) := box12112_31_gram1187_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1187_run0_eq : (box12112_31_gram1185_right.bind (run row12112Orientation.signs 32 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b37240314321b263b37243914251421072857283b263b3729362916261325132603275212130)) = box12112_31_gram1187_run0 := by decide +kernel

private def box12112_31_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1187_run0.bind (run row12112Orientation.signs 6 0xb1424261b241b42164304230))).map Grid.toRows)
private def box12112_31_gram1187_run32 : Option (Grid 12) := box12112_31_gram1187_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1187_run32_eq : (box12112_31_gram1187_run0.bind (run row12112Orientation.signs 6 0xb1424261b241b42164304230)) = box12112_31_gram1187_run32 := by decide +kernel

private theorem box12112_31_gram1187_run : box12112_31_gram1185_right.bind (run row12112Orientation.signs 38 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b37240314321b263b37243914251421072857283b263b3729362916261325132603275212130) = box12112_31_gram1187_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b37240314321b263b37243914251421072857283b263b3729362916261325132603275212130 box12112_31_gram1187_run0_eq (box12112_31_gram1187_run32_eq)

def box12112_31_gram1187 : Tree 12 := .close 38 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b37240314321b263b37243914251421072857283b263b3729362916261325132603275212130
private theorem box12112_31_gram1187_checked : box12112_31_gram1187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1185_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1187_run (by decide +kernel)

def box12112_31_gram1185 : Tree 12 := .split 11 0xb263b372b263b372b263b3727285b263752172857283 2 3 (85553881730021) box12112_31_gram1186 box12112_31_gram1187
private theorem box12112_31_gram1185_checked : box12112_31_gram1185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1184_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1185_run box12112_31_gram1185_left_eq box12112_31_gram1185_right_eq box12112_31_gram1186_checked box12112_31_gram1187_checked

private def box12112_31_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1184_right.bind (run row12112Orientation.signs 6 0xb263b387b863b3877285b863))).map Grid.toRows)
private def box12112_31_gram1188_run0 : Option (Grid 12) := box12112_31_gram1188_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1188_run0_eq : (box12112_31_gram1184_right.bind (run row12112Orientation.signs 6 0xb263b387b863b3877285b863)) = box12112_31_gram1188_run0 := by decide +kernel

private theorem box12112_31_gram1188_run : box12112_31_gram1184_right.bind (run row12112Orientation.signs 6 0xb263b387b863b3877285b863) = box12112_31_gram1188_run0 :=
  box12112_31_gram1188_run0_eq

private def box12112_31_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1188_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1188_left : Option (Grid 12) := box12112_31_gram1188_leftRows.map Grid.ofRows
private theorem box12112_31_gram1188_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1188_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1188_left := by decide +kernel

private def box12112_31_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1188_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1188_right : Option (Grid 12) := box12112_31_gram1188_rightRows.map Grid.ofRows
private theorem box12112_31_gram1188_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1188_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1188_right := by decide +kernel

private def box12112_31_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1188_left.bind (run row12112Orientation.signs 30 0xb142b43242b14351425151ba54969586b1a58673b563b2636582b372b17276326532713251324391a1947283b26372635382b3729362916261322130))).map Grid.toRows)
private def box12112_31_gram1189_run0 : Option (Grid 12) := box12112_31_gram1189_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1189_run0_eq : (box12112_31_gram1188_left.bind (run row12112Orientation.signs 30 0xb142b43242b14351425151ba54969586b1a58673b563b2636582b372b17276326532713251324391a1947283b26372635382b3729362916261322130)) = box12112_31_gram1189_run0 := by decide +kernel

private theorem box12112_31_gram1189_run : box12112_31_gram1188_left.bind (run row12112Orientation.signs 30 0xb142b43242b14351425151ba54969586b1a58673b563b2636582b372b17276326532713251324391a1947283b26372635382b3729362916261322130) = box12112_31_gram1189_run0 :=
  box12112_31_gram1189_run0_eq

def box12112_31_gram1189 : Tree 12 := .close 30 0xb142b43242b14351425151ba54969586b1a58673b563b2636582b372b17276326532713251324391a1947283b26372635382b3729362916261322130
private theorem box12112_31_gram1189_checked : box12112_31_gram1189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1188_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1189_run (by decide +kernel)

private def box12112_31_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1188_right.bind (run row12112Orientation.signs 32 0xb273b243b342b432426143214230b3876194b873b263b372b342426140314321643042306194b26342634063b37240314321643042304210b26340314321b3877285439142517521b86042107263b063936291626132513260322130))).map Grid.toRows)
private def box12112_31_gram1190_run0 : Option (Grid 12) := box12112_31_gram1190_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1190_run0_eq : (box12112_31_gram1188_right.bind (run row12112Orientation.signs 32 0xb273b243b342b432426143214230b3876194b873b263b372b342426140314321643042306194b26342634063b37240314321643042304210b26340314321b3877285439142517521b86042107263b063936291626132513260322130)) = box12112_31_gram1190_run0 := by decide +kernel

private def box12112_31_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1190_run0.bind (run row12112Orientation.signs 14 0xb273b243b342b432426143214230b3876194b873b263b372b3424261))).map Grid.toRows)
private def box12112_31_gram1190_run32 : Option (Grid 12) := box12112_31_gram1190_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1190_run32_eq : (box12112_31_gram1190_run0.bind (run row12112Orientation.signs 14 0xb273b243b342b432426143214230b3876194b873b263b372b3424261)) = box12112_31_gram1190_run32 := by decide +kernel

private theorem box12112_31_gram1190_run : box12112_31_gram1188_right.bind (run row12112Orientation.signs 46 0xb273b243b342b432426143214230b3876194b873b263b372b342426140314321643042306194b26342634063b37240314321643042304210b26340314321b3877285439142517521b86042107263b063936291626132513260322130) = box12112_31_gram1190_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb273b243b342b432426143214230b3876194b873b263b372b342426140314321643042306194b26342634063b37240314321643042304210b26340314321b3877285439142517521b86042107263b063936291626132513260322130 box12112_31_gram1190_run0_eq (box12112_31_gram1190_run32_eq)

def box12112_31_gram1190 : Tree 12 := .close 46 0xb273b243b342b432426143214230b3876194b873b263b372b342426140314321643042306194b26342634063b37240314321643042304210b26340314321b3877285439142517521b86042107263b063936291626132513260322130
private theorem box12112_31_gram1190_checked : box12112_31_gram1190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1188_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1190_run (by decide +kernel)

def box12112_31_gram1188 : Tree 12 := .split 6 0xb263b387b863b3877285b863 2 3 (85553881730021) box12112_31_gram1189 box12112_31_gram1190
private theorem box12112_31_gram1188_checked : box12112_31_gram1188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1184_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1188_run box12112_31_gram1188_left_eq box12112_31_gram1188_right_eq box12112_31_gram1189_checked box12112_31_gram1190_checked

def box12112_31_gram1184 : Tree 12 := .split 5 0x7521b38772637683b863 2 8 (-108857933793625) box12112_31_gram1185 box12112_31_gram1188
private theorem box12112_31_gram1184_checked : box12112_31_gram1184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1183_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1184_run box12112_31_gram1184_left_eq box12112_31_gram1184_right_eq box12112_31_gram1185_checked box12112_31_gram1188_checked

private def box12112_31_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1183_right.bind (run row12112Orientation.signs 16 0x4031421043914031752172857563726393624391927176837263936291626132))).map Grid.toRows)
private def box12112_31_gram1191_run0 : Option (Grid 12) := box12112_31_gram1191_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1191_run0_eq : (box12112_31_gram1183_right.bind (run row12112Orientation.signs 16 0x4031421043914031752172857563726393624391927176837263936291626132)) = box12112_31_gram1191_run0 := by decide +kernel

private theorem box12112_31_gram1191_run : box12112_31_gram1183_right.bind (run row12112Orientation.signs 16 0x4031421043914031752172857563726393624391927176837263936291626132) = box12112_31_gram1191_run0 :=
  box12112_31_gram1191_run0_eq

private def box12112_31_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1191_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1191_left : Option (Grid 12) := box12112_31_gram1191_leftRows.map Grid.ofRows
private theorem box12112_31_gram1191_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1191_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1191_left := by decide +kernel

private def box12112_31_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1191_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1191_right : Option (Grid 12) := box12112_31_gram1191_rightRows.map Grid.ofRows
private theorem box12112_31_gram1191_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1191_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1191_right := by decide +kernel

private def box12112_31_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1191_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_31_gram1192_run0 : Option (Grid 12) := box12112_31_gram1192_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1192_run0_eq : (box12112_31_gram1191_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_31_gram1192_run0 := by decide +kernel

private theorem box12112_31_gram1192_run : box12112_31_gram1191_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263) = box12112_31_gram1192_run0 :=
  box12112_31_gram1192_run0_eq

private def box12112_31_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1192_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1192_left : Option (Grid 12) := box12112_31_gram1192_leftRows.map Grid.ofRows
private theorem box12112_31_gram1192_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1192_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1192_left := by decide +kernel

private def box12112_31_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1192_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1192_right : Option (Grid 12) := box12112_31_gram1192_rightRows.map Grid.ofRows
private theorem box12112_31_gram1192_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1192_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1192_right := by decide +kernel

private def box12112_31_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1192_left.bind (run row12112Orientation.signs 32 0xb241426343b2b372b172b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b37240314321b263b372439142514210b2637263b37293626532513260322130))).map Grid.toRows)
private def box12112_31_gram1193_run0 : Option (Grid 12) := box12112_31_gram1193_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1193_run0_eq : (box12112_31_gram1192_left.bind (run row12112Orientation.signs 32 0xb241426343b2b372b172b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b37240314321b263b372439142514210b2637263b37293626532513260322130)) = box12112_31_gram1193_run0 := by decide +kernel

private def box12112_31_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1193_run0.bind (run row12112Orientation.signs 6 0xb241426343b2b372b172b432))).map Grid.toRows)
private def box12112_31_gram1193_run32 : Option (Grid 12) := box12112_31_gram1193_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1193_run32_eq : (box12112_31_gram1193_run0.bind (run row12112Orientation.signs 6 0xb241426343b2b372b172b432)) = box12112_31_gram1193_run32 := by decide +kernel

private theorem box12112_31_gram1193_run : box12112_31_gram1192_left.bind (run row12112Orientation.signs 38 0xb241426343b2b372b172b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b37240314321b263b372439142514210b2637263b37293626532513260322130) = box12112_31_gram1193_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb241426343b2b372b172b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b37240314321b263b372439142514210b2637263b37293626532513260322130 box12112_31_gram1193_run0_eq (box12112_31_gram1193_run32_eq)

def box12112_31_gram1193 : Tree 12 := .close 38 0xb241426343b2b372b172b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b37240314321b263b372439142514210b2637263b37293626532513260322130
private theorem box12112_31_gram1193_checked : box12112_31_gram1193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1192_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1193_run (by decide +kernel)

private def box12112_31_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1192_right.bind (run row12112Orientation.signs 32 0x619491749183817374b271b2b142b432b241b42174214321643042304296748340638453b372b172b4324031432164304230b263b37293624031432142107283b2634253b3728132613260322130))).map Grid.toRows)
private def box12112_31_gram1194_run0 : Option (Grid 12) := box12112_31_gram1194_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1194_run0_eq : (box12112_31_gram1192_right.bind (run row12112Orientation.signs 32 0x619491749183817374b271b2b142b432b241b42174214321643042304296748340638453b372b172b4324031432164304230b263b37293624031432142107283b2634253b3728132613260322130)) = box12112_31_gram1194_run0 := by decide +kernel

private def box12112_31_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1194_run0.bind (run row12112Orientation.signs 7 0x619491749183817374b271b2b142))).map Grid.toRows)
private def box12112_31_gram1194_run32 : Option (Grid 12) := box12112_31_gram1194_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1194_run32_eq : (box12112_31_gram1194_run0.bind (run row12112Orientation.signs 7 0x619491749183817374b271b2b142)) = box12112_31_gram1194_run32 := by decide +kernel

private theorem box12112_31_gram1194_run : box12112_31_gram1192_right.bind (run row12112Orientation.signs 39 0x619491749183817374b271b2b142b432b241b42174214321643042304296748340638453b372b172b4324031432164304230b263b37293624031432142107283b2634253b3728132613260322130) = box12112_31_gram1194_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619491749183817374b271b2b142b432b241b42174214321643042304296748340638453b372b172b4324031432164304230b263b37293624031432142107283b2634253b3728132613260322130 box12112_31_gram1194_run0_eq (box12112_31_gram1194_run32_eq)

def box12112_31_gram1194 : Tree 12 := .close 39 0x619491749183817374b271b2b142b432b241b42174214321643042304296748340638453b372b172b4324031432164304230b263b37293624031432142107283b2634253b3728132613260322130
private theorem box12112_31_gram1194_checked : box12112_31_gram1194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1192_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1194_run (by decide +kernel)

def box12112_31_gram1192 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b3727285b263 2 3 (85553881730021) box12112_31_gram1193 box12112_31_gram1194
private theorem box12112_31_gram1192_checked : box12112_31_gram1192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1191_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1192_run box12112_31_gram1192_left_eq box12112_31_gram1192_right_eq box12112_31_gram1193_checked box12112_31_gram1194_checked

private def box12112_31_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1191_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37272854285b263))).map Grid.toRows)
private def box12112_31_gram1195_run0 : Option (Grid 12) := box12112_31_gram1195_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1195_run0_eq : (box12112_31_gram1191_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37272854285b263)) = box12112_31_gram1195_run0 := by decide +kernel

private theorem box12112_31_gram1195_run : box12112_31_gram1191_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37272854285b263) = box12112_31_gram1195_run0 :=
  box12112_31_gram1195_run0_eq

private def box12112_31_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1195_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1195_left : Option (Grid 12) := box12112_31_gram1195_leftRows.map Grid.ofRows
private theorem box12112_31_gram1195_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1195_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1195_left := by decide +kernel

private def box12112_31_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1195_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1195_right : Option (Grid 12) := box12112_31_gram1195_rightRows.map Grid.ofRows
private theorem box12112_31_gram1195_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1195_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1195_right := by decide +kernel

private def box12112_31_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1195_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b194a194b963b563b453b54343b2a9826382b972b372b172936286526532b4327132926143214230421054baa2657283b563b26372635382b37291626532b4326132403143212130))).map Grid.toRows)
private def box12112_31_gram1196_run0 : Option (Grid 12) := box12112_31_gram1196_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1196_run0_eq : (box12112_31_gram1195_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b194a194b963b563b453b54343b2a9826382b972b372b172936286526532b4327132926143214230421054baa2657283b563b26372635382b37291626532b4326132403143212130)) = box12112_31_gram1196_run0 := by decide +kernel

private def box12112_31_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1196_run0.bind (run row12112Orientation.signs 6 0xb1a5a1b4b194a194b963b563))).map Grid.toRows)
private def box12112_31_gram1196_run32 : Option (Grid 12) := box12112_31_gram1196_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1196_run32_eq : (box12112_31_gram1196_run0.bind (run row12112Orientation.signs 6 0xb1a5a1b4b194a194b963b563)) = box12112_31_gram1196_run32 := by decide +kernel

private theorem box12112_31_gram1196_run : box12112_31_gram1195_left.bind (run row12112Orientation.signs 38 0xb1a5a1b4b194a194b963b563b453b54343b2a9826382b972b372b172936286526532b4327132926143214230421054baa2657283b563b26372635382b37291626532b4326132403143212130) = box12112_31_gram1196_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a5a1b4b194a194b963b563b453b54343b2a9826382b972b372b172936286526532b4327132926143214230421054baa2657283b563b26372635382b37291626532b4326132403143212130 box12112_31_gram1196_run0_eq (box12112_31_gram1196_run32_eq)

def box12112_31_gram1196 : Tree 12 := .close 38 0xb1a5a1b4b194a194b963b563b453b54343b2a9826382b972b372b172936286526532b4327132926143214230421054baa2657283b563b26372635382b37291626532b4326132403143212130
private theorem box12112_31_gram1196_checked : box12112_31_gram1196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1195_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1196_run (by decide +kernel)

private def box12112_31_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1195_right.bind (run row12112Orientation.signs 29 0xb142b4324261b241643042304263b172b4324031432142304296b2634063b37240314321643042304210b2637263b37261326032403143212130))).map Grid.toRows)
private def box12112_31_gram1197_run0 : Option (Grid 12) := box12112_31_gram1197_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1197_run0_eq : (box12112_31_gram1195_right.bind (run row12112Orientation.signs 29 0xb142b4324261b241643042304263b172b4324031432142304296b2634063b37240314321643042304210b2637263b37261326032403143212130)) = box12112_31_gram1197_run0 := by decide +kernel

private theorem box12112_31_gram1197_run : box12112_31_gram1195_right.bind (run row12112Orientation.signs 29 0xb142b4324261b241643042304263b172b4324031432142304296b2634063b37240314321643042304210b2637263b37261326032403143212130) = box12112_31_gram1197_run0 :=
  box12112_31_gram1197_run0_eq

def box12112_31_gram1197 : Tree 12 := .close 29 0xb142b4324261b241643042304263b172b4324031432142304296b2634063b37240314321643042304210b2637263b37261326032403143212130
private theorem box12112_31_gram1197_checked : box12112_31_gram1197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1195_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1197_run (by decide +kernel)

def box12112_31_gram1195 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37272854285b263 2 3 (85553881730021) box12112_31_gram1196 box12112_31_gram1197
private theorem box12112_31_gram1195_checked : box12112_31_gram1195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1191_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1195_run box12112_31_gram1195_left_eq box12112_31_gram1195_right_eq box12112_31_gram1196_checked box12112_31_gram1197_checked

def box12112_31_gram1191 : Tree 12 := .split 16 0x4031421043914031752172857563726393624391927176837263936291626132 2 8 (-108857933793625) box12112_31_gram1192 box12112_31_gram1195
private theorem box12112_31_gram1191_checked : box12112_31_gram1191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1183_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1191_run box12112_31_gram1191_left_eq box12112_31_gram1191_right_eq box12112_31_gram1192_checked box12112_31_gram1195_checked

def box12112_31_gram1183 : Tree 12 := .split 8 0x9271b160b06391626132513292712130 3 6 (80818572367608) box12112_31_gram1184 box12112_31_gram1191
private theorem box12112_31_gram1183_checked : box12112_31_gram1183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1171_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1183_run box12112_31_gram1183_left_eq box12112_31_gram1183_right_eq box12112_31_gram1184_checked box12112_31_gram1191_checked

def box12112_31_gram1171 : Tree 12 := .split 2 0x91727285 2 3 (77678484929731) box12112_31_gram1172 box12112_31_gram1183
private theorem box12112_31_gram1171_checked : box12112_31_gram1171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1170_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1171_run box12112_31_gram1171_left_eq box12112_31_gram1171_right_eq box12112_31_gram1172_checked box12112_31_gram1183_checked

private theorem box12112_31_gram1198_run : box12112_31_gram1170_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1170_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1170_right

private def box12112_31_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1170_right 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1198_left : Option (Grid 12) := box12112_31_gram1198_leftRows.map Grid.ofRows
private theorem box12112_31_gram1198_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1170_right 0 0 2 3 (77678484929731) false = box12112_31_gram1198_left := by decide +kernel

private def box12112_31_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1170_right 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1198_right : Option (Grid 12) := box12112_31_gram1198_rightRows.map Grid.ofRows
private theorem box12112_31_gram1198_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1170_right 0 0 2 3 (77678484929731) true = box12112_31_gram1198_right := by decide +kernel

private def box12112_31_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1198_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_31_gram1199_run0 : Option (Grid 12) := box12112_31_gram1199_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1199_run0_eq : (box12112_31_gram1198_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_31_gram1199_run0 := by decide +kernel

private theorem box12112_31_gram1199_run : box12112_31_gram1198_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_31_gram1199_run0 :=
  box12112_31_gram1199_run0_eq

def box12112_31_gram1199 : Tree 12 := .close 3 0x865286326532
private theorem box12112_31_gram1199_checked : box12112_31_gram1199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1198_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1199_run (by decide +kernel)

private def box12112_31_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1198_right.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_31_gram1200_run0 : Option (Grid 12) := box12112_31_gram1200_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1200_run0_eq : (box12112_31_gram1198_right.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_31_gram1200_run0 := by decide +kernel

private theorem box12112_31_gram1200_run : box12112_31_gram1198_right.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_31_gram1200_run0 :=
  box12112_31_gram1200_run0_eq

private def box12112_31_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1200_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram1200_left : Option (Grid 12) := box12112_31_gram1200_leftRows.map Grid.ofRows
private theorem box12112_31_gram1200_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1200_run0 0 0 3 6 (80818572367608) false = box12112_31_gram1200_left := by decide +kernel

private def box12112_31_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1200_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram1200_right : Option (Grid 12) := box12112_31_gram1200_rightRows.map Grid.ofRows
private theorem box12112_31_gram1200_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1200_run0 0 0 3 6 (80818572367608) true = box12112_31_gram1200_right := by decide +kernel

private def box12112_31_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1200_left.bind (run row12112Orientation.signs 5 0x72857563706376836032))).map Grid.toRows)
private def box12112_31_gram1201_run0 : Option (Grid 12) := box12112_31_gram1201_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1201_run0_eq : (box12112_31_gram1200_left.bind (run row12112Orientation.signs 5 0x72857563706376836032)) = box12112_31_gram1201_run0 := by decide +kernel

private theorem box12112_31_gram1201_run : box12112_31_gram1200_left.bind (run row12112Orientation.signs 5 0x72857563706376836032) = box12112_31_gram1201_run0 :=
  box12112_31_gram1201_run0_eq

private def box12112_31_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1201_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram1201_left : Option (Grid 12) := box12112_31_gram1201_leftRows.map Grid.ofRows
private theorem box12112_31_gram1201_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1201_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram1201_left := by decide +kernel

private def box12112_31_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1201_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram1201_right : Option (Grid 12) := box12112_31_gram1201_rightRows.map Grid.ofRows
private theorem box12112_31_gram1201_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1201_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram1201_right := by decide +kernel

private def box12112_31_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1201_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563658253825182b372b17291628632653281327132613251322130a9865386928632868673b26372636382b37281728652a6327632653271327283b263658253827280))).map Grid.toRows)
private def box12112_31_gram1202_run0 : Option (Grid 12) := box12112_31_gram1202_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1202_run0_eq : (box12112_31_gram1201_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563658253825182b372b17291628632653281327132613251322130a9865386928632868673b26372636382b37281728652a6327632653271327283b263658253827280)) = box12112_31_gram1202_run0 := by decide +kernel

private def box12112_31_gram1202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1202_run0.bind (run row12112Orientation.signs 4 0xb1a5a194b5636582))).map Grid.toRows)
private def box12112_31_gram1202_run32 : Option (Grid 12) := box12112_31_gram1202_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1202_run32_eq : (box12112_31_gram1202_run0.bind (run row12112Orientation.signs 4 0xb1a5a194b5636582)) = box12112_31_gram1202_run32 := by decide +kernel

private theorem box12112_31_gram1202_run : box12112_31_gram1201_left.bind (run row12112Orientation.signs 36 0xb1a5a194b563658253825182b372b17291628632653281327132613251322130a9865386928632868673b26372636382b37281728652a6327632653271327283b263658253827280) = box12112_31_gram1202_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a194b563658253825182b372b17291628632653281327132613251322130a9865386928632868673b26372636382b37281728652a6327632653271327283b263658253827280 box12112_31_gram1202_run0_eq (box12112_31_gram1202_run32_eq)

def box12112_31_gram1202 : Tree 12 := .close 36 0xb1a5a194b563658253825182b372b17291628632653281327132613251322130a9865386928632868673b26372636382b37281728652a6327632653271327283b263658253827280
private theorem box12112_31_gram1202_checked : box12112_31_gram1202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1201_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1202_run (by decide +kernel)

private def box12112_31_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1201_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_31_gram1203_run0 : Option (Grid 12) := box12112_31_gram1203_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1203_run0_eq : (box12112_31_gram1201_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_31_gram1203_run0 := by decide +kernel

private theorem box12112_31_gram1203_run : box12112_31_gram1201_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_31_gram1203_run0 :=
  box12112_31_gram1203_run0_eq

def box12112_31_gram1203 : Tree 12 := .close 2 0x86328620
private theorem box12112_31_gram1203_checked : box12112_31_gram1203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1201_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1203_run (by decide +kernel)

def box12112_31_gram1201 : Tree 12 := .split 5 0x72857563706376836032 2 8 (-86448839603444) box12112_31_gram1202 box12112_31_gram1203
private theorem box12112_31_gram1201_checked : box12112_31_gram1201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1200_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1201_run box12112_31_gram1201_left_eq box12112_31_gram1201_right_eq box12112_31_gram1202_checked box12112_31_gram1203_checked

private def box12112_31_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1200_right.bind (run row12112Orientation.signs 6 0x321021838162865286326132))).map Grid.toRows)
private def box12112_31_gram1204_run0 : Option (Grid 12) := box12112_31_gram1204_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1204_run0_eq : (box12112_31_gram1200_right.bind (run row12112Orientation.signs 6 0x321021838162865286326132)) = box12112_31_gram1204_run0 := by decide +kernel

private theorem box12112_31_gram1204_run : box12112_31_gram1200_right.bind (run row12112Orientation.signs 6 0x321021838162865286326132) = box12112_31_gram1204_run0 :=
  box12112_31_gram1204_run0_eq

def box12112_31_gram1204 : Tree 12 := .close 6 0x321021838162865286326132
private theorem box12112_31_gram1204_checked : box12112_31_gram1204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1200_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1204_run (by decide +kernel)

def box12112_31_gram1200 : Tree 12 := .split 3 0xb16261322130 3 6 (80818572367608) box12112_31_gram1201 box12112_31_gram1204
private theorem box12112_31_gram1200_checked : box12112_31_gram1200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1198_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1200_run box12112_31_gram1200_left_eq box12112_31_gram1200_right_eq box12112_31_gram1201_checked box12112_31_gram1204_checked

def box12112_31_gram1198 : Tree 12 := .split 0 0x0 2 3 (77678484929731) box12112_31_gram1199 box12112_31_gram1200
private theorem box12112_31_gram1198_checked : box12112_31_gram1198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1170_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1198_run box12112_31_gram1198_left_eq box12112_31_gram1198_right_eq box12112_31_gram1199_checked box12112_31_gram1200_checked

def box12112_31_gram1170 : Tree 12 := .split 7 0x7563726351207683506365326032 2 8 (-97653386698534) box12112_31_gram1171 box12112_31_gram1198
theorem box12112_31_gram1170_checked : box12112_31_gram1170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1169_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1170_run box12112_31_gram1170_left_eq box12112_31_gram1170_right_eq box12112_31_gram1171_checked box12112_31_gram1198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
