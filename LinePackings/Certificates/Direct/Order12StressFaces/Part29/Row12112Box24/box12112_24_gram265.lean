module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_24_gram265_run : box12112_24_gram225_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram225_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram225_right

private def box12112_24_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram225_right 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram265_left : Option (Grid 12) := box12112_24_gram265_leftRows.map Grid.ofRows
private theorem box12112_24_gram265_left_eq : splitChild? row12112Orientation.signs box12112_24_gram225_right 0 0 2 3 (39387517609917) false = box12112_24_gram265_left := by decide +kernel

private def box12112_24_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram225_right 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram265_right : Option (Grid 12) := box12112_24_gram265_rightRows.map Grid.ofRows
private theorem box12112_24_gram265_right_eq : splitChild? row12112Orientation.signs box12112_24_gram225_right 0 0 2 3 (39387517609917) true = box12112_24_gram265_right := by decide +kernel

private def box12112_24_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram265_left.bind (run row12112Orientation.signs 16 0x76b3b263b372b263b372b263b372b276b1657683816386327283865265322130))).map Grid.toRows)
private def box12112_24_gram266_run0 : Option (Grid 12) := box12112_24_gram266_run0Rows.map Grid.ofRows
private theorem box12112_24_gram266_run0_eq : (box12112_24_gram265_left.bind (run row12112Orientation.signs 16 0x76b3b263b372b263b372b263b372b276b1657683816386327283865265322130)) = box12112_24_gram266_run0 := by decide +kernel

private theorem box12112_24_gram266_run : box12112_24_gram265_left.bind (run row12112Orientation.signs 16 0x76b3b263b372b263b372b263b372b276b1657683816386327283865265322130) = box12112_24_gram266_run0 :=
  box12112_24_gram266_run0_eq

private def box12112_24_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram266_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram266_left : Option (Grid 12) := box12112_24_gram266_leftRows.map Grid.ofRows
private theorem box12112_24_gram266_left_eq : splitChild? row12112Orientation.signs box12112_24_gram266_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram266_left := by decide +kernel

private def box12112_24_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram266_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram266_right : Option (Grid 12) := box12112_24_gram266_rightRows.map Grid.ofRows
private theorem box12112_24_gram266_right_eq : splitChild? row12112Orientation.signs box12112_24_gram266_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram266_right := by decide +kernel

private theorem box12112_24_gram267_run : box12112_24_gram266_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram266_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram266_left

private def box12112_24_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram266_left 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram267_left : Option (Grid 12) := box12112_24_gram267_leftRows.map Grid.ofRows
private theorem box12112_24_gram267_left_eq : splitChild? row12112Orientation.signs box12112_24_gram266_left 0 0 2 8 (-128860601135486) false = box12112_24_gram267_left := by decide +kernel

private def box12112_24_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram266_left 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram267_right : Option (Grid 12) := box12112_24_gram267_rightRows.map Grid.ofRows
private theorem box12112_24_gram267_right_eq : splitChild? row12112Orientation.signs box12112_24_gram266_left 0 0 2 8 (-128860601135486) true = box12112_24_gram267_right := by decide +kernel

private def box12112_24_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram267_left.bind (run row12112Orientation.signs 9 0xa8b5b873b263b372b832b532a28572835382))).map Grid.toRows)
private def box12112_24_gram268_run0 : Option (Grid 12) := box12112_24_gram268_run0Rows.map Grid.ofRows
private theorem box12112_24_gram268_run0_eq : (box12112_24_gram267_left.bind (run row12112Orientation.signs 9 0xa8b5b873b263b372b832b532a28572835382)) = box12112_24_gram268_run0 := by decide +kernel

private theorem box12112_24_gram268_run : box12112_24_gram267_left.bind (run row12112Orientation.signs 9 0xa8b5b873b263b372b832b532a28572835382) = box12112_24_gram268_run0 :=
  box12112_24_gram268_run0_eq

private def box12112_24_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram268_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram268_left : Option (Grid 12) := box12112_24_gram268_leftRows.map Grid.ofRows
private theorem box12112_24_gram268_left_eq : splitChild? row12112Orientation.signs box12112_24_gram268_run0 0 0 2 3 (32987839547187) false = box12112_24_gram268_left := by decide +kernel

private def box12112_24_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram268_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram268_right : Option (Grid 12) := box12112_24_gram268_rightRows.map Grid.ofRows
private theorem box12112_24_gram268_right_eq : splitChild? row12112Orientation.signs box12112_24_gram268_run0 0 0 2 3 (32987839547187) true = box12112_24_gram268_right := by decide +kernel

private def box12112_24_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram268_left.bind (run row12112Orientation.signs 11 0x51baa1b8a187a8b5a7b5b5327532b132813251322130))).map Grid.toRows)
private def box12112_24_gram269_run0 : Option (Grid 12) := box12112_24_gram269_run0Rows.map Grid.ofRows
private theorem box12112_24_gram269_run0_eq : (box12112_24_gram268_left.bind (run row12112Orientation.signs 11 0x51baa1b8a187a8b5a7b5b5327532b132813251322130)) = box12112_24_gram269_run0 := by decide +kernel

private theorem box12112_24_gram269_run : box12112_24_gram268_left.bind (run row12112Orientation.signs 11 0x51baa1b8a187a8b5a7b5b5327532b132813251322130) = box12112_24_gram269_run0 :=
  box12112_24_gram269_run0_eq

def box12112_24_gram269 : Tree 12 := .close 11 0x51baa1b8a187a8b5a7b5b5327532b132813251322130
private theorem box12112_24_gram269_checked : box12112_24_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram269_run (by decide +kernel)

private def box12112_24_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram268_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130))).map Grid.toRows)
private def box12112_24_gram270_run0 : Option (Grid 12) := box12112_24_gram270_run0Rows.map Grid.ofRows
private theorem box12112_24_gram270_run0_eq : (box12112_24_gram268_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130)) = box12112_24_gram270_run0 := by decide +kernel

private theorem box12112_24_gram270_run : box12112_24_gram268_right.bind (run row12112Orientation.signs 7 0xb1a5a182b532b132813251322130) = box12112_24_gram270_run0 :=
  box12112_24_gram270_run0_eq

def box12112_24_gram270 : Tree 12 := .close 7 0xb1a5a182b532b132813251322130
private theorem box12112_24_gram270_checked : box12112_24_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram270_run (by decide +kernel)

def box12112_24_gram268 : Tree 12 := .split 9 0xa8b5b873b263b372b832b532a28572835382 2 3 (32987839547187) box12112_24_gram269 box12112_24_gram270
private theorem box12112_24_gram268_checked : box12112_24_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram268_run box12112_24_gram268_left_eq box12112_24_gram268_right_eq box12112_24_gram269_checked box12112_24_gram270_checked

private def box12112_24_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram267_right.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b83275326532b1325132b38753867283b873b83286328132))).map Grid.toRows)
private def box12112_24_gram271_run0 : Option (Grid 12) := box12112_24_gram271_run0Rows.map Grid.ofRows
private theorem box12112_24_gram271_run0_eq : (box12112_24_gram267_right.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b83275326532b1325132b38753867283b873b83286328132)) = box12112_24_gram271_run0 := by decide +kernel

private theorem box12112_24_gram271_run : box12112_24_gram267_right.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b83275326532b1325132b38753867283b873b83286328132) = box12112_24_gram271_run0 :=
  box12112_24_gram271_run0_eq

def box12112_24_gram271 : Tree 12 := .close 20 0x51baa1b8a187a8b5a7b5b873b5635163b83275326532b1325132b38753867283b873b83286328132
private theorem box12112_24_gram271_checked : box12112_24_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram271_run (by decide +kernel)

def box12112_24_gram267 : Tree 12 := .split 0 0x0 2 8 (-128860601135486) box12112_24_gram268 box12112_24_gram271
private theorem box12112_24_gram267_checked : box12112_24_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram267_run box12112_24_gram267_left_eq box12112_24_gram267_right_eq box12112_24_gram268_checked box12112_24_gram271_checked

private def box12112_24_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram266_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b56381635163b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b372b8326532538676b38673b2637263b37276b3b26372635163b37286326132))).map Grid.toRows)
private def box12112_24_gram272_run0 : Option (Grid 12) := box12112_24_gram272_run0Rows.map Grid.ofRows
private theorem box12112_24_gram272_run0_eq : (box12112_24_gram266_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b56381635163b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b372b8326532538676b38673b2637263b37276b3b26372635163b37286326132)) = box12112_24_gram272_run0 := by decide +kernel

private def box12112_24_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram272_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873))).map Grid.toRows)
private def box12112_24_gram272_run32 : Option (Grid 12) := box12112_24_gram272_run32Rows.map Grid.ofRows
private theorem box12112_24_gram272_run32_eq : (box12112_24_gram272_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873)) = box12112_24_gram272_run32 := by decide +kernel

private theorem box12112_24_gram272_run : box12112_24_gram266_right.bind (run row12112Orientation.signs 36 0x51baa1b8b1a5b873b56381635163b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b372b8326532538676b38673b2637263b37276b3b26372635163b37286326132) = box12112_24_gram272_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8b1a5b873b56381635163b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b372b8326532538676b38673b2637263b37276b3b26372635163b37286326132 box12112_24_gram272_run0_eq (box12112_24_gram272_run32_eq)

def box12112_24_gram272 : Tree 12 := .close 36 0x51baa1b8b1a5b873b56381635163b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b372b8326532538676b38673b2637263b37276b3b26372635163b37286326132
private theorem box12112_24_gram272_checked : box12112_24_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram272_run (by decide +kernel)

def box12112_24_gram266 : Tree 12 := .split 16 0x76b3b263b372b263b372b263b372b276b1657683816386327283865265322130 3 6 (-16201502563272) box12112_24_gram267 box12112_24_gram272
private theorem box12112_24_gram266_checked : box12112_24_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram266_run box12112_24_gram266_left_eq box12112_24_gram266_right_eq box12112_24_gram267_checked box12112_24_gram272_checked

private def box12112_24_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram265_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_24_gram273_run0 : Option (Grid 12) := box12112_24_gram273_run0Rows.map Grid.ofRows
private theorem box12112_24_gram273_run0_eq : (box12112_24_gram265_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram273_run0 := by decide +kernel

private theorem box12112_24_gram273_run : box12112_24_gram265_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram273_run0 :=
  box12112_24_gram273_run0_eq

private def box12112_24_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram273_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram273_left : Option (Grid 12) := box12112_24_gram273_leftRows.map Grid.ofRows
private theorem box12112_24_gram273_left_eq : splitChild? row12112Orientation.signs box12112_24_gram273_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram273_left := by decide +kernel

private def box12112_24_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram273_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram273_right : Option (Grid 12) := box12112_24_gram273_rightRows.map Grid.ofRows
private theorem box12112_24_gram273_right_eq : splitChild? row12112Orientation.signs box12112_24_gram273_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram273_right := by decide +kernel

private def box12112_24_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram273_left.bind (run row12112Orientation.signs 6 0x86737632b165728372636032))).map Grid.toRows)
private def box12112_24_gram274_run0 : Option (Grid 12) := box12112_24_gram274_run0Rows.map Grid.ofRows
private theorem box12112_24_gram274_run0_eq : (box12112_24_gram273_left.bind (run row12112Orientation.signs 6 0x86737632b165728372636032)) = box12112_24_gram274_run0 := by decide +kernel

private theorem box12112_24_gram274_run : box12112_24_gram273_left.bind (run row12112Orientation.signs 6 0x86737632b165728372636032) = box12112_24_gram274_run0 :=
  box12112_24_gram274_run0_eq

private def box12112_24_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram274_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram274_left : Option (Grid 12) := box12112_24_gram274_leftRows.map Grid.ofRows
private theorem box12112_24_gram274_left_eq : splitChild? row12112Orientation.signs box12112_24_gram274_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram274_left := by decide +kernel

private def box12112_24_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram274_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram274_right : Option (Grid 12) := box12112_24_gram274_rightRows.map Grid.ofRows
private theorem box12112_24_gram274_right_eq : splitChild? row12112Orientation.signs box12112_24_gram274_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram274_right := by decide +kernel

private def box12112_24_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram274_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b26371329286b3767683728353828632))).map Grid.toRows)
private def box12112_24_gram275_run0 : Option (Grid 12) := box12112_24_gram275_run0Rows.map Grid.ofRows
private theorem box12112_24_gram275_run0_eq : (box12112_24_gram274_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b26371329286b3767683728353828632)) = box12112_24_gram275_run0 := by decide +kernel

private theorem box12112_24_gram275_run : box12112_24_gram274_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b26371329286b3767683728353828632) = box12112_24_gram275_run0 :=
  box12112_24_gram275_run0_eq

private def box12112_24_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram275_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram275_left : Option (Grid 12) := box12112_24_gram275_leftRows.map Grid.ofRows
private theorem box12112_24_gram275_left_eq : splitChild? row12112Orientation.signs box12112_24_gram275_run0 0 0 2 3 (45787195672647) false = box12112_24_gram275_left := by decide +kernel

private def box12112_24_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram275_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram275_right : Option (Grid 12) := box12112_24_gram275_rightRows.map Grid.ofRows
private theorem box12112_24_gram275_right_eq : splitChild? row12112Orientation.signs box12112_24_gram275_run0 0 0 2 3 (45787195672647) true = box12112_24_gram275_right := by decide +kernel

private def box12112_24_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram275_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram276_run0 : Option (Grid 12) := box12112_24_gram276_run0Rows.map Grid.ofRows
private theorem box12112_24_gram276_run0_eq : (box12112_24_gram275_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130)) = box12112_24_gram276_run0 := by decide +kernel

private theorem box12112_24_gram276_run : box12112_24_gram275_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130) = box12112_24_gram276_run0 :=
  box12112_24_gram276_run0_eq

def box12112_24_gram276 : Tree 12 := .close 12 0xb1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_24_gram276_checked : box12112_24_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram276_run (by decide +kernel)

private def box12112_24_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram275_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram277_run0 : Option (Grid 12) := box12112_24_gram277_run0Rows.map Grid.ofRows
private theorem box12112_24_gram277_run0_eq : (box12112_24_gram275_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_24_gram277_run0 := by decide +kernel

private theorem box12112_24_gram277_run : box12112_24_gram275_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_24_gram277_run0 :=
  box12112_24_gram277_run0_eq

def box12112_24_gram277 : Tree 12 := .close 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_24_gram277_checked : box12112_24_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram277_run (by decide +kernel)

def box12112_24_gram275 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b26371329286b3767683728353828632 2 3 (45787195672647) box12112_24_gram276 box12112_24_gram277
private theorem box12112_24_gram275_checked : box12112_24_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram275_run box12112_24_gram275_left_eq box12112_24_gram275_right_eq box12112_24_gram276_checked box12112_24_gram277_checked

private def box12112_24_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram274_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa0b8b1a5b563b372a152b832b132b032a285b263b372a8b5b873b563b263b372b863b263b063b372b263b372a052653251325032b276768372838063506353828632))).map Grid.toRows)
private def box12112_24_gram278_run0 : Option (Grid 12) := box12112_24_gram278_run0Rows.map Grid.ofRows
private theorem box12112_24_gram278_run0_eq : (box12112_24_gram274_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa0b8b1a5b563b372a152b832b132b032a285b263b372a8b5b873b563b263b372b863b263b063b372b263b372a052653251325032b276768372838063506353828632)) = box12112_24_gram278_run0 := by decide +kernel

private def box12112_24_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram278_run0.bind (run row12112Orientation.signs 7 0xb1a2a152a2b1a251a15051baa0b8))).map Grid.toRows)
private def box12112_24_gram278_run32 : Option (Grid 12) := box12112_24_gram278_run32Rows.map Grid.ofRows
private theorem box12112_24_gram278_run32_eq : (box12112_24_gram278_run0.bind (run row12112Orientation.signs 7 0xb1a2a152a2b1a251a15051baa0b8)) = box12112_24_gram278_run32 := by decide +kernel

private theorem box12112_24_gram278_run : box12112_24_gram274_right.bind (run row12112Orientation.signs 39 0xb1a2a152a2b1a251a15051baa0b8b1a5b563b372a152b832b132b032a285b263b372a8b5b873b563b263b372b863b263b063b372b263b372a052653251325032b276768372838063506353828632) = box12112_24_gram278_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a2a152a2b1a251a15051baa0b8b1a5b563b372a152b832b132b032a285b263b372a8b5b873b563b263b372b863b263b063b372b263b372a052653251325032b276768372838063506353828632 box12112_24_gram278_run0_eq (box12112_24_gram278_run32_eq)

def box12112_24_gram278 : Tree 12 := .close 39 0xb1a2a152a2b1a251a15051baa0b8b1a5b563b372a152b832b132b032a285b263b372a8b5b873b563b263b372b863b263b063b372b263b372a052653251325032b276768372838063506353828632
private theorem box12112_24_gram278_checked : box12112_24_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram278_run (by decide +kernel)

def box12112_24_gram274 : Tree 12 := .split 6 0x86737632b165728372636032 2 8 (-128860601135486) box12112_24_gram275 box12112_24_gram278
private theorem box12112_24_gram274_checked : box12112_24_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram274_run box12112_24_gram274_left_eq box12112_24_gram274_right_eq box12112_24_gram275_checked box12112_24_gram278_checked

private def box12112_24_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram273_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376763272837263b165768386526532))).map Grid.toRows)
private def box12112_24_gram279_run0 : Option (Grid 12) := box12112_24_gram279_run0Rows.map Grid.ofRows
private theorem box12112_24_gram279_run0_eq : (box12112_24_gram273_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376763272837263b165768386526532)) = box12112_24_gram279_run0 := by decide +kernel

private theorem box12112_24_gram279_run : box12112_24_gram273_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376763272837263b165768386526532) = box12112_24_gram279_run0 :=
  box12112_24_gram279_run0_eq

private def box12112_24_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram279_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram279_left : Option (Grid 12) := box12112_24_gram279_leftRows.map Grid.ofRows
private theorem box12112_24_gram279_left_eq : splitChild? row12112Orientation.signs box12112_24_gram279_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram279_left := by decide +kernel

private def box12112_24_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram279_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram279_right : Option (Grid 12) := box12112_24_gram279_rightRows.map Grid.ofRows
private theorem box12112_24_gram279_right_eq : splitChild? row12112Orientation.signs box12112_24_gram279_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram279_right := by decide +kernel

private def box12112_24_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram279_left.bind (run row12112Orientation.signs 16 0xa285b263b372a8b5b873b563b263b372b263b372653271329286728353828632))).map Grid.toRows)
private def box12112_24_gram280_run0 : Option (Grid 12) := box12112_24_gram280_run0Rows.map Grid.ofRows
private theorem box12112_24_gram280_run0_eq : (box12112_24_gram279_left.bind (run row12112Orientation.signs 16 0xa285b263b372a8b5b873b563b263b372b263b372653271329286728353828632)) = box12112_24_gram280_run0 := by decide +kernel

private theorem box12112_24_gram280_run : box12112_24_gram279_left.bind (run row12112Orientation.signs 16 0xa285b263b372a8b5b873b563b263b372b263b372653271329286728353828632) = box12112_24_gram280_run0 :=
  box12112_24_gram280_run0_eq

private def box12112_24_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram280_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram280_left : Option (Grid 12) := box12112_24_gram280_leftRows.map Grid.ofRows
private theorem box12112_24_gram280_left_eq : splitChild? row12112Orientation.signs box12112_24_gram280_run0 0 0 2 3 (45787195672647) false = box12112_24_gram280_left := by decide +kernel

private def box12112_24_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram280_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram280_right : Option (Grid 12) := box12112_24_gram280_rightRows.map Grid.ofRows
private theorem box12112_24_gram280_right_eq : splitChild? row12112Orientation.signs box12112_24_gram280_run0 0 0 2 3 (45787195672647) true = box12112_24_gram280_right := by decide +kernel

private def box12112_24_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram280_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram281_run0 : Option (Grid 12) := box12112_24_gram281_run0Rows.map Grid.ofRows
private theorem box12112_24_gram281_run0_eq : (box12112_24_gram280_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130)) = box12112_24_gram281_run0 := by decide +kernel

private theorem box12112_24_gram281_run : box12112_24_gram280_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130) = box12112_24_gram281_run0 :=
  box12112_24_gram281_run0_eq

def box12112_24_gram281 : Tree 12 := .close 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130
private theorem box12112_24_gram281_checked : box12112_24_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram281_run (by decide +kernel)

private def box12112_24_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram280_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram282_run0 : Option (Grid 12) := box12112_24_gram282_run0Rows.map Grid.ofRows
private theorem box12112_24_gram282_run0_eq : (box12112_24_gram280_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_24_gram282_run0 := by decide +kernel

private theorem box12112_24_gram282_run : box12112_24_gram280_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_24_gram282_run0 :=
  box12112_24_gram282_run0_eq

def box12112_24_gram282 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_24_gram282_checked : box12112_24_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram280_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram282_run (by decide +kernel)

def box12112_24_gram280 : Tree 12 := .split 16 0xa285b263b372a8b5b873b563b263b372b263b372653271329286728353828632 2 3 (45787195672647) box12112_24_gram281 box12112_24_gram282
private theorem box12112_24_gram280_checked : box12112_24_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram280_run box12112_24_gram280_left_eq box12112_24_gram280_right_eq box12112_24_gram281_checked box12112_24_gram282_checked

private def box12112_24_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram279_right.bind (run row12112Orientation.signs 18 0x51bab1a5a152b1325132a2b8a8b5b873b863b563b263b37265327283b2635382b3728632))).map Grid.toRows)
private def box12112_24_gram283_run0 : Option (Grid 12) := box12112_24_gram283_run0Rows.map Grid.ofRows
private theorem box12112_24_gram283_run0_eq : (box12112_24_gram279_right.bind (run row12112Orientation.signs 18 0x51bab1a5a152b1325132a2b8a8b5b873b863b563b263b37265327283b2635382b3728632)) = box12112_24_gram283_run0 := by decide +kernel

private theorem box12112_24_gram283_run : box12112_24_gram279_right.bind (run row12112Orientation.signs 18 0x51bab1a5a152b1325132a2b8a8b5b873b863b563b263b37265327283b2635382b3728632) = box12112_24_gram283_run0 :=
  box12112_24_gram283_run0_eq

def box12112_24_gram283 : Tree 12 := .close 18 0x51bab1a5a152b1325132a2b8a8b5b873b863b563b263b37265327283b2635382b3728632
private theorem box12112_24_gram283_checked : box12112_24_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram283_run (by decide +kernel)

def box12112_24_gram279 : Tree 12 := .split 13 0xb263b372b263b372b263b376763272837263b165768386526532 2 8 (-128860601135486) box12112_24_gram280 box12112_24_gram283
private theorem box12112_24_gram279_checked : box12112_24_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram279_run box12112_24_gram279_left_eq box12112_24_gram279_right_eq box12112_24_gram280_checked box12112_24_gram283_checked

def box12112_24_gram273 : Tree 12 := .split 1 0x2130 3 6 (-16201502563272) box12112_24_gram274 box12112_24_gram279
private theorem box12112_24_gram273_checked : box12112_24_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram273_run box12112_24_gram273_left_eq box12112_24_gram273_right_eq box12112_24_gram274_checked box12112_24_gram279_checked

def box12112_24_gram265 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram266 box12112_24_gram273
theorem box12112_24_gram265_checked : box12112_24_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram265_run box12112_24_gram265_left_eq box12112_24_gram265_right_eq box12112_24_gram266_checked box12112_24_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
