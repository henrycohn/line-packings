module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram94_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_5_gram95_run0 : Option (Grid 11) := box36647_5_gram95_run0Rows.map Grid.ofRows
private theorem box36647_5_gram95_run0_eq : (box36647_5_gram94_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_5_gram95_run0 := by decide +kernel

private theorem box36647_5_gram95_run : box36647_5_gram94_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_5_gram95_run0 :=
  box36647_5_gram95_run0_eq

private def box36647_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram95_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
private def box36647_5_gram95_left : Option (Grid 11) := box36647_5_gram95_leftRows.map Grid.ofRows
private theorem box36647_5_gram95_left_eq : splitChild? row36647Orientation.signs box36647_5_gram95_run0 0 0 4 5 (18046266511059) false = box36647_5_gram95_left := by decide +kernel

private def box36647_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram95_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
private def box36647_5_gram95_right : Option (Grid 11) := box36647_5_gram95_rightRows.map Grid.ofRows
private theorem box36647_5_gram95_right_eq : splitChild? row36647Orientation.signs box36647_5_gram95_run0 0 0 4 5 (18046266511059) true = box36647_5_gram95_right := by decide +kernel

private def box36647_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram95_left.bind (run row36647Orientation.signs 5 0x615221a661949154a451))).map Grid.toRows)
private def box36647_5_gram96_run0 : Option (Grid 11) := box36647_5_gram96_run0Rows.map Grid.ofRows
private theorem box36647_5_gram96_run0_eq : (box36647_5_gram95_left.bind (run row36647Orientation.signs 5 0x615221a661949154a451)) = box36647_5_gram96_run0 := by decide +kernel

private theorem box36647_5_gram96_run : box36647_5_gram95_left.bind (run row36647Orientation.signs 5 0x615221a661949154a451) = box36647_5_gram96_run0 :=
  box36647_5_gram96_run0_eq

private def box36647_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram96_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram96_left : Option (Grid 11) := box36647_5_gram96_leftRows.map Grid.ofRows
private theorem box36647_5_gram96_left_eq : splitChild? row36647Orientation.signs box36647_5_gram96_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram96_left := by decide +kernel

private def box36647_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram96_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram96_right : Option (Grid 11) := box36647_5_gram96_rightRows.map Grid.ofRows
private theorem box36647_5_gram96_right_eq : splitChild? row36647Orientation.signs box36647_5_gram96_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram96_right := by decide +kernel

private def box36647_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram96_left.bind (run row36647Orientation.signs 7 0x21a66194915485a642a686949564))).map Grid.toRows)
private def box36647_5_gram97_run0 : Option (Grid 11) := box36647_5_gram97_run0Rows.map Grid.ofRows
private theorem box36647_5_gram97_run0_eq : (box36647_5_gram96_left.bind (run row36647Orientation.signs 7 0x21a66194915485a642a686949564)) = box36647_5_gram97_run0 := by decide +kernel

private theorem box36647_5_gram97_run : box36647_5_gram96_left.bind (run row36647Orientation.signs 7 0x21a66194915485a642a686949564) = box36647_5_gram97_run0 :=
  box36647_5_gram97_run0_eq

private def box36647_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram97_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram97_left : Option (Grid 11) := box36647_5_gram97_leftRows.map Grid.ofRows
private theorem box36647_5_gram97_left_eq : splitChild? row36647Orientation.signs box36647_5_gram97_run0 0 0 5 6 (120189499548353) false = box36647_5_gram97_left := by decide +kernel

private def box36647_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram97_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram97_right : Option (Grid 11) := box36647_5_gram97_rightRows.map Grid.ofRows
private theorem box36647_5_gram97_right_eq : splitChild? row36647Orientation.signs box36647_5_gram97_run0 0 0 5 6 (120189499548353) true = box36647_5_gram97_right := by decide +kernel

private def box36647_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram97_left.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a885a642a686a5a465a265956485646152))).map Grid.toRows)
private def box36647_5_gram98_run0 : Option (Grid 11) := box36647_5_gram98_run0Rows.map Grid.ofRows
private theorem box36647_5_gram98_run0_eq : (box36647_5_gram97_left.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a885a642a686a5a465a265956485646152)) = box36647_5_gram98_run0 := by decide +kernel

private def box36647_5_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram98_run0.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a8))).map Grid.toRows)
private def box36647_5_gram98_run8 : Option (Grid 11) := box36647_5_gram98_run8Rows.map Grid.ofRows
private theorem box36647_5_gram98_run8_eq : (box36647_5_gram98_run0.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a8)) = box36647_5_gram98_run8 := by decide +kernel

private def box36647_5_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram98_run8.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_5_gram98_run16 : Option (Grid 11) := box36647_5_gram98_run16Rows.map Grid.ofRows
private theorem box36647_5_gram98_run16_eq : (box36647_5_gram98_run8.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a68654)) = box36647_5_gram98_run16 := by decide +kernel

private def box36647_5_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram98_run16.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a6958698648654))).map Grid.toRows)
private def box36647_5_gram98_run24 : Option (Grid 11) := box36647_5_gram98_run24Rows.map Grid.ofRows
private theorem box36647_5_gram98_run24_eq : (box36647_5_gram98_run16.bind (run row36647Orientation.signs 8 0x85a682a695868594865485a6958698648654)) = box36647_5_gram98_run24 := by decide +kernel

private def box36647_5_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram98_run24.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_5_gram98_run32 : Option (Grid 11) := box36647_5_gram98_run32Rows.map Grid.ofRows
private theorem box36647_5_gram98_run32_eq : (box36647_5_gram98_run24.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_5_gram98_run32 := by decide +kernel

private theorem box36647_5_gram98_run : box36647_5_gram97_left.bind (run row36647Orientation.signs 33 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a885a642a686a5a465a265956485646152) = box36647_5_gram98_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a885a642a686a5a465a265956485646152 box36647_5_gram98_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a8 box36647_5_gram98_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a68654 box36647_5_gram98_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a682a695868594865485a6958698648654 box36647_5_gram98_run24_eq (box36647_5_gram98_run32_eq))))

private def box36647_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram98_run32 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram98_left : Option (Grid 11) := box36647_5_gram98_leftRows.map Grid.ofRows
private theorem box36647_5_gram98_left_eq : splitChild? row36647Orientation.signs box36647_5_gram98_run32 0 0 4 5 (5278362381397) false = box36647_5_gram98_left := by decide +kernel

private def box36647_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram98_run32 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram98_right : Option (Grid 11) := box36647_5_gram98_rightRows.map Grid.ofRows
private theorem box36647_5_gram98_right_eq : splitChild? row36647Orientation.signs box36647_5_gram98_run32 0 0 4 5 (5278362381397) true = box36647_5_gram98_right := by decide +kernel

private def box36647_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram98_left.bind (run row36647Orientation.signs 8 0x10828062608121808120821082a68165806581948654915460525041))).map Grid.toRows)
private def box36647_5_gram99_run0 : Option (Grid 11) := box36647_5_gram99_run0Rows.map Grid.ofRows
private theorem box36647_5_gram99_run0_eq : (box36647_5_gram98_left.bind (run row36647Orientation.signs 8 0x10828062608121808120821082a68165806581948654915460525041)) = box36647_5_gram99_run0 := by decide +kernel

private def box36647_5_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram99_run0.bind (run row36647Orientation.signs 6 0x108280626081218081208210))).map Grid.toRows)
private def box36647_5_gram99_run8 : Option (Grid 11) := box36647_5_gram99_run8Rows.map Grid.ofRows
private theorem box36647_5_gram99_run8_eq : (box36647_5_gram99_run0.bind (run row36647Orientation.signs 6 0x108280626081218081208210)) = box36647_5_gram99_run8 := by decide +kernel

private theorem box36647_5_gram99_run : box36647_5_gram98_left.bind (run row36647Orientation.signs 14 0x10828062608121808120821082a68165806581948654915460525041) = box36647_5_gram99_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x10828062608121808120821082a68165806581948654915460525041 box36647_5_gram99_run0_eq (box36647_5_gram99_run8_eq)

def box36647_5_gram99 : Tree 11 := .close 14 0x10828062608121808120821082a68165806581948654915460525041
private theorem box36647_5_gram99_checked : box36647_5_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram99_run (by decide +kernel)

private def box36647_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram98_right.bind (run row36647Orientation.signs 8 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a695868165806585948194986486549254825491546052405150213120321085a69586859498648654215442515041))).map Grid.toRows)
private def box36647_5_gram100_run0 : Option (Grid 11) := box36647_5_gram100_run0Rows.map Grid.ofRows
private theorem box36647_5_gram100_run0_eq : (box36647_5_gram98_right.bind (run row36647Orientation.signs 8 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a695868165806585948194986486549254825491546052405150213120321085a69586859498648654215442515041)) = box36647_5_gram100_run0 := by decide +kernel

private def box36647_5_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram100_run0.bind (run row36647Orientation.signs 8 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a6958681658065859481949864865492548254915460524051502131203210))).map Grid.toRows)
private def box36647_5_gram100_run8 : Option (Grid 11) := box36647_5_gram100_run8Rows.map Grid.ofRows
private theorem box36647_5_gram100_run8_eq : (box36647_5_gram100_run0.bind (run row36647Orientation.signs 8 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a6958681658065859481949864865492548254915460524051502131203210)) = box36647_5_gram100_run8 := by decide +kernel

private def box36647_5_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram100_run8.bind (run row36647Orientation.signs 8 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a69586816580658594819498648654))).map Grid.toRows)
private def box36647_5_gram100_run16 : Option (Grid 11) := box36647_5_gram100_run16Rows.map Grid.ofRows
private theorem box36647_5_gram100_run16_eq : (box36647_5_gram100_run8.bind (run row36647Orientation.signs 8 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a69586816580658594819498648654)) = box36647_5_gram100_run16 := by decide +kernel

private def box36647_5_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram100_run16.bind (run row36647Orientation.signs 8 0x8652823032103254438231208210321053979586859481948654915480549382312082103210))).map Grid.toRows)
private def box36647_5_gram100_run24 : Option (Grid 11) := box36647_5_gram100_run24Rows.map Grid.ofRows
private theorem box36647_5_gram100_run24_eq : (box36647_5_gram100_run16.bind (run row36647Orientation.signs 8 0x8652823032103254438231208210321053979586859481948654915480549382312082103210)) = box36647_5_gram100_run24 := by decide +kernel

private def box36647_5_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram100_run24.bind (run row36647Orientation.signs 8 0x86528230321032544382312082103210539795868594))).map Grid.toRows)
private def box36647_5_gram100_run32 : Option (Grid 11) := box36647_5_gram100_run32Rows.map Grid.ofRows
private theorem box36647_5_gram100_run32_eq : (box36647_5_gram100_run24.bind (run row36647Orientation.signs 8 0x86528230321032544382312082103210539795868594)) = box36647_5_gram100_run32 := by decide +kernel

private def box36647_5_gram100_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram100_run32.bind (run row36647Orientation.signs 3 0x865282303210))).map Grid.toRows)
private def box36647_5_gram100_run40 : Option (Grid 11) := box36647_5_gram100_run40Rows.map Grid.ofRows
private theorem box36647_5_gram100_run40_eq : (box36647_5_gram100_run32.bind (run row36647Orientation.signs 3 0x865282303210)) = box36647_5_gram100_run40 := by decide +kernel

private theorem box36647_5_gram100_run : box36647_5_gram98_right.bind (run row36647Orientation.signs 43 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a695868165806585948194986486549254825491546052405150213120321085a69586859498648654215442515041) = box36647_5_gram100_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a695868165806585948194986486549254825491546052405150213120321085a69586859498648654215442515041 box36647_5_gram100_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a6958681658065859481949864865492548254915460524051502131203210 box36647_5_gram100_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a69586816580658594819498648654 box36647_5_gram100_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x8652823032103254438231208210321053979586859481948654915480549382312082103210 box36647_5_gram100_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x86528230321032544382312082103210539795868594 box36647_5_gram100_run32_eq (box36647_5_gram100_run40_eq)))))

def box36647_5_gram100 : Tree 11 := .close 43 0x865282303210325443823120821032105397958685948194865491548054938231208210321085a695868165806585948194986486549254825491546052405150213120321085a69586859498648654215442515041
private theorem box36647_5_gram100_checked : box36647_5_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram100_run (by decide +kernel)

def box36647_5_gram98 : Tree 11 := .split 33 0x85a682a695868594865485a695869864865485a6865485a6865485a6865485a686545021312085a6216561948654915443a885a642a686a5a465a265956485646152 4 5 (5278362381397) box36647_5_gram99 box36647_5_gram100
private theorem box36647_5_gram98_checked : box36647_5_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram97_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram98_run box36647_5_gram98_left_eq box36647_5_gram98_right_eq box36647_5_gram99_checked box36647_5_gram100_checked

private def box36647_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram97_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6216586a421a6a465a26550626152))).map Grid.toRows)
private def box36647_5_gram101_run0 : Option (Grid 11) := box36647_5_gram101_run0Rows.map Grid.ofRows
private theorem box36647_5_gram101_run0_eq : (box36647_5_gram97_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6216586a421a6a465a26550626152)) = box36647_5_gram101_run0 := by decide +kernel

private def box36647_5_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram101_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_5_gram101_run8 : Option (Grid 11) := box36647_5_gram101_run8Rows.map Grid.ofRows
private theorem box36647_5_gram101_run8_eq : (box36647_5_gram101_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654)) = box36647_5_gram101_run8 := by decide +kernel

private theorem box36647_5_gram101_run : box36647_5_gram97_right.bind (run row36647Orientation.signs 16 0x85a6865485a6865485a6865485a6865485a6216586a421a6a465a26550626152) = box36647_5_gram101_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a6865485a6865485a6865485a6865485a6216586a421a6a465a26550626152 box36647_5_gram101_run0_eq (box36647_5_gram101_run8_eq)

private def box36647_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram101_run8 0 0 5 6 (132957403678015) false).map Grid.toRows)
private def box36647_5_gram101_left : Option (Grid 11) := box36647_5_gram101_leftRows.map Grid.ofRows
private theorem box36647_5_gram101_left_eq : splitChild? row36647Orientation.signs box36647_5_gram101_run8 0 0 5 6 (132957403678015) false = box36647_5_gram101_left := by decide +kernel

private def box36647_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram101_run8 0 0 5 6 (132957403678015) true).map Grid.toRows)
private def box36647_5_gram101_right : Option (Grid 11) := box36647_5_gram101_rightRows.map Grid.ofRows
private theorem box36647_5_gram101_right_eq : splitChild? row36647Orientation.signs box36647_5_gram101_run8 0 0 5 6 (132957403678015) true = box36647_5_gram101_right := by decide +kernel

private def box36647_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram101_left.bind (run row36647Orientation.signs 8 0x60546052504240818120821082a65086816580658194865491546052506185a6a2654265956486546152))).map Grid.toRows)
private def box36647_5_gram102_run0 : Option (Grid 11) := box36647_5_gram102_run0Rows.map Grid.ofRows
private theorem box36647_5_gram102_run0_eq : (box36647_5_gram101_left.bind (run row36647Orientation.signs 8 0x60546052504240818120821082a65086816580658194865491546052506185a6a2654265956486546152)) = box36647_5_gram102_run0 := by decide +kernel

private def box36647_5_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram102_run0.bind (run row36647Orientation.signs 8 0x60546052504240818120821082a6508681658065819486549154))).map Grid.toRows)
private def box36647_5_gram102_run8 : Option (Grid 11) := box36647_5_gram102_run8Rows.map Grid.ofRows
private theorem box36647_5_gram102_run8_eq : (box36647_5_gram102_run0.bind (run row36647Orientation.signs 8 0x60546052504240818120821082a6508681658065819486549154)) = box36647_5_gram102_run8 := by decide +kernel

private def box36647_5_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram102_run8.bind (run row36647Orientation.signs 5 0x60546052504240818120))).map Grid.toRows)
private def box36647_5_gram102_run16 : Option (Grid 11) := box36647_5_gram102_run16Rows.map Grid.ofRows
private theorem box36647_5_gram102_run16_eq : (box36647_5_gram102_run8.bind (run row36647Orientation.signs 5 0x60546052504240818120)) = box36647_5_gram102_run16 := by decide +kernel

private theorem box36647_5_gram102_run : box36647_5_gram101_left.bind (run row36647Orientation.signs 21 0x60546052504240818120821082a65086816580658194865491546052506185a6a2654265956486546152) = box36647_5_gram102_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x60546052504240818120821082a65086816580658194865491546052506185a6a2654265956486546152 box36647_5_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x60546052504240818120821082a6508681658065819486549154 box36647_5_gram102_run8_eq (box36647_5_gram102_run16_eq))

def box36647_5_gram102 : Tree 11 := .close 21 0x60546052504240818120821082a65086816580658194865491546052506185a6a2654265956486546152
private theorem box36647_5_gram102_checked : box36647_5_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram101_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram102_run (by decide +kernel)

private def box36647_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram101_right.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a686546152405185a6a2654265216586545062))).map Grid.toRows)
private def box36647_5_gram103_run0 : Option (Grid 11) := box36647_5_gram103_run0Rows.map Grid.ofRows
private theorem box36647_5_gram103_run0_eq : (box36647_5_gram101_right.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a686546152405185a6a2654265216586545062)) = box36647_5_gram103_run0 := by decide +kernel

private def box36647_5_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram103_run0.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a68654))).map Grid.toRows)
private def box36647_5_gram103_run8 : Option (Grid 11) := box36647_5_gram103_run8Rows.map Grid.ofRows
private theorem box36647_5_gram103_run8_eq : (box36647_5_gram103_run0.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a68654)) = box36647_5_gram103_run8 := by decide +kernel

private def box36647_5_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram103_run8.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a6))).map Grid.toRows)
private def box36647_5_gram103_run16 : Option (Grid 11) := box36647_5_gram103_run16Rows.map Grid.ofRows
private theorem box36647_5_gram103_run16_eq : (box36647_5_gram103_run8.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a6)) = box36647_5_gram103_run16 := by decide +kernel

private def box36647_5_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram103_run16.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542))).map Grid.toRows)
private def box36647_5_gram103_run24 : Option (Grid 11) := box36647_5_gram103_run24Rows.map Grid.ofRows
private theorem box36647_5_gram103_run24_eq : (box36647_5_gram103_run16.bind (run row36647Orientation.signs 8 0x821082a681a686a58065815486526052854282105086428580655084865460528542)) = box36647_5_gram103_run24 := by decide +kernel

private def box36647_5_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram103_run24.bind (run row36647Orientation.signs 8 0x821082a681a686a580658154865260528542))).map Grid.toRows)
private def box36647_5_gram103_run32 : Option (Grid 11) := box36647_5_gram103_run32Rows.map Grid.ofRows
private theorem box36647_5_gram103_run32_eq : (box36647_5_gram103_run24.bind (run row36647Orientation.signs 8 0x821082a681a686a580658154865260528542)) = box36647_5_gram103_run32 := by decide +kernel

private def box36647_5_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram103_run32.bind (run row36647Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36647_5_gram103_run40 : Option (Grid 11) := box36647_5_gram103_run40Rows.map Grid.ofRows
private theorem box36647_5_gram103_run40_eq : (box36647_5_gram103_run32.bind (run row36647Orientation.signs 1 0x8210)) = box36647_5_gram103_run40 := by decide +kernel

private theorem box36647_5_gram103_run : box36647_5_gram101_right.bind (run row36647Orientation.signs 41 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a686546152405185a6a2654265216586545062) = box36647_5_gram103_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a686546152405185a6a2654265216586545062 box36647_5_gram103_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a68654 box36647_5_gram103_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a6 box36647_5_gram103_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x821082a681a686a58065815486526052854282105086428580655084865460528542 box36647_5_gram103_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x821082a681a686a580658154865260528542 box36647_5_gram103_run32_eq (box36647_5_gram103_run40_eq)))))

def box36647_5_gram103 : Tree 11 := .close 41 0x821082a681a686a58065815486526052854282105086428580655084865460528542821085a64285806550848654821085a682a681a6806586546052506185a686546152405185a6a2654265216586545062
private theorem box36647_5_gram103_checked : box36647_5_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram101_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram103_run (by decide +kernel)

def box36647_5_gram101 : Tree 11 := .split 16 0x85a6865485a6865485a6865485a6865485a6216586a421a6a465a26550626152 5 6 (132957403678015) box36647_5_gram102 box36647_5_gram103
private theorem box36647_5_gram101_checked : box36647_5_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram101_run box36647_5_gram101_left_eq box36647_5_gram101_right_eq box36647_5_gram102_checked box36647_5_gram103_checked

def box36647_5_gram97 : Tree 11 := .split 7 0x21a66194915485a642a686949564 5 6 (120189499548353) box36647_5_gram98 box36647_5_gram101
private theorem box36647_5_gram97_checked : box36647_5_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram96_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram97_run box36647_5_gram97_left_eq box36647_5_gram97_right_eq box36647_5_gram98_checked box36647_5_gram101_checked

private def box36647_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram96_right.bind (run row36647Orientation.signs 8 0x216586a461949154615221a6a46561949564))).map Grid.toRows)
private def box36647_5_gram104_run0 : Option (Grid 11) := box36647_5_gram104_run0Rows.map Grid.ofRows
private theorem box36647_5_gram104_run0_eq : (box36647_5_gram96_right.bind (run row36647Orientation.signs 8 0x216586a461949154615221a6a46561949564)) = box36647_5_gram104_run0 := by decide +kernel

private def box36647_5_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram104_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_5_gram104_run8 : Option (Grid 11) := box36647_5_gram104_run8Rows.map Grid.ofRows
private theorem box36647_5_gram104_run8_eq : (box36647_5_gram104_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_5_gram104_run8 := by decide +kernel

private theorem box36647_5_gram104_run : box36647_5_gram96_right.bind (run row36647Orientation.signs 9 0x216586a461949154615221a6a46561949564) = box36647_5_gram104_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x216586a461949154615221a6a46561949564 box36647_5_gram104_run0_eq (box36647_5_gram104_run8_eq)

private def box36647_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram104_run8 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram104_left : Option (Grid 11) := box36647_5_gram104_leftRows.map Grid.ofRows
private theorem box36647_5_gram104_left_eq : splitChild? row36647Orientation.signs box36647_5_gram104_run8 0 0 5 6 (120189499548353) false = box36647_5_gram104_left := by decide +kernel

private def box36647_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram104_run8 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram104_right : Option (Grid 11) := box36647_5_gram104_rightRows.map Grid.ofRows
private theorem box36647_5_gram104_right_eq : splitChild? row36647Orientation.signs box36647_5_gram104_run8 0 0 5 6 (120189499548353) true = box36647_5_gram104_right := by decide +kernel

private def box36647_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram104_left.bind (run row36647Orientation.signs 8 0x86a1321085a6819498644051502131209276a465a265a1652165916476526152))).map Grid.toRows)
private def box36647_5_gram105_run0 : Option (Grid 11) := box36647_5_gram105_run0Rows.map Grid.ofRows
private theorem box36647_5_gram105_run0_eq : (box36647_5_gram104_left.bind (run row36647Orientation.signs 8 0x86a1321085a6819498644051502131209276a465a265a1652165916476526152)) = box36647_5_gram105_run0 := by decide +kernel

private def box36647_5_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram105_run0.bind (run row36647Orientation.signs 8 0x86a1321085a681949864405150213120))).map Grid.toRows)
private def box36647_5_gram105_run8 : Option (Grid 11) := box36647_5_gram105_run8Rows.map Grid.ofRows
private theorem box36647_5_gram105_run8_eq : (box36647_5_gram105_run0.bind (run row36647Orientation.signs 8 0x86a1321085a681949864405150213120)) = box36647_5_gram105_run8 := by decide +kernel

private theorem box36647_5_gram105_run : box36647_5_gram104_left.bind (run row36647Orientation.signs 16 0x86a1321085a6819498644051502131209276a465a265a1652165916476526152) = box36647_5_gram105_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x86a1321085a6819498644051502131209276a465a265a1652165916476526152 box36647_5_gram105_run0_eq (box36647_5_gram105_run8_eq)

private def box36647_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram105_run8 0 0 4 6 (-158493211937339) false).map Grid.toRows)
private def box36647_5_gram105_left : Option (Grid 11) := box36647_5_gram105_leftRows.map Grid.ofRows
private theorem box36647_5_gram105_left_eq : splitChild? row36647Orientation.signs box36647_5_gram105_run8 0 0 4 6 (-158493211937339) false = box36647_5_gram105_left := by decide +kernel

private def box36647_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram105_run8 0 0 4 6 (-158493211937339) true).map Grid.toRows)
private def box36647_5_gram105_right : Option (Grid 11) := box36647_5_gram105_rightRows.map Grid.ofRows
private theorem box36647_5_gram105_right_eq : splitChild? row36647Orientation.signs box36647_5_gram105_run8 0 0 4 6 (-158493211937339) true = box36647_5_gram105_right := by decide +kernel

private def box36647_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram105_left.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465a1652165869481946194986495649164))).map Grid.toRows)
private def box36647_5_gram106_run0 : Option (Grid 11) := box36647_5_gram106_run0Rows.map Grid.ofRows
private theorem box36647_5_gram106_run0_eq : (box36647_5_gram105_left.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465a1652165869481946194986495649164)) = box36647_5_gram106_run0 := by decide +kernel

private def box36647_5_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram106_run0.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465))).map Grid.toRows)
private def box36647_5_gram106_run8 : Option (Grid 11) := box36647_5_gram106_run8Rows.map Grid.ofRows
private theorem box36647_5_gram106_run8_eq : (box36647_5_gram106_run0.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465)) = box36647_5_gram106_run8 := by decide +kernel

private def box36647_5_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram106_run8.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254))).map Grid.toRows)
private def box36647_5_gram106_run16 : Option (Grid 11) := box36647_5_gram106_run16Rows.map Grid.ofRows
private theorem box36647_5_gram106_run16_eq : (box36647_5_gram106_run8.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254)) = box36647_5_gram106_run16 := by decide +kernel

private def box36647_5_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram106_run16.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a6))).map Grid.toRows)
private def box36647_5_gram106_run24 : Option (Grid 11) := box36647_5_gram106_run24Rows.map Grid.ofRows
private theorem box36647_5_gram106_run24_eq : (box36647_5_gram106_run16.bind (run row36647Orientation.signs 8 0x823082a9329792869864865480929382821085a692a682a6)) = box36647_5_gram106_run24 := by decide +kernel

private def box36647_5_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram106_run24.bind (run row36647Orientation.signs 4 0x823082a932979286))).map Grid.toRows)
private def box36647_5_gram106_run32 : Option (Grid 11) := box36647_5_gram106_run32Rows.map Grid.ofRows
private theorem box36647_5_gram106_run32_eq : (box36647_5_gram106_run24.bind (run row36647Orientation.signs 4 0x823082a932979286)) = box36647_5_gram106_run32 := by decide +kernel

private theorem box36647_5_gram106_run : box36647_5_gram105_left.bind (run row36647Orientation.signs 36 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465a1652165869481946194986495649164) = box36647_5_gram106_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465a1652165869481946194986495649164 box36647_5_gram106_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465 box36647_5_gram106_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254 box36647_5_gram106_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x823082a9329792869864865480929382821085a692a682a6 box36647_5_gram106_run24_eq (box36647_5_gram106_run32_eq))))

def box36647_5_gram106 : Tree 11 := .close 36 0x823082a9329792869864865480929382821085a692a682a681a680658194a984a964986485649254605286a150619041502185a642a6a465a1652165869481946194986495649164
private theorem box36647_5_gram106_checked : box36647_5_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram105_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram106_run (by decide +kernel)

private def box36647_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram105_right.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864956485649164a0625062605250616041))).map Grid.toRows)
private def box36647_5_gram107_run0 : Option (Grid 11) := box36647_5_gram107_run0Rows.map Grid.ofRows
private theorem box36647_5_gram107_run0_eq : (box36647_5_gram105_right.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864956485649164a0625062605250616041)) = box36647_5_gram107_run0 := by decide +kernel

private def box36647_5_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram107_run0.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864))).map Grid.toRows)
private def box36647_5_gram107_run8 : Option (Grid 11) := box36647_5_gram107_run8Rows.map Grid.ofRows
private theorem box36647_5_gram107_run8_eq : (box36647_5_gram107_run0.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864)) = box36647_5_gram107_run8 := by decide +kernel

private def box36647_5_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram107_run8.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495))).map Grid.toRows)
private def box36647_5_gram107_run16 : Option (Grid 11) := box36647_5_gram107_run16Rows.map Grid.ofRows
private theorem box36647_5_gram107_run16_eq : (box36647_5_gram107_run8.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495)) = box36647_5_gram107_run16 := by decide +kernel

private def box36647_5_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram107_run16.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041))).map Grid.toRows)
private def box36647_5_gram107_run24 : Option (Grid 11) := box36647_5_gram107_run24Rows.map Grid.ofRows
private theorem box36647_5_gram107_run24_eq : (box36647_5_gram107_run16.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041)) = box36647_5_gram107_run24 := by decide +kernel

private def box36647_5_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram107_run24.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052))).map Grid.toRows)
private def box36647_5_gram107_run32 : Option (Grid 11) := box36647_5_gram107_run32Rows.map Grid.ofRows
private theorem box36647_5_gram107_run32_eq : (box36647_5_gram107_run24.bind (run row36647Orientation.signs 8 0xa120a098907598647083a06250626052)) = box36647_5_gram107_run32 := by decide +kernel

private theorem box36647_5_gram107_run : box36647_5_gram105_right.bind (run row36647Orientation.signs 40 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864956485649164a0625062605250616041) = box36647_5_gram107_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864956485649164a0625062605250616041 box36647_5_gram107_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864 box36647_5_gram107_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495 box36647_5_gram107_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041 box36647_5_gram107_run24_eq (box36647_5_gram107_run32_eq))))

def box36647_5_gram107 : Tree 11 := .close 40 0xa120a098907598647083a06250626052874286a190a1a0618061506190416041a0218210421082a981a942a682a57495a16521658065406581946194a9649864956485649164a0625062605250616041
private theorem box36647_5_gram107_checked : box36647_5_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram105_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram107_run (by decide +kernel)

def box36647_5_gram105 : Tree 11 := .split 16 0x86a1321085a6819498644051502131209276a465a265a1652165916476526152 4 6 (-158493211937339) box36647_5_gram106 box36647_5_gram107
private theorem box36647_5_gram105_checked : box36647_5_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram104_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram105_run box36647_5_gram105_left_eq box36647_5_gram105_right_eq box36647_5_gram106_checked box36647_5_gram107_checked

private def box36647_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram104_right.bind (run row36647Orientation.signs 8 0x605286a150618194986491646152a0525021a2652165))).map Grid.toRows)
private def box36647_5_gram108_run0 : Option (Grid 11) := box36647_5_gram108_run0Rows.map Grid.ofRows
private theorem box36647_5_gram108_run0_eq : (box36647_5_gram104_right.bind (run row36647Orientation.signs 8 0x605286a150618194986491646152a0525021a2652165)) = box36647_5_gram108_run0 := by decide +kernel

private def box36647_5_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram108_run0.bind (run row36647Orientation.signs 3 0x605286a15061))).map Grid.toRows)
private def box36647_5_gram108_run8 : Option (Grid 11) := box36647_5_gram108_run8Rows.map Grid.ofRows
private theorem box36647_5_gram108_run8_eq : (box36647_5_gram108_run0.bind (run row36647Orientation.signs 3 0x605286a15061)) = box36647_5_gram108_run8 := by decide +kernel

private theorem box36647_5_gram108_run : box36647_5_gram104_right.bind (run row36647Orientation.signs 11 0x605286a150618194986491646152a0525021a2652165) = box36647_5_gram108_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x605286a150618194986491646152a0525021a2652165 box36647_5_gram108_run0_eq (box36647_5_gram108_run8_eq)

private def box36647_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram108_run8 0 0 4 6 (-158493211937339) false).map Grid.toRows)
private def box36647_5_gram108_left : Option (Grid 11) := box36647_5_gram108_leftRows.map Grid.ofRows
private theorem box36647_5_gram108_left_eq : splitChild? row36647Orientation.signs box36647_5_gram108_run8 0 0 4 6 (-158493211937339) false = box36647_5_gram108_left := by decide +kernel

private def box36647_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram108_run8 0 0 4 6 (-158493211937339) true).map Grid.toRows)
private def box36647_5_gram108_right : Option (Grid 11) := box36647_5_gram108_rightRows.map Grid.ofRows
private theorem box36647_5_gram108_right_eq : splitChild? row36647Orientation.signs box36647_5_gram108_run8 0 0 4 6 (-158493211937339) true = box36647_5_gram108_right := by decide +kernel

private def box36647_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram108_left.bind (run row36647Orientation.signs 8 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a18061312042a681a6216586948194619495649164))).map Grid.toRows)
private def box36647_5_gram109_run0 : Option (Grid 11) := box36647_5_gram109_run0Rows.map Grid.ofRows
private theorem box36647_5_gram109_run0_eq : (box36647_5_gram108_left.bind (run row36647Orientation.signs 8 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a18061312042a681a6216586948194619495649164)) = box36647_5_gram109_run0 := by decide +kernel

private def box36647_5_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram109_run0.bind (run row36647Orientation.signs 8 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a180613120))).map Grid.toRows)
private def box36647_5_gram109_run8 : Option (Grid 11) := box36647_5_gram109_run8Rows.map Grid.ofRows
private theorem box36647_5_gram109_run8_eq : (box36647_5_gram109_run0.bind (run row36647Orientation.signs 8 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a180613120)) = box36647_5_gram109_run8 := by decide +kernel

private def box36647_5_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram109_run8.bind (run row36647Orientation.signs 8 0x86528230329785a6928686a59382856286528210321085a6))).map Grid.toRows)
private def box36647_5_gram109_run16 : Option (Grid 11) := box36647_5_gram109_run16Rows.map Grid.ofRows
private theorem box36647_5_gram109_run16_eq : (box36647_5_gram109_run8.bind (run row36647Orientation.signs 8 0x86528230329785a6928686a59382856286528210321085a6)) = box36647_5_gram109_run16 := by decide +kernel

private def box36647_5_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram109_run16.bind (run row36647Orientation.signs 4 0x86528230329785a6))).map Grid.toRows)
private def box36647_5_gram109_run24 : Option (Grid 11) := box36647_5_gram109_run24Rows.map Grid.ofRows
private theorem box36647_5_gram109_run24_eq : (box36647_5_gram109_run16.bind (run row36647Orientation.signs 4 0x86528230329785a6)) = box36647_5_gram109_run24 := by decide +kernel

private theorem box36647_5_gram109_run : box36647_5_gram108_left.bind (run row36647Orientation.signs 28 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a18061312042a681a6216586948194619495649164) = box36647_5_gram109_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a18061312042a681a6216586948194619495649164 box36647_5_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a180613120 box36647_5_gram109_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x86528230329785a6928686a59382856286528210321085a6 box36647_5_gram109_run16_eq (box36647_5_gram109_run24_eq)))

def box36647_5_gram109 : Tree 11 := .close 28 0x86528230329785a6928686a59382856286528210321085a682a681a698649254615286a18061312042a681a6216586948194619495649164
private theorem box36647_5_gram109_checked : box36647_5_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram109_run (by decide +kernel)

private def box36647_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram108_right.bind (run row36647Orientation.signs 8 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a150615021a465a16521658194619498649164))).map Grid.toRows)
private def box36647_5_gram110_run0 : Option (Grid 11) := box36647_5_gram110_run0Rows.map Grid.ofRows
private theorem box36647_5_gram110_run0_eq : (box36647_5_gram108_right.bind (run row36647Orientation.signs 8 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a150615021a465a16521658194619498649164)) = box36647_5_gram110_run0 := by decide +kernel

private def box36647_5_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram110_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a15061))).map Grid.toRows)
private def box36647_5_gram110_run8 : Option (Grid 11) := box36647_5_gram110_run8Rows.map Grid.ofRows
private theorem box36647_5_gram110_run8_eq : (box36647_5_gram110_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a15061)) = box36647_5_gram110_run8 := by decide +kernel

private def box36647_5_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram110_run8.bind (run row36647Orientation.signs 8 0xa210a09880969086605286a190a1a061506190416041a1654065))).map Grid.toRows)
private def box36647_5_gram110_run16 : Option (Grid 11) := box36647_5_gram110_run16Rows.map Grid.ofRows
private theorem box36647_5_gram110_run16_eq : (box36647_5_gram110_run8.bind (run row36647Orientation.signs 8 0xa210a09880969086605286a190a1a061506190416041a1654065)) = box36647_5_gram110_run16 := by decide +kernel

private def box36647_5_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram110_run16.bind (run row36647Orientation.signs 5 0xa210a098809690866052))).map Grid.toRows)
private def box36647_5_gram110_run24 : Option (Grid 11) := box36647_5_gram110_run24Rows.map Grid.ofRows
private theorem box36647_5_gram110_run24_eq : (box36647_5_gram110_run16.bind (run row36647Orientation.signs 5 0xa210a098809690866052)) = box36647_5_gram110_run24 := by decide +kernel

private theorem box36647_5_gram110_run : box36647_5_gram108_right.bind (run row36647Orientation.signs 29 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a150615021a465a16521658194619498649164) = box36647_5_gram110_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a150615021a465a16521658194619498649164 box36647_5_gram110_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a15061 box36647_5_gram110_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a09880969086605286a190a1a061506190416041a1654065 box36647_5_gram110_run16_eq (box36647_5_gram110_run24_eq)))

def box36647_5_gram110 : Tree 11 := .close 29 0xa210a09880969086605286a190a1a061506190416041a16540658194a964986491646152605286a150615021a465a16521658194619498649164
private theorem box36647_5_gram110_checked : box36647_5_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram110_run (by decide +kernel)

def box36647_5_gram108 : Tree 11 := .split 11 0x605286a150618194986491646152a0525021a2652165 4 6 (-158493211937339) box36647_5_gram109 box36647_5_gram110
private theorem box36647_5_gram108_checked : box36647_5_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram104_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram108_run box36647_5_gram108_left_eq box36647_5_gram108_right_eq box36647_5_gram109_checked box36647_5_gram110_checked

def box36647_5_gram104 : Tree 11 := .split 9 0x216586a461949154615221a6a46561949564 5 6 (120189499548353) box36647_5_gram105 box36647_5_gram108
private theorem box36647_5_gram104_checked : box36647_5_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram96_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram104_run box36647_5_gram104_left_eq box36647_5_gram104_right_eq box36647_5_gram105_checked box36647_5_gram108_checked

def box36647_5_gram96 : Tree 11 := .split 5 0x615221a661949154a451 4 6 (-171261116067001) box36647_5_gram97 box36647_5_gram104
private theorem box36647_5_gram96_checked : box36647_5_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram95_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram96_run box36647_5_gram96_left_eq box36647_5_gram96_right_eq box36647_5_gram97_checked box36647_5_gram104_checked

private def box36647_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram95_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_5_gram111_run0 : Option (Grid 11) := box36647_5_gram111_run0Rows.map Grid.ofRows
private theorem box36647_5_gram111_run0_eq : (box36647_5_gram95_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_5_gram111_run0 := by decide +kernel

private theorem box36647_5_gram111_run : box36647_5_gram95_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_5_gram111_run0 :=
  box36647_5_gram111_run0_eq

private def box36647_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram111_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram111_left : Option (Grid 11) := box36647_5_gram111_leftRows.map Grid.ofRows
private theorem box36647_5_gram111_left_eq : splitChild? row36647Orientation.signs box36647_5_gram111_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram111_left := by decide +kernel

private def box36647_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram111_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram111_right : Option (Grid 11) := box36647_5_gram111_rightRows.map Grid.ofRows
private theorem box36647_5_gram111_right_eq : splitChild? row36647Orientation.signs box36647_5_gram111_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram111_right := by decide +kernel

private def box36647_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram111_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564))).map Grid.toRows)
private def box36647_5_gram112_run0 : Option (Grid 11) := box36647_5_gram112_run0Rows.map Grid.ofRows
private theorem box36647_5_gram112_run0_eq : (box36647_5_gram111_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564)) = box36647_5_gram112_run0 := by decide +kernel

private theorem box36647_5_gram112_run : box36647_5_gram111_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564) = box36647_5_gram112_run0 :=
  box36647_5_gram112_run0_eq

private def box36647_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram112_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram112_left : Option (Grid 11) := box36647_5_gram112_leftRows.map Grid.ofRows
private theorem box36647_5_gram112_left_eq : splitChild? row36647Orientation.signs box36647_5_gram112_run0 0 0 5 6 (120189499548353) false = box36647_5_gram112_left := by decide +kernel

private def box36647_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram112_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram112_right : Option (Grid 11) := box36647_5_gram112_rightRows.map Grid.ofRows
private theorem box36647_5_gram112_right_eq : splitChild? row36647Orientation.signs box36647_5_gram112_run0 0 0 5 6 (120189499548353) true = box36647_5_gram112_right := by decide +kernel

private def box36647_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram112_left.bind (run row36647Orientation.signs 8 0xa0525021215461524251216561949154615242a621a6a465a2659564))).map Grid.toRows)
private def box36647_5_gram113_run0 : Option (Grid 11) := box36647_5_gram113_run0Rows.map Grid.ofRows
private theorem box36647_5_gram113_run0_eq : (box36647_5_gram112_left.bind (run row36647Orientation.signs 8 0xa0525021215461524251216561949154615242a621a6a465a2659564)) = box36647_5_gram113_run0 := by decide +kernel

private def box36647_5_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram113_run0.bind (run row36647Orientation.signs 6 0xa05250212154615242512165))).map Grid.toRows)
private def box36647_5_gram113_run8 : Option (Grid 11) := box36647_5_gram113_run8Rows.map Grid.ofRows
private theorem box36647_5_gram113_run8_eq : (box36647_5_gram113_run0.bind (run row36647Orientation.signs 6 0xa05250212154615242512165)) = box36647_5_gram113_run8 := by decide +kernel

private theorem box36647_5_gram113_run : box36647_5_gram112_left.bind (run row36647Orientation.signs 14 0xa0525021215461524251216561949154615242a621a6a465a2659564) = box36647_5_gram113_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa0525021215461524251216561949154615242a621a6a465a2659564 box36647_5_gram113_run0_eq (box36647_5_gram113_run8_eq)

private def box36647_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram113_run8 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram113_left : Option (Grid 11) := box36647_5_gram113_leftRows.map Grid.ofRows
private theorem box36647_5_gram113_left_eq : splitChild? row36647Orientation.signs box36647_5_gram113_run8 0 0 4 5 (30814170640721) false = box36647_5_gram113_left := by decide +kernel

private def box36647_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram113_run8 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram113_right : Option (Grid 11) := box36647_5_gram113_rightRows.map Grid.ofRows
private theorem box36647_5_gram113_right_eq : splitChild? row36647Orientation.signs box36647_5_gram113_run8 0 0 4 5 (30814170640721) true = box36647_5_gram113_right := by decide +kernel

private def box36647_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram113_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654506140518041502185a681a6865421544051502185a642a6a46586a461542154a452))).map Grid.toRows)
private def box36647_5_gram114_run0 : Option (Grid 11) := box36647_5_gram114_run0Rows.map Grid.ofRows
private theorem box36647_5_gram114_run0_eq : (box36647_5_gram113_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654506140518041502185a681a6865421544051502185a642a6a46586a461542154a452)) = box36647_5_gram114_run0 := by decide +kernel

private def box36647_5_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram114_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654506140518041502185a681a6865421544051))).map Grid.toRows)
private def box36647_5_gram114_run8 : Option (Grid 11) := box36647_5_gram114_run8Rows.map Grid.ofRows
private theorem box36647_5_gram114_run8_eq : (box36647_5_gram114_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654506140518041502185a681a6865421544051)) = box36647_5_gram114_run8 := by decide +kernel

private def box36647_5_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram114_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686545061))).map Grid.toRows)
private def box36647_5_gram114_run16 : Option (Grid 11) := box36647_5_gram114_run16Rows.map Grid.ofRows
private theorem box36647_5_gram114_run16_eq : (box36647_5_gram114_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686545061)) = box36647_5_gram114_run16 := by decide +kernel

private theorem box36647_5_gram114_run : box36647_5_gram113_left.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a68654506140518041502185a681a6865421544051502185a642a6a46586a461542154a452) = box36647_5_gram114_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a68654506140518041502185a681a6865421544051502185a642a6a46586a461542154a452 box36647_5_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a68654506140518041502185a681a6865421544051 box36647_5_gram114_run8_eq (box36647_5_gram114_run16_eq))

private def box36647_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram114_run16 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram114_left : Option (Grid 11) := box36647_5_gram114_leftRows.map Grid.ofRows
private theorem box36647_5_gram114_left_eq : splitChild? row36647Orientation.signs box36647_5_gram114_run16 0 0 4 6 (-184029020196663) false = box36647_5_gram114_left := by decide +kernel

private def box36647_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram114_run16 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram114_right : Option (Grid 11) := box36647_5_gram114_rightRows.map Grid.ofRows
private theorem box36647_5_gram114_right_eq : splitChild? row36647Orientation.signs box36647_5_gram114_run16 0 0 4 6 (-184029020196663) true = box36647_5_gram114_right := by decide +kernel

private def box36647_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram114_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a48681948654725491548154805485a642a681a67495a165869495648654))).map Grid.toRows)
private def box36647_5_gram115_run0 : Option (Grid 11) := box36647_5_gram115_run0Rows.map Grid.ofRows
private theorem box36647_5_gram115_run0_eq : (box36647_5_gram114_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a48681948654725491548154805485a642a681a67495a165869495648654)) = box36647_5_gram115_run0 := by decide +kernel

private def box36647_5_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram115_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486819486547254915481548054))).map Grid.toRows)
private def box36647_5_gram115_run8 : Option (Grid 11) := box36647_5_gram115_run8Rows.map Grid.ofRows
private theorem box36647_5_gram115_run8_eq : (box36647_5_gram115_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a642a6a486819486547254915481548054)) = box36647_5_gram115_run8 := by decide +kernel

private def box36647_5_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram115_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a6))).map Grid.toRows)
private def box36647_5_gram115_run16 : Option (Grid 11) := box36647_5_gram115_run16Rows.map Grid.ofRows
private theorem box36647_5_gram115_run16_eq : (box36647_5_gram115_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a6)) = box36647_5_gram115_run16 := by decide +kernel

private theorem box36647_5_gram115_run : box36647_5_gram114_left.bind (run row36647Orientation.signs 24 0x807387427042408180418120821082a642a6a48681948654725491548154805485a642a681a67495a165869495648654) = box36647_5_gram115_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x807387427042408180418120821082a642a6a48681948654725491548154805485a642a681a67495a165869495648654 box36647_5_gram115_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x807387427042408180418120821082a642a6a486819486547254915481548054 box36647_5_gram115_run8_eq (box36647_5_gram115_run16_eq))

def box36647_5_gram115 : Tree 11 := .close 24 0x807387427042408180418120821082a642a6a48681948654725491548154805485a642a681a67495a165869495648654
private theorem box36647_5_gram115_checked : box36647_5_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram115_run (by decide +kernel)

private def box36647_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram114_right.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180218120821082a642a6749581949564916486548054))).map Grid.toRows)
private def box36647_5_gram116_run0 : Option (Grid 11) := box36647_5_gram116_run0Rows.map Grid.ofRows
private theorem box36647_5_gram116_run0_eq : (box36647_5_gram114_right.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180218120821082a642a6749581949564916486548054)) = box36647_5_gram116_run0 := by decide +kernel

private def box36647_5_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram116_run0.bind (run row36647Orientation.signs 8 0x7054708380738742704250424081802181208210))).map Grid.toRows)
private def box36647_5_gram116_run8 : Option (Grid 11) := box36647_5_gram116_run8Rows.map Grid.ofRows
private theorem box36647_5_gram116_run8_eq : (box36647_5_gram116_run0.bind (run row36647Orientation.signs 8 0x7054708380738742704250424081802181208210)) = box36647_5_gram116_run8 := by decide +kernel

private def box36647_5_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram116_run8.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_5_gram116_run16 : Option (Grid 11) := box36647_5_gram116_run16Rows.map Grid.ofRows
private theorem box36647_5_gram116_run16_eq : (box36647_5_gram116_run8.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_5_gram116_run16 := by decide +kernel

private theorem box36647_5_gram116_run : box36647_5_gram114_right.bind (run row36647Orientation.signs 18 0x705470838073874270425042408180218120821082a642a6749581949564916486548054) = box36647_5_gram116_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x705470838073874270425042408180218120821082a642a6749581949564916486548054 box36647_5_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708380738742704250424081802181208210 box36647_5_gram116_run8_eq (box36647_5_gram116_run16_eq))

def box36647_5_gram116 : Tree 11 := .close 18 0x705470838073874270425042408180218120821082a642a6749581949564916486548054
private theorem box36647_5_gram116_checked : box36647_5_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram114_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram116_run (by decide +kernel)

def box36647_5_gram114 : Tree 11 := .split 23 0x85a6865485a6865485a68654506140518041502185a681a6865421544051502185a642a6a46586a461542154a452 4 6 (-184029020196663) box36647_5_gram115 box36647_5_gram116
private theorem box36647_5_gram114_checked : box36647_5_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram114_run box36647_5_gram114_left_eq box36647_5_gram114_right_eq box36647_5_gram115_checked box36647_5_gram116_checked

private def box36647_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram113_right.bind (run row36647Orientation.signs 8 0x85a640518654502185a686a48694a465215464524251))).map Grid.toRows)
private def box36647_5_gram117_run0 : Option (Grid 11) := box36647_5_gram117_run0Rows.map Grid.ofRows
private theorem box36647_5_gram117_run0_eq : (box36647_5_gram113_right.bind (run row36647Orientation.signs 8 0x85a640518654502185a686a48694a465215464524251)) = box36647_5_gram117_run0 := by decide +kernel

private def box36647_5_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram117_run0.bind (run row36647Orientation.signs 3 0x85a640518654))).map Grid.toRows)
private def box36647_5_gram117_run8 : Option (Grid 11) := box36647_5_gram117_run8Rows.map Grid.ofRows
private theorem box36647_5_gram117_run8_eq : (box36647_5_gram117_run0.bind (run row36647Orientation.signs 3 0x85a640518654)) = box36647_5_gram117_run8 := by decide +kernel

private theorem box36647_5_gram117_run : box36647_5_gram113_right.bind (run row36647Orientation.signs 11 0x85a640518654502185a686a48694a465215464524251) = box36647_5_gram117_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a640518654502185a686a48694a465215464524251 box36647_5_gram117_run0_eq (box36647_5_gram117_run8_eq)

private def box36647_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram117_run8 0 0 5 6 (107421595418691) false).map Grid.toRows)
private def box36647_5_gram117_left : Option (Grid 11) := box36647_5_gram117_leftRows.map Grid.ofRows
private theorem box36647_5_gram117_left_eq : splitChild? row36647Orientation.signs box36647_5_gram117_run8 0 0 5 6 (107421595418691) false = box36647_5_gram117_left := by decide +kernel

private def box36647_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram117_run8 0 0 5 6 (107421595418691) true).map Grid.toRows)
private def box36647_5_gram117_right : Option (Grid 11) := box36647_5_gram117_rightRows.map Grid.ofRows
private theorem box36647_5_gram117_right_eq : splitChild? row36647Orientation.signs box36647_5_gram117_run8 0 0 5 6 (107421595418691) true = box36647_5_gram117_right := by decide +kernel

private def box36647_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram117_left.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a265426521658694956486546154645261526052))).map Grid.toRows)
private def box36647_5_gram118_run0 : Option (Grid 11) := box36647_5_gram118_run0Rows.map Grid.ofRows
private theorem box36647_5_gram118_run0_eq : (box36647_5_gram117_left.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a265426521658694956486546154645261526052)) = box36647_5_gram118_run0 := by decide +kernel

private def box36647_5_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram118_run0.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a2654265))).map Grid.toRows)
private def box36647_5_gram118_run8 : Option (Grid 11) := box36647_5_gram118_run8Rows.map Grid.ofRows
private theorem box36647_5_gram118_run8_eq : (box36647_5_gram118_run0.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a2654265)) = box36647_5_gram118_run8 := by decide +kernel

private def box36647_5_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram118_run8.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a452))).map Grid.toRows)
private def box36647_5_gram118_run16 : Option (Grid 11) := box36647_5_gram118_run16Rows.map Grid.ofRows
private theorem box36647_5_gram118_run16_eq : (box36647_5_gram118_run8.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a452)) = box36647_5_gram118_run16 := by decide +kernel

private def box36647_5_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram118_run16.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a67495))).map Grid.toRows)
private def box36647_5_gram118_run24 : Option (Grid 11) := box36647_5_gram118_run24Rows.map Grid.ofRows
private theorem box36647_5_gram118_run24_eq : (box36647_5_gram118_run16.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a681a67495)) = box36647_5_gram118_run24 := by decide +kernel

private def box36647_5_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram118_run24.bind (run row36647Orientation.signs 3 0x807387428042))).map Grid.toRows)
private def box36647_5_gram118_run32 : Option (Grid 11) := box36647_5_gram118_run32Rows.map Grid.ofRows
private theorem box36647_5_gram118_run32_eq : (box36647_5_gram118_run24.bind (run row36647Orientation.signs 3 0x807387428042)) = box36647_5_gram118_run32 := by decide +kernel

private theorem box36647_5_gram118_run : box36647_5_gram117_left.bind (run row36647Orientation.signs 35 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a265426521658694956486546154645261526052) = box36647_5_gram118_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a265426521658694956486546154645261526052 box36647_5_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a2654265 box36647_5_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a452 box36647_5_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x807387428042704240818120821082a642a681a67495 box36647_5_gram118_run24_eq (box36647_5_gram118_run32_eq))))

def box36647_5_gram118 : Tree 11 := .close 35 0x807387428042704240818120821082a642a681a674958065869481949564916486549154a4526452605250614051502185a6a265426521658694956486546154645261526052
private theorem box36647_5_gram118_checked : box36647_5_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram117_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram118_run (by decide +kernel)

private def box36647_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram117_right.bind (run row36647Orientation.signs 8 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265a1652165869486546154645261526052))).map Grid.toRows)
private def box36647_5_gram119_run0 : Option (Grid 11) := box36647_5_gram119_run0Rows.map Grid.ofRows
private theorem box36647_5_gram119_run0_eq : (box36647_5_gram117_right.bind (run row36647Orientation.signs 8 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265a1652165869486546154645261526052)) = box36647_5_gram119_run0 := by decide +kernel

private def box36647_5_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram119_run0.bind (run row36647Orientation.signs 8 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265))).map Grid.toRows)
private def box36647_5_gram119_run8 : Option (Grid 11) := box36647_5_gram119_run8Rows.map Grid.ofRows
private theorem box36647_5_gram119_run8_eq : (box36647_5_gram119_run0.bind (run row36647Orientation.signs 8 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265)) = box36647_5_gram119_run8 := by decide +kernel

private def box36647_5_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram119_run8.bind (run row36647Orientation.signs 8 0x8140812040a882a680658694a0848654a4526452605240815061))).map Grid.toRows)
private def box36647_5_gram119_run16 : Option (Grid 11) := box36647_5_gram119_run16Rows.map Grid.ofRows
private theorem box36647_5_gram119_run16_eq : (box36647_5_gram119_run8.bind (run row36647Orientation.signs 8 0x8140812040a882a680658694a0848654a4526452605240815061)) = box36647_5_gram119_run16 := by decide +kernel

private def box36647_5_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram119_run16.bind (run row36647Orientation.signs 5 0x8140812040a882a68065))).map Grid.toRows)
private def box36647_5_gram119_run24 : Option (Grid 11) := box36647_5_gram119_run24Rows.map Grid.ofRows
private theorem box36647_5_gram119_run24_eq : (box36647_5_gram119_run16.bind (run row36647Orientation.signs 5 0x8140812040a882a68065)) = box36647_5_gram119_run24 := by decide +kernel

private theorem box36647_5_gram119_run : box36647_5_gram117_right.bind (run row36647Orientation.signs 29 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265a1652165869486546154645261526052) = box36647_5_gram119_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265a1652165869486546154645261526052 box36647_5_gram119_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265 box36647_5_gram119_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8140812040a882a680658694a0848654a4526452605240815061 box36647_5_gram119_run16_eq (box36647_5_gram119_run24_eq)))

def box36647_5_gram119 : Tree 11 := .close 29 0x8140812040a882a680658694a0848654a452645260524081506140518041a021502185a681a6a2654265a1652165869486546154645261526052
private theorem box36647_5_gram119_checked : box36647_5_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram117_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram119_run (by decide +kernel)

def box36647_5_gram117 : Tree 11 := .split 11 0x85a640518654502185a686a48694a465215464524251 5 6 (107421595418691) box36647_5_gram118 box36647_5_gram119
private theorem box36647_5_gram117_checked : box36647_5_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram117_run box36647_5_gram117_left_eq box36647_5_gram117_right_eq box36647_5_gram118_checked box36647_5_gram119_checked

def box36647_5_gram113 : Tree 11 := .split 14 0xa0525021215461524251216561949154615242a621a6a465a2659564 4 5 (30814170640721) box36647_5_gram114 box36647_5_gram117
private theorem box36647_5_gram113_checked : box36647_5_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram113_run box36647_5_gram113_left_eq box36647_5_gram113_right_eq box36647_5_gram114_checked box36647_5_gram117_checked

private def box36647_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram112_right.bind (run row36647Orientation.signs 3 0x42a6a2655062))).map Grid.toRows)
private def box36647_5_gram120_run0 : Option (Grid 11) := box36647_5_gram120_run0Rows.map Grid.ofRows
private theorem box36647_5_gram120_run0_eq : (box36647_5_gram112_right.bind (run row36647Orientation.signs 3 0x42a6a2655062)) = box36647_5_gram120_run0 := by decide +kernel

private theorem box36647_5_gram120_run : box36647_5_gram112_right.bind (run row36647Orientation.signs 3 0x42a6a2655062) = box36647_5_gram120_run0 :=
  box36647_5_gram120_run0_eq

private def box36647_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram120_run0 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram120_left : Option (Grid 11) := box36647_5_gram120_leftRows.map Grid.ofRows
private theorem box36647_5_gram120_left_eq : splitChild? row36647Orientation.signs box36647_5_gram120_run0 0 0 4 5 (30814170640721) false = box36647_5_gram120_left := by decide +kernel

private def box36647_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram120_run0 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram120_right : Option (Grid 11) := box36647_5_gram120_rightRows.map Grid.ofRows
private theorem box36647_5_gram120_right_eq : splitChild? row36647Orientation.signs box36647_5_gram120_run0 0 0 4 5 (30814170640721) true = box36647_5_gram120_right := by decide +kernel

private def box36647_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram120_left.bind (run row36647Orientation.signs 7 0x425121a661949154a46542659564))).map Grid.toRows)
private def box36647_5_gram121_run0 : Option (Grid 11) := box36647_5_gram121_run0Rows.map Grid.ofRows
private theorem box36647_5_gram121_run0_eq : (box36647_5_gram120_left.bind (run row36647Orientation.signs 7 0x425121a661949154a46542659564)) = box36647_5_gram121_run0 := by decide +kernel

private theorem box36647_5_gram121_run : box36647_5_gram120_left.bind (run row36647Orientation.signs 7 0x425121a661949154a46542659564) = box36647_5_gram121_run0 :=
  box36647_5_gram121_run0_eq

private def box36647_5_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram121_run0 0 0 5 6 (132957403678015) false).map Grid.toRows)
private def box36647_5_gram121_left : Option (Grid 11) := box36647_5_gram121_leftRows.map Grid.ofRows
private theorem box36647_5_gram121_left_eq : splitChild? row36647Orientation.signs box36647_5_gram121_run0 0 0 5 6 (132957403678015) false = box36647_5_gram121_left := by decide +kernel

private def box36647_5_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram121_run0 0 0 5 6 (132957403678015) true).map Grid.toRows)
private def box36647_5_gram121_right : Option (Grid 11) := box36647_5_gram121_rightRows.map Grid.ofRows
private theorem box36647_5_gram121_right_eq : splitChild? row36647Orientation.signs box36647_5_gram121_run0 0 0 5 6 (132957403678015) true = box36647_5_gram121_right := by decide +kernel

private def box36647_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram121_left.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061425185a64265216586a4869464526152))).map Grid.toRows)
private def box36647_5_gram122_run0 : Option (Grid 11) := box36647_5_gram122_run0Rows.map Grid.ofRows
private theorem box36647_5_gram122_run0_eq : (box36647_5_gram121_left.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061425185a64265216586a4869464526152)) = box36647_5_gram122_run0 := by decide +kernel

private def box36647_5_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram122_run0.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061))).map Grid.toRows)
private def box36647_5_gram122_run8 : Option (Grid 11) := box36647_5_gram122_run8Rows.map Grid.ofRows
private theorem box36647_5_gram122_run8_eq : (box36647_5_gram122_run0.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061)) = box36647_5_gram122_run8 := by decide +kernel

private def box36647_5_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram122_run8.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a16580658694))).map Grid.toRows)
private def box36647_5_gram122_run16 : Option (Grid 11) := box36647_5_gram122_run16Rows.map Grid.ofRows
private theorem box36647_5_gram122_run16_eq : (box36647_5_gram122_run8.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a16580658694)) = box36647_5_gram122_run16 := by decide +kernel

private def box36647_5_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram122_run16.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051))).map Grid.toRows)
private def box36647_5_gram122_run24 : Option (Grid 11) := box36647_5_gram122_run24Rows.map Grid.ofRows
private theorem box36647_5_gram122_run24_eq : (box36647_5_gram122_run16.bind (run row36647Orientation.signs 8 0x8140812040a882a68065a0845084865480546052408150614051)) = box36647_5_gram122_run24 := by decide +kernel

private def box36647_5_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram122_run24.bind (run row36647Orientation.signs 5 0x8140812040a882a68065))).map Grid.toRows)
private def box36647_5_gram122_run32 : Option (Grid 11) := box36647_5_gram122_run32Rows.map Grid.ofRows
private theorem box36647_5_gram122_run32_eq : (box36647_5_gram122_run24.bind (run row36647Orientation.signs 5 0x8140812040a882a68065)) = box36647_5_gram122_run32 := by decide +kernel

private theorem box36647_5_gram122_run : box36647_5_gram121_left.bind (run row36647Orientation.signs 37 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061425185a64265216586a4869464526152) = box36647_5_gram122_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061425185a64265216586a4869464526152 box36647_5_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061 box36647_5_gram122_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a16580658694 box36647_5_gram122_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x8140812040a882a68065a0845084865480546052408150614051 box36647_5_gram122_run24_eq (box36647_5_gram122_run32_eq))))

def box36647_5_gram122 : Tree 11 := .close 37 0x8140812040a882a68065a0845084865480546052408150614051a021502185a681a6a465a1658065869486546154215464526152a05260525061425185a64265216586a4869464526152
private theorem box36647_5_gram122_checked : box36647_5_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram121_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram122_run (by decide +kernel)

private def box36647_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram121_right.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694215464524251a465a265426521656152))).map Grid.toRows)
private def box36647_5_gram123_run0 : Option (Grid 11) := box36647_5_gram123_run0Rows.map Grid.ofRows
private theorem box36647_5_gram123_run0_eq : (box36647_5_gram121_right.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694215464524251a465a265426521656152)) = box36647_5_gram123_run0 := by decide +kernel

private def box36647_5_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram123_run0.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694))).map Grid.toRows)
private def box36647_5_gram123_run8 : Option (Grid 11) := box36647_5_gram123_run8Rows.map Grid.ofRows
private theorem box36647_5_gram123_run8_eq : (box36647_5_gram123_run0.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694)) = box36647_5_gram123_run8 := by decide +kernel

private def box36647_5_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram123_run8.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a6806586546052506185a681a6a165))).map Grid.toRows)
private def box36647_5_gram123_run16 : Option (Grid 11) := box36647_5_gram123_run16Rows.map Grid.ofRows
private theorem box36647_5_gram123_run16_eq : (box36647_5_gram123_run8.bind (run row36647Orientation.signs 8 0x40854065508450424081812085a682a6806586546052506185a681a6a165)) = box36647_5_gram123_run16 := by decide +kernel

private def box36647_5_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram123_run16.bind (run row36647Orientation.signs 7 0x40854065508450424081812085a6))).map Grid.toRows)
private def box36647_5_gram123_run24 : Option (Grid 11) := box36647_5_gram123_run24Rows.map Grid.ofRows
private theorem box36647_5_gram123_run24_eq : (box36647_5_gram123_run16.bind (run row36647Orientation.signs 7 0x40854065508450424081812085a6)) = box36647_5_gram123_run24 := by decide +kernel

private theorem box36647_5_gram123_run : box36647_5_gram121_right.bind (run row36647Orientation.signs 31 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694215464524251a465a265426521656152) = box36647_5_gram123_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694215464524251a465a265426521656152 box36647_5_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694 box36647_5_gram123_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40854065508450424081812085a682a6806586546052506185a681a6a165 box36647_5_gram123_run16_eq (box36647_5_gram123_run24_eq)))

def box36647_5_gram123 : Tree 11 := .close 31 0x40854065508450424081812085a682a6806586546052506185a681a6a1658654615461524051502185a686a48694215464524251a465a265426521656152
private theorem box36647_5_gram123_checked : box36647_5_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram123_run (by decide +kernel)

def box36647_5_gram121 : Tree 11 := .split 7 0x425121a661949154a46542659564 5 6 (132957403678015) box36647_5_gram122 box36647_5_gram123
private theorem box36647_5_gram121_checked : box36647_5_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram120_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram121_run box36647_5_gram121_left_eq box36647_5_gram121_right_eq box36647_5_gram122_checked box36647_5_gram123_checked

private def box36647_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram120_right.bind (run row36647Orientation.signs 5 0x21a66194915495644051))).map Grid.toRows)
private def box36647_5_gram124_run0 : Option (Grid 11) := box36647_5_gram124_run0Rows.map Grid.ofRows
private theorem box36647_5_gram124_run0_eq : (box36647_5_gram120_right.bind (run row36647Orientation.signs 5 0x21a66194915495644051)) = box36647_5_gram124_run0 := by decide +kernel

private theorem box36647_5_gram124_run : box36647_5_gram120_right.bind (run row36647Orientation.signs 5 0x21a66194915495644051) = box36647_5_gram124_run0 :=
  box36647_5_gram124_run0_eq

private def box36647_5_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram124_run0 0 0 5 6 (132957403678015) false).map Grid.toRows)
private def box36647_5_gram124_left : Option (Grid 11) := box36647_5_gram124_leftRows.map Grid.ofRows
private theorem box36647_5_gram124_left_eq : splitChild? row36647Orientation.signs box36647_5_gram124_run0 0 0 5 6 (132957403678015) false = box36647_5_gram124_left := by decide +kernel

private def box36647_5_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram124_run0 0 0 5 6 (132957403678015) true).map Grid.toRows)
private def box36647_5_gram124_right : Option (Grid 11) := box36647_5_gram124_rightRows.map Grid.ofRows
private theorem box36647_5_gram124_right_eq : splitChild? row36647Orientation.signs box36647_5_gram124_run0 0 0 5 6 (132957403678015) true = box36647_5_gram124_right := by decide +kernel

private def box36647_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram124_left.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a45264526152a0524251a465a265426521656152))).map Grid.toRows)
private def box36647_5_gram125_run0 : Option (Grid 11) := box36647_5_gram125_run0Rows.map Grid.ofRows
private theorem box36647_5_gram125_run0_eq : (box36647_5_gram124_left.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a45264526152a0524251a465a265426521656152)) = box36647_5_gram125_run0 := by decide +kernel

private def box36647_5_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram125_run0.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a4526452))).map Grid.toRows)
private def box36647_5_gram125_run8 : Option (Grid 11) := box36647_5_gram125_run8Rows.map Grid.ofRows
private theorem box36647_5_gram125_run8_eq : (box36647_5_gram125_run0.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a4526452)) = box36647_5_gram125_run8 := by decide +kernel

private def box36647_5_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram125_run8.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a6))).map Grid.toRows)
private def box36647_5_gram125_run16 : Option (Grid 11) := box36647_5_gram125_run16Rows.map Grid.ofRows
private theorem box36647_5_gram125_run16_eq : (box36647_5_gram125_run8.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a6)) = box36647_5_gram125_run16 := by decide +kernel

private def box36647_5_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram125_run16.bind (run row36647Orientation.signs 2 0x40a84085))).map Grid.toRows)
private def box36647_5_gram125_run24 : Option (Grid 11) := box36647_5_gram125_run24Rows.map Grid.ofRows
private theorem box36647_5_gram125_run24_eq : (box36647_5_gram125_run16.bind (run row36647Orientation.signs 2 0x40a84085)) = box36647_5_gram125_run24 := by decide +kernel

private theorem box36647_5_gram125_run : box36647_5_gram124_left.bind (run row36647Orientation.signs 26 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a45264526152a0524251a465a265426521656152) = box36647_5_gram125_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a45264526152a0524251a465a265426521656152 box36647_5_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a4526452 box36647_5_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40a84085a0848054408140518041a021502185a6 box36647_5_gram125_run16_eq (box36647_5_gram125_run24_eq)))

def box36647_5_gram125 : Tree 11 := .close 26 0x40a84085a0848054408140518041a021502185a681a6a16586a4869461542154a45264526152a0524251a465a265426521656152
private theorem box36647_5_gram125_checked : box36647_5_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram124_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram125_run (by decide +kernel)

private def box36647_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram124_right.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a4526452a052425182a621a6a465a2654265))).map Grid.toRows)
private def box36647_5_gram126_run0 : Option (Grid 11) := box36647_5_gram126_run0Rows.map Grid.ofRows
private theorem box36647_5_gram126_run0_eq : (box36647_5_gram124_right.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a4526452a052425182a621a6a465a2654265)) = box36647_5_gram126_run0 := by decide +kernel

private def box36647_5_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram126_run0.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a452))).map Grid.toRows)
private def box36647_5_gram126_run8 : Option (Grid 11) := box36647_5_gram126_run8Rows.map Grid.ofRows
private theorem box36647_5_gram126_run8_eq : (box36647_5_gram126_run0.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a452)) = box36647_5_gram126_run8 := by decide +kernel

private def box36647_5_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram126_run8.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a48694956491546154))).map Grid.toRows)
private def box36647_5_gram126_run16 : Option (Grid 11) := box36647_5_gram126_run16Rows.map Grid.ofRows
private theorem box36647_5_gram126_run16_eq : (box36647_5_gram126_run8.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a48694956491546154)) = box36647_5_gram126_run16 := by decide +kernel

private def box36647_5_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram126_run16.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a961506176518041))).map Grid.toRows)
private def box36647_5_gram126_run24 : Option (Grid 11) := box36647_5_gram126_run24Rows.map Grid.ofRows
private theorem box36647_5_gram126_run24_eq : (box36647_5_gram126_run16.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a99276985491546052a961506176518041)) = box36647_5_gram126_run24 := by decide +kernel

private def box36647_5_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram126_run24.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a9))).map Grid.toRows)
private def box36647_5_gram126_run32 : Option (Grid 11) := box36647_5_gram126_run32Rows.map Grid.ofRows
private theorem box36647_5_gram126_run32_eq : (box36647_5_gram126_run24.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a961a06180418120821082a9)) = box36647_5_gram126_run32 := by decide +kernel

private def box36647_5_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram126_run32.bind (run row36647Orientation.signs 2 0x40a8a498))).map Grid.toRows)
private def box36647_5_gram126_run40 : Option (Grid 11) := box36647_5_gram126_run40Rows.map Grid.ofRows
private theorem box36647_5_gram126_run40_eq : (box36647_5_gram126_run32.bind (run row36647Orientation.signs 2 0x40a8a498)) = box36647_5_gram126_run40 := by decide +kernel

private theorem box36647_5_gram126_run : box36647_5_gram124_right.bind (run row36647Orientation.signs 42 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a4526452a052425182a621a6a465a2654265) = box36647_5_gram126_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a4526452a052425182a621a6a465a2654265 box36647_5_gram126_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a452 box36647_5_gram126_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a48694956491546154 box36647_5_gram126_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a498a0844081a961a06180418120821082a99276985491546052a961506176518041 box36647_5_gram126_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a498a0844081a961a06180418120821082a9 box36647_5_gram126_run32_eq (box36647_5_gram126_run40_eq)))))

def box36647_5_gram126 : Tree 11 := .close 42 0x40a8a498a0844081a961a06180418120821082a99276985491546052a96150617651804185a681a6a16586a486949564915461546452615242514051502195642154a4526452a052425182a621a6a465a2654265
private theorem box36647_5_gram126_checked : box36647_5_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram124_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram126_run (by decide +kernel)

def box36647_5_gram124 : Tree 11 := .split 5 0x21a66194915495644051 5 6 (132957403678015) box36647_5_gram125 box36647_5_gram126
private theorem box36647_5_gram124_checked : box36647_5_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram120_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram124_run box36647_5_gram124_left_eq box36647_5_gram124_right_eq box36647_5_gram125_checked box36647_5_gram126_checked

def box36647_5_gram120 : Tree 11 := .split 3 0x42a6a2655062 4 5 (30814170640721) box36647_5_gram121 box36647_5_gram124
private theorem box36647_5_gram120_checked : box36647_5_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram120_run box36647_5_gram120_left_eq box36647_5_gram120_right_eq box36647_5_gram121_checked box36647_5_gram124_checked

def box36647_5_gram112 : Tree 11 := .split 6 0x619498649154a49686949564 5 6 (120189499548353) box36647_5_gram113 box36647_5_gram120
private theorem box36647_5_gram112_checked : box36647_5_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram111_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram112_run box36647_5_gram112_left_eq box36647_5_gram112_right_eq box36647_5_gram113_checked box36647_5_gram120_checked

private def box36647_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram111_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564))).map Grid.toRows)
private def box36647_5_gram127_run0 : Option (Grid 11) := box36647_5_gram127_run0Rows.map Grid.ofRows
private theorem box36647_5_gram127_run0_eq : (box36647_5_gram111_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564)) = box36647_5_gram127_run0 := by decide +kernel

private theorem box36647_5_gram127_run : box36647_5_gram111_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564) = box36647_5_gram127_run0 :=
  box36647_5_gram127_run0_eq

private def box36647_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram127_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram127_left : Option (Grid 11) := box36647_5_gram127_leftRows.map Grid.ofRows
private theorem box36647_5_gram127_left_eq : splitChild? row36647Orientation.signs box36647_5_gram127_run0 0 0 5 6 (120189499548353) false = box36647_5_gram127_left := by decide +kernel

private def box36647_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram127_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram127_right : Option (Grid 11) := box36647_5_gram127_rightRows.map Grid.ofRows
private theorem box36647_5_gram127_right_eq : splitChild? row36647Orientation.signs box36647_5_gram127_run0 0 0 5 6 (120189499548353) true = box36647_5_gram127_right := by decide +kernel

private def box36647_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram127_left.bind (run row36647Orientation.signs 7 0x6542425142a6a465a26521656152))).map Grid.toRows)
private def box36647_5_gram128_run0 : Option (Grid 11) := box36647_5_gram128_run0Rows.map Grid.ofRows
private theorem box36647_5_gram128_run0_eq : (box36647_5_gram127_left.bind (run row36647Orientation.signs 7 0x6542425142a6a465a26521656152)) = box36647_5_gram128_run0 := by decide +kernel

private theorem box36647_5_gram128_run : box36647_5_gram127_left.bind (run row36647Orientation.signs 7 0x6542425142a6a465a26521656152) = box36647_5_gram128_run0 :=
  box36647_5_gram128_run0_eq

def box36647_5_gram128 : Tree 11 := .close 7 0x6542425142a6a465a26521656152
private theorem box36647_5_gram128_checked : box36647_5_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram127_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram128_run (by decide +kernel)

private def box36647_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram127_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_5_gram129_run0 : Option (Grid 11) := box36647_5_gram129_run0Rows.map Grid.ofRows
private theorem box36647_5_gram129_run0_eq : (box36647_5_gram127_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_5_gram129_run0 := by decide +kernel

private theorem box36647_5_gram129_run : box36647_5_gram127_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_5_gram129_run0 :=
  box36647_5_gram129_run0_eq

def box36647_5_gram129 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_5_gram129_checked : box36647_5_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram127_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram129_run (by decide +kernel)

def box36647_5_gram127 : Tree 11 := .split 8 0x21a661949154615242a621a661949564 5 6 (120189499548353) box36647_5_gram128 box36647_5_gram129
private theorem box36647_5_gram127_checked : box36647_5_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram111_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram127_run box36647_5_gram127_left_eq box36647_5_gram127_right_eq box36647_5_gram128_checked box36647_5_gram129_checked

def box36647_5_gram111 : Tree 11 := .split 1 0x9154 4 6 (-171261116067001) box36647_5_gram112 box36647_5_gram127
private theorem box36647_5_gram111_checked : box36647_5_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram95_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram111_run box36647_5_gram111_left_eq box36647_5_gram111_right_eq box36647_5_gram112_checked box36647_5_gram127_checked

def box36647_5_gram95 : Tree 11 := .split 3 0x615221a5a265 4 5 (18046266511059) box36647_5_gram96 box36647_5_gram111
theorem box36647_5_gram95_checked : box36647_5_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram95_run box36647_5_gram95_left_eq box36647_5_gram95_right_eq box36647_5_gram96_checked box36647_5_gram111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
