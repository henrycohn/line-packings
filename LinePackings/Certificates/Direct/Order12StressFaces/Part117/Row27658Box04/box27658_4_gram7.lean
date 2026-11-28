module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_4_gram7_run : box27658_4_gram3_right.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram3_right :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram3_right

private def box27658_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram3_right 0 0 0 7 (41371205271068) false).map Grid.toRows)
private def box27658_4_gram7_left : Option (Grid 12) := box27658_4_gram7_leftRows.map Grid.ofRows
private theorem box27658_4_gram7_left_eq : splitChild? row27658Orientation.signs box27658_4_gram3_right 0 0 0 7 (41371205271068) false = box27658_4_gram7_left := by decide +kernel

private def box27658_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram3_right 0 0 0 7 (41371205271068) true).map Grid.toRows)
private def box27658_4_gram7_right : Option (Grid 12) := box27658_4_gram7_rightRows.map Grid.ofRows
private theorem box27658_4_gram7_right_eq : splitChild? row27658Orientation.signs box27658_4_gram3_right 0 0 0 7 (41371205271068) true = box27658_4_gram7_right := by decide +kernel

private def box27658_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram7_left.bind (run row27658Orientation.signs 5 0x51705073537071307320))).map Grid.toRows)
private def box27658_4_gram8_run0 : Option (Grid 12) := box27658_4_gram8_run0Rows.map Grid.ofRows
private theorem box27658_4_gram8_run0_eq : (box27658_4_gram7_left.bind (run row27658Orientation.signs 5 0x51705073537071307320)) = box27658_4_gram8_run0 := by decide +kernel

private theorem box27658_4_gram8_run : box27658_4_gram7_left.bind (run row27658Orientation.signs 5 0x51705073537071307320) = box27658_4_gram8_run0 :=
  box27658_4_gram8_run0_eq

def box27658_4_gram8 : Tree 12 := .close 5 0x51705073537071307320
private theorem box27658_4_gram8_checked : box27658_4_gram8.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram8_run (by decide +kernel)

private def box27658_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram7_right.bind (run row27658Orientation.signs 4 0x3210213091743270))).map Grid.toRows)
private def box27658_4_gram9_run0 : Option (Grid 12) := box27658_4_gram9_run0Rows.map Grid.ofRows
private theorem box27658_4_gram9_run0_eq : (box27658_4_gram7_right.bind (run row27658Orientation.signs 4 0x3210213091743270)) = box27658_4_gram9_run0 := by decide +kernel

private theorem box27658_4_gram9_run : box27658_4_gram7_right.bind (run row27658Orientation.signs 4 0x3210213091743270) = box27658_4_gram9_run0 :=
  box27658_4_gram9_run0_eq

private def box27658_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram9_run0 0 0 1 7 (-121485072722942) false).map Grid.toRows)
private def box27658_4_gram9_left : Option (Grid 12) := box27658_4_gram9_leftRows.map Grid.ofRows
private theorem box27658_4_gram9_left_eq : splitChild? row27658Orientation.signs box27658_4_gram9_run0 0 0 1 7 (-121485072722942) false = box27658_4_gram9_left := by decide +kernel

private def box27658_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram9_run0 0 0 1 7 (-121485072722942) true).map Grid.toRows)
private def box27658_4_gram9_right : Option (Grid 12) := box27658_4_gram9_rightRows.map Grid.ofRows
private theorem box27658_4_gram9_right_eq : splitChild? row27658Orientation.signs box27658_4_gram9_run0 0 0 1 7 (-121485072722942) true = box27658_4_gram9_right := by decide +kernel

private def box27658_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram9_left.bind (run row27658Orientation.signs 9 0xb083b384a451435091748073547182718071))).map Grid.toRows)
private def box27658_4_gram10_run0 : Option (Grid 12) := box27658_4_gram10_run0Rows.map Grid.ofRows
private theorem box27658_4_gram10_run0_eq : (box27658_4_gram9_left.bind (run row27658Orientation.signs 9 0xb083b384a451435091748073547182718071)) = box27658_4_gram10_run0 := by decide +kernel

private theorem box27658_4_gram10_run : box27658_4_gram9_left.bind (run row27658Orientation.signs 9 0xb083b384a451435091748073547182718071) = box27658_4_gram10_run0 :=
  box27658_4_gram10_run0_eq

private def box27658_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram10_run0 0 0 0 7 (53104337942647) false).map Grid.toRows)
private def box27658_4_gram10_left : Option (Grid 12) := box27658_4_gram10_leftRows.map Grid.ofRows
private theorem box27658_4_gram10_left_eq : splitChild? row27658Orientation.signs box27658_4_gram10_run0 0 0 0 7 (53104337942647) false = box27658_4_gram10_left := by decide +kernel

private def box27658_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram10_run0 0 0 0 7 (53104337942647) true).map Grid.toRows)
private def box27658_4_gram10_right : Option (Grid 12) := box27658_4_gram10_rightRows.map Grid.ofRows
private theorem box27658_4_gram10_right_eq : splitChild? row27658Orientation.signs box27658_4_gram10_run0 0 0 0 7 (53104337942647) true = box27658_4_gram10_right := by decide +kernel

private def box27658_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram10_left.bind (run row27658Orientation.signs 32 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b2904370927073509740954021303210b184b084b1935273907340515021917073509740213053103210b38490738073507150214370735097402130507386724071532132707320))).map Grid.toRows)
private def box27658_4_gram11_run0 : Option (Grid 12) := box27658_4_gram11_run0Rows.map Grid.ofRows
private theorem box27658_4_gram11_run0_eq : (box27658_4_gram10_left.bind (run row27658Orientation.signs 32 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b2904370927073509740954021303210b184b084b1935273907340515021917073509740213053103210b38490738073507150214370735097402130507386724071532132707320)) = box27658_4_gram11_run0 := by decide +kernel

private def box27658_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram11_run0.bind (run row27658Orientation.signs 32 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b290437092707350))).map Grid.toRows)
private def box27658_4_gram11_run32 : Option (Grid 12) := box27658_4_gram11_run32Rows.map Grid.ofRows
private theorem box27658_4_gram11_run32_eq : (box27658_4_gram11_run0.bind (run row27658Orientation.signs 32 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b290437092707350)) = box27658_4_gram11_run32 := by decide +kernel

private def box27658_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram11_run32.bind (run row27658Orientation.signs 29 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a4507350))).map Grid.toRows)
private def box27658_4_gram11_run64 : Option (Grid 12) := box27658_4_gram11_run64Rows.map Grid.ofRows
private theorem box27658_4_gram11_run64_eq : (box27658_4_gram11_run32.bind (run row27658Orientation.signs 29 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a4507350)) = box27658_4_gram11_run64 := by decide +kernel

private theorem box27658_4_gram11_run : box27658_4_gram10_left.bind (run row27658Orientation.signs 93 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b2904370927073509740954021303210b184b084b1935273907340515021917073509740213053103210b38490738073507150214370735097402130507386724071532132707320) = box27658_4_gram11_run64 :=
  run_from_eq row27658Orientation.signs 32 61 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b2904370927073509740954021303210b184b084b1935273907340515021917073509740213053103210b38490738073507150214370735097402130507386724071532132707320 box27658_4_gram11_run0_eq (run_from_eq row27658Orientation.signs 32 29 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b290437092707350 box27658_4_gram11_run32_eq (box27658_4_gram11_run64_eq))

private def box27658_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram11_run64 0 0 1 7 (-130381554043788) false).map Grid.toRows)
private def box27658_4_gram11_left : Option (Grid 12) := box27658_4_gram11_leftRows.map Grid.ofRows
private theorem box27658_4_gram11_left_eq : splitChild? row27658Orientation.signs box27658_4_gram11_run64 0 0 1 7 (-130381554043788) false = box27658_4_gram11_left := by decide +kernel

private def box27658_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram11_run64 0 0 1 7 (-130381554043788) true).map Grid.toRows)
private def box27658_4_gram11_right : Option (Grid 12) := box27658_4_gram11_rightRows.map Grid.ofRows
private theorem box27658_4_gram11_right_eq : splitChild? row27658Orientation.signs box27658_4_gram11_run64 0 0 1 7 (-130381554043788) true = box27658_4_gram11_right := by decide +kernel

private def box27658_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram11_left.bind (run row27658Orientation.signs 32 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a1756453a95298709270427098409740b5409540431065baa796a296425140518541b6218521a950b54095405310b296b0845471437182715271807150714071b621))).map Grid.toRows)
private def box27658_4_gram12_run0 : Option (Grid 12) := box27658_4_gram12_run0Rows.map Grid.ofRows
private theorem box27658_4_gram12_run0_eq : (box27658_4_gram11_left.bind (run row27658Orientation.signs 32 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a1756453a95298709270427098409740b5409540431065baa796a296425140518541b6218521a950b54095405310b296b0845471437182715271807150714071b621)) = box27658_4_gram12_run0 := by decide +kernel

private def box27658_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram12_run0.bind (run row27658Orientation.signs 18 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a175))).map Grid.toRows)
private def box27658_4_gram12_run32 : Option (Grid 12) := box27658_4_gram12_run32Rows.map Grid.ofRows
private theorem box27658_4_gram12_run32_eq : (box27658_4_gram12_run0.bind (run row27658Orientation.signs 18 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a175)) = box27658_4_gram12_run32 := by decide +kernel

private theorem box27658_4_gram12_run : box27658_4_gram11_left.bind (run row27658Orientation.signs 50 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a1756453a95298709270427098409740b5409540431065baa796a296425140518541b6218521a950b54095405310b296b0845471437182715271807150714071b621) = box27658_4_gram12_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a1756453a95298709270427098409740b5409540431065baa796a296425140518541b6218521a950b54095405310b296b0845471437182715271807150714071b621 box27658_4_gram12_run0_eq (box27658_4_gram12_run32_eq)

def box27658_4_gram12 : Tree 12 := .close 50 0x81a6a18686a5a175a8b4a45265326132a261a821862165baa8b96397a796a496a296a1756453a95298709270427098409740b5409540431065baa796a296425140518541b6218521a950b54095405310b296b0845471437182715271807150714071b621
private theorem box27658_4_gram12_checked : box27658_4_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram12_run (by decide +kernel)

private def box27658_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram11_right.bind (run row27658Orientation.signs 32 0xa065a0b4b0a46094b08465a3a352a0526532a26140518470a450a35021305310521063976097a175a0b4b0848073a763a352a052763261325471527150714071a321532132707310))).map Grid.toRows)
private def box27658_4_gram13_run0 : Option (Grid 12) := box27658_4_gram13_run0Rows.map Grid.ofRows
private theorem box27658_4_gram13_run0_eq : (box27658_4_gram11_right.bind (run row27658Orientation.signs 32 0xa065a0b4b0a46094b08465a3a352a0526532a26140518470a450a35021305310521063976097a175a0b4b0848073a763a352a052763261325471527150714071a321532132707310)) = box27658_4_gram13_run0 := by decide +kernel

private def box27658_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram13_run0.bind (run row27658Orientation.signs 4 0xa065a0b4b0a46094))).map Grid.toRows)
private def box27658_4_gram13_run32 : Option (Grid 12) := box27658_4_gram13_run32Rows.map Grid.ofRows
private theorem box27658_4_gram13_run32_eq : (box27658_4_gram13_run0.bind (run row27658Orientation.signs 4 0xa065a0b4b0a46094)) = box27658_4_gram13_run32 := by decide +kernel

private theorem box27658_4_gram13_run : box27658_4_gram11_right.bind (run row27658Orientation.signs 36 0xa065a0b4b0a46094b08465a3a352a0526532a26140518470a450a35021305310521063976097a175a0b4b0848073a763a352a052763261325471527150714071a321532132707310) = box27658_4_gram13_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xa065a0b4b0a46094b08465a3a352a0526532a26140518470a450a35021305310521063976097a175a0b4b0848073a763a352a052763261325471527150714071a321532132707310 box27658_4_gram13_run0_eq (box27658_4_gram13_run32_eq)

def box27658_4_gram13 : Tree 12 := .close 36 0xa065a0b4b0a46094b08465a3a352a0526532a26140518470a450a35021305310521063976097a175a0b4b0848073a763a352a052763261325471527150714071a321532132707310
private theorem box27658_4_gram13_checked : box27658_4_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram13_run (by decide +kernel)

def box27658_4_gram11 : Tree 12 := .split 93 0xa296a175a796a49676329270a95021303210a3b964976397907376326132b281a351532195706397a17576326397a79676325270a950a45073509740213032106397b38495739073a05276325021957073509740213032106397907376324051502173509740213032106397907376325021b2904370927073509740954021303210b184b084b1935273907340515021917073509740213053103210b38490738073507150214370735097402130507386724071532132707320 1 7 (-130381554043788) box27658_4_gram12 box27658_4_gram13
private theorem box27658_4_gram11_checked : box27658_4_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram11_run box27658_4_gram11_left_eq box27658_4_gram11_right_eq box27658_4_gram12_checked box27658_4_gram13_checked

private def box27658_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram10_right.bind (run row27658Orientation.signs 7 0x6120807360735073763280717310))).map Grid.toRows)
private def box27658_4_gram14_run0 : Option (Grid 12) := box27658_4_gram14_run0Rows.map Grid.ofRows
private theorem box27658_4_gram14_run0_eq : (box27658_4_gram10_right.bind (run row27658Orientation.signs 7 0x6120807360735073763280717310)) = box27658_4_gram14_run0 := by decide +kernel

private theorem box27658_4_gram14_run : box27658_4_gram10_right.bind (run row27658Orientation.signs 7 0x6120807360735073763280717310) = box27658_4_gram14_run0 :=
  box27658_4_gram14_run0_eq

private def box27658_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram14_run0 0 0 1 7 (-130381554043788) false).map Grid.toRows)
private def box27658_4_gram14_left : Option (Grid 12) := box27658_4_gram14_leftRows.map Grid.ofRows
private theorem box27658_4_gram14_left_eq : splitChild? row27658Orientation.signs box27658_4_gram14_run0 0 0 1 7 (-130381554043788) false = box27658_4_gram14_left := by decide +kernel

private def box27658_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram14_run0 0 0 1 7 (-130381554043788) true).map Grid.toRows)
private def box27658_4_gram14_right : Option (Grid 12) := box27658_4_gram14_rightRows.map Grid.ofRows
private theorem box27658_4_gram14_right_eq : splitChild? row27658Orientation.signs box27658_4_gram14_run0 0 0 1 7 (-130381554043788) true = box27658_4_gram14_right := by decide +kernel

private def box27658_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram14_left.bind (run row27658Orientation.signs 32 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790437092709740b5406397b08490737632534140314370974040314370b184b193907340514031502197402130b384917361738073547143718271807132707310))).map Grid.toRows)
private def box27658_4_gram15_run0 : Option (Grid 12) := box27658_4_gram15_run0Rows.map Grid.ofRows
private theorem box27658_4_gram15_run0_eq : (box27658_4_gram14_left.bind (run row27658Orientation.signs 32 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790437092709740b5406397b08490737632534140314370974040314370b184b193907340514031502197402130b384917361738073547143718271807132707310)) = box27658_4_gram15_run0 := by decide +kernel

private def box27658_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram15_run0.bind (run row27658Orientation.signs 31 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790))).map Grid.toRows)
private def box27658_4_gram15_run32 : Option (Grid 12) := box27658_4_gram15_run32Rows.map Grid.ofRows
private theorem box27658_4_gram15_run32_eq : (box27658_4_gram15_run0.bind (run row27658Orientation.signs 31 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790)) = box27658_4_gram15_run32 := by decide +kernel

private theorem box27658_4_gram15_run : box27658_4_gram14_left.bind (run row27658Orientation.signs 63 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790437092709740b5406397b08490737632534140314370974040314370b184b193907340514031502197402130b384917361738073547143718271807132707310) = box27658_4_gram15_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790437092709740b5406397b08490737632534140314370974040314370b184b193907340514031502197402130b384917361738073547143718271807132707310 box27658_4_gram15_run0_eq (box27658_4_gram15_run32_eq)

private def box27658_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram15_run32 0 0 0 7 (58970904278436) false).map Grid.toRows)
private def box27658_4_gram15_left : Option (Grid 12) := box27658_4_gram15_leftRows.map Grid.ofRows
private theorem box27658_4_gram15_left_eq : splitChild? row27658Orientation.signs box27658_4_gram15_run32 0 0 0 7 (58970904278436) false = box27658_4_gram15_left := by decide +kernel

private def box27658_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram15_run32 0 0 0 7 (58970904278436) true).map Grid.toRows)
private def box27658_4_gram15_right : Option (Grid 12) := box27658_4_gram15_rightRows.map Grid.ofRows
private theorem box27658_4_gram15_right_eq : splitChild? row27658Orientation.signs box27658_4_gram15_run32 0 0 0 7 (58970904278436) true = box27658_4_gram15_right := by decide +kernel

private def box27658_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram15_left.bind (run row27658Orientation.signs 32 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b26153414031b621437091709740b540954065ba6397b6a5b08491746573527390738073b15276326132b28152715071405153414031b621502143703270217097407310))).map Grid.toRows)
private def box27658_4_gram16_run0 : Option (Grid 12) := box27658_4_gram16_run0Rows.map Grid.ofRows
private theorem box27658_4_gram16_run0_eq : (box27658_4_gram15_left.bind (run row27658Orientation.signs 32 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b26153414031b621437091709740b540954065ba6397b6a5b08491746573527390738073b15276326132b28152715071405153414031b621502143703270217097407310)) = box27658_4_gram16_run0 := by decide +kernel

private def box27658_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram16_run0.bind (run row27658Orientation.signs 32 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b2615341))).map Grid.toRows)
private def box27658_4_gram16_run32 : Option (Grid 12) := box27658_4_gram16_run32Rows.map Grid.ofRows
private theorem box27658_4_gram16_run32_eq : (box27658_4_gram16_run0.bind (run row27658Orientation.signs 32 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b2615341)) = box27658_4_gram16_run32 := by decide +kernel

private theorem box27658_4_gram16_run : box27658_4_gram15_left.bind (run row27658Orientation.signs 64 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b26153414031b621437091709740b540954065ba6397b6a5b08491746573527390738073b15276326132b28152715071405153414031b621502143703270217097407310) = box27658_4_gram16_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b26153414031b621437091709740b540954065ba6397b6a5b08491746573527390738073b15276326132b28152715071405153414031b621502143703270217097407310 box27658_4_gram16_run0_eq (box27658_4_gram16_run32_eq)

def box27658_4_gram16 : Tree 12 := .close 64 0xb65353b2b5a2b3a2a352b532a2b1b281b261a2615341437065baa3b96397a9b6b6a5a165b593b1939573657352737653b352b152615276326132b281b26153414031b621437091709740b540954065ba6397b6a5b08491746573527390738073b15276326132b28152715071405153414031b621502143703270217097407310
private theorem box27658_4_gram16_checked : box27658_4_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram16_run (by decide +kernel)

private def box27658_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram15_right.bind (run row27658Orientation.signs 20 0x65a36573a3527632a3212130a3b96397a9b6b6a5a265a165b3846573527376325341437032707310))).map Grid.toRows)
private def box27658_4_gram17_run0 : Option (Grid 12) := box27658_4_gram17_run0Rows.map Grid.ofRows
private theorem box27658_4_gram17_run0_eq : (box27658_4_gram15_right.bind (run row27658Orientation.signs 20 0x65a36573a3527632a3212130a3b96397a9b6b6a5a265a165b3846573527376325341437032707310)) = box27658_4_gram17_run0 := by decide +kernel

private theorem box27658_4_gram17_run : box27658_4_gram15_right.bind (run row27658Orientation.signs 20 0x65a36573a3527632a3212130a3b96397a9b6b6a5a265a165b3846573527376325341437032707310) = box27658_4_gram17_run0 :=
  box27658_4_gram17_run0_eq

def box27658_4_gram17 : Tree 12 := .close 20 0x65a36573a3527632a3212130a3b96397a9b6b6a5a265a165b3846573527376325341437032707310
private theorem box27658_4_gram17_checked : box27658_4_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram17_run (by decide +kernel)

def box27658_4_gram15 : Tree 12 := .split 63 0x65ba6397b296b6a5657376326132b62165ba639776326132b281b6216397b17576326132b281b7909740b5406397b287b175b0849073507376324031b790437092709740b5406397b08490737632534140314370974040314370b184b193907340514031502197402130b384917361738073547143718271807132707310 0 7 (58970904278436) box27658_4_gram16 box27658_4_gram17
private theorem box27658_4_gram15_checked : box27658_4_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram15_run box27658_4_gram15_left_eq box27658_4_gram15_right_eq box27658_4_gram16_checked box27658_4_gram17_checked

private def box27658_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram14_right.bind (run row27658Orientation.signs 28 0xa2969270a950907397409540b184b1939073b290927091709740b540b384b084907342514051854143509740a05254715071407150212170))).map Grid.toRows)
private def box27658_4_gram18_run0 : Option (Grid 12) := box27658_4_gram18_run0Rows.map Grid.ofRows
private theorem box27658_4_gram18_run0_eq : (box27658_4_gram14_right.bind (run row27658Orientation.signs 28 0xa2969270a950907397409540b184b1939073b290927091709740b540b384b084907342514051854143509740a05254715071407150212170)) = box27658_4_gram18_run0 := by decide +kernel

private theorem box27658_4_gram18_run : box27658_4_gram14_right.bind (run row27658Orientation.signs 28 0xa2969270a950907397409540b184b1939073b290927091709740b540b384b084907342514051854143509740a05254715071407150212170) = box27658_4_gram18_run0 :=
  box27658_4_gram18_run0_eq

private def box27658_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram18_run0 0 0 0 7 (58970904278436) false).map Grid.toRows)
private def box27658_4_gram18_left : Option (Grid 12) := box27658_4_gram18_leftRows.map Grid.ofRows
private theorem box27658_4_gram18_left_eq : splitChild? row27658Orientation.signs box27658_4_gram18_run0 0 0 0 7 (58970904278436) false = box27658_4_gram18_left := by decide +kernel

private def box27658_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram18_run0 0 0 0 7 (58970904278436) true).map Grid.toRows)
private def box27658_4_gram18_right : Option (Grid 12) := box27658_4_gram18_rightRows.map Grid.ofRows
private theorem box27658_4_gram18_right_eq : splitChild? row27658Orientation.signs box27658_4_gram18_run0 0 0 0 7 (58970904278436) true = box27658_4_gram18_right := by decide +kernel

private def box27658_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram18_left.bind (run row27658Orientation.signs 27 0x21baa296b284b1848193a952a152b281987084709270827042709170984097409540a296907380735271507140719270217097407310))).map Grid.toRows)
private def box27658_4_gram19_run0 : Option (Grid 12) := box27658_4_gram19_run0Rows.map Grid.ofRows
private theorem box27658_4_gram19_run0_eq : (box27658_4_gram18_left.bind (run row27658Orientation.signs 27 0x21baa296b284b1848193a952a152b281987084709270827042709170984097409540a296907380735271507140719270217097407310)) = box27658_4_gram19_run0 := by decide +kernel

private theorem box27658_4_gram19_run : box27658_4_gram18_left.bind (run row27658Orientation.signs 27 0x21baa296b284b1848193a952a152b281987084709270827042709170984097409540a296907380735271507140719270217097407310) = box27658_4_gram19_run0 :=
  box27658_4_gram19_run0_eq

def box27658_4_gram19 : Tree 12 := .close 27 0x21baa296b284b1848193a952a152b281987084709270827042709170984097409540a296907380735271507140719270217097407310
private theorem box27658_4_gram19_checked : box27658_4_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram19_run (by decide +kernel)

private def box27658_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram18_right.bind (run row27658Orientation.signs 32 0x3285326585b452b465a3b593b253b5a2b352a3526532b2a1b281a3b96397a296b2a5a952b152a1527632b2819270974095406397a296b2a5b38490737632527153415021437092703270217097407310))).map Grid.toRows)
private def box27658_4_gram20_run0 : Option (Grid 12) := box27658_4_gram20_run0Rows.map Grid.ofRows
private theorem box27658_4_gram20_run0_eq : (box27658_4_gram18_right.bind (run row27658Orientation.signs 32 0x3285326585b452b465a3b593b253b5a2b352a3526532b2a1b281a3b96397a296b2a5a952b152a1527632b2819270974095406397a296b2a5b38490737632527153415021437092703270217097407310)) = box27658_4_gram20_run0 := by decide +kernel

private def box27658_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram20_run0.bind (run row27658Orientation.signs 8 0x3285326585b452b465a3b593b253b5a2))).map Grid.toRows)
private def box27658_4_gram20_run32 : Option (Grid 12) := box27658_4_gram20_run32Rows.map Grid.ofRows
private theorem box27658_4_gram20_run32_eq : (box27658_4_gram20_run0.bind (run row27658Orientation.signs 8 0x3285326585b452b465a3b593b253b5a2)) = box27658_4_gram20_run32 := by decide +kernel

private theorem box27658_4_gram20_run : box27658_4_gram18_right.bind (run row27658Orientation.signs 40 0x3285326585b452b465a3b593b253b5a2b352a3526532b2a1b281a3b96397a296b2a5a952b152a1527632b2819270974095406397a296b2a5b38490737632527153415021437092703270217097407310) = box27658_4_gram20_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x3285326585b452b465a3b593b253b5a2b352a3526532b2a1b281a3b96397a296b2a5a952b152a1527632b2819270974095406397a296b2a5b38490737632527153415021437092703270217097407310 box27658_4_gram20_run0_eq (box27658_4_gram20_run32_eq)

def box27658_4_gram20 : Tree 12 := .close 40 0x3285326585b452b465a3b593b253b5a2b352a3526532b2a1b281a3b96397a296b2a5a952b152a1527632b2819270974095406397a296b2a5b38490737632527153415021437092703270217097407310
private theorem box27658_4_gram20_checked : box27658_4_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram20_run (by decide +kernel)

def box27658_4_gram18 : Tree 12 := .split 28 0xa2969270a950907397409540b184b1939073b290927091709740b540b384b084907342514051854143509740a05254715071407150212170 0 7 (58970904278436) box27658_4_gram19 box27658_4_gram20
private theorem box27658_4_gram18_checked : box27658_4_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram18_run box27658_4_gram18_left_eq box27658_4_gram18_right_eq box27658_4_gram19_checked box27658_4_gram20_checked

def box27658_4_gram14 : Tree 12 := .split 7 0x6120807360735073763280717310 1 7 (-130381554043788) box27658_4_gram15 box27658_4_gram18
private theorem box27658_4_gram14_checked : box27658_4_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram14_run box27658_4_gram14_left_eq box27658_4_gram14_right_eq box27658_4_gram15_checked box27658_4_gram18_checked

def box27658_4_gram10 : Tree 12 := .split 9 0xb083b384a451435091748073547182718071 0 7 (53104337942647) box27658_4_gram11 box27658_4_gram14
private theorem box27658_4_gram10_checked : box27658_4_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram10_run box27658_4_gram10_left_eq box27658_4_gram10_right_eq box27658_4_gram11_checked box27658_4_gram14_checked

private def box27658_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram9_right.bind (run row27658Orientation.signs 12 0x213061977632974032104051507121305074547132707310))).map Grid.toRows)
private def box27658_4_gram21_run0 : Option (Grid 12) := box27658_4_gram21_run0Rows.map Grid.ofRows
private theorem box27658_4_gram21_run0_eq : (box27658_4_gram9_right.bind (run row27658Orientation.signs 12 0x213061977632974032104051507121305074547132707310)) = box27658_4_gram21_run0 := by decide +kernel

private theorem box27658_4_gram21_run : box27658_4_gram9_right.bind (run row27658Orientation.signs 12 0x213061977632974032104051507121305074547132707310) = box27658_4_gram21_run0 :=
  box27658_4_gram21_run0_eq

private def box27658_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram21_run0 0 0 0 7 (53242904523786) false).map Grid.toRows)
private def box27658_4_gram21_left : Option (Grid 12) := box27658_4_gram21_leftRows.map Grid.ofRows
private theorem box27658_4_gram21_left_eq : splitChild? row27658Orientation.signs box27658_4_gram21_run0 0 0 0 7 (53242904523786) false = box27658_4_gram21_left := by decide +kernel

private def box27658_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram21_run0 0 0 0 7 (53242904523786) true).map Grid.toRows)
private def box27658_4_gram21_right : Option (Grid 12) := box27658_4_gram21_rightRows.map Grid.ofRows
private theorem box27658_4_gram21_right_eq : splitChild? row27658Orientation.signs box27658_4_gram21_run0 0 0 0 7 (53242904523786) true = box27658_4_gram21_right := by decide +kernel

private def box27658_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram21_left.bind (run row27658Orientation.signs 1 0x5170))).map Grid.toRows)
private def box27658_4_gram22_run0 : Option (Grid 12) := box27658_4_gram22_run0Rows.map Grid.ofRows
private theorem box27658_4_gram22_run0_eq : (box27658_4_gram21_left.bind (run row27658Orientation.signs 1 0x5170)) = box27658_4_gram22_run0 := by decide +kernel

private theorem box27658_4_gram22_run : box27658_4_gram21_left.bind (run row27658Orientation.signs 1 0x5170) = box27658_4_gram22_run0 :=
  box27658_4_gram22_run0_eq

def box27658_4_gram22 : Tree 12 := .close 1 0x5170
private theorem box27658_4_gram22_checked : box27658_4_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram22_run (by decide +kernel)

private def box27658_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram21_right.bind (run row27658Orientation.signs 32 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b5402130732032106097b0a5b184b084819390738073a0527632b290987084709740b540213073203210b084b0839073807380715021327091702170732073103210))).map Grid.toRows)
private def box27658_4_gram23_run0 : Option (Grid 12) := box27658_4_gram23_run0Rows.map Grid.ofRows
private theorem box27658_4_gram23_run0_eq : (box27658_4_gram21_right.bind (run row27658Orientation.signs 32 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b5402130732032106097b0a5b184b084819390738073a0527632b290987084709740b540213073203210b084b0839073807380715021327091702170732073103210)) = box27658_4_gram23_run0 := by decide +kernel

private def box27658_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram23_run0.bind (run row27658Orientation.signs 32 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b540))).map Grid.toRows)
private def box27658_4_gram23_run32 : Option (Grid 12) := box27658_4_gram23_run32Rows.map Grid.ofRows
private theorem box27658_4_gram23_run32_eq : (box27658_4_gram23_run0.bind (run row27658Orientation.signs 32 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b540)) = box27658_4_gram23_run32 := by decide +kernel

private def box27658_4_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram23_run32.bind (run row27658Orientation.signs 32 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b2815271))).map Grid.toRows)
private def box27658_4_gram23_run64 : Option (Grid 12) := box27658_4_gram23_run64Rows.map Grid.ofRows
private theorem box27658_4_gram23_run64_eq : (box27658_4_gram23_run32.bind (run row27658Orientation.signs 32 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b2815271)) = box27658_4_gram23_run64 := by decide +kernel

private def box27658_4_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram23_run64.bind (run row27658Orientation.signs 6 0x6521213065ba5297b587b5a6))).map Grid.toRows)
private def box27658_4_gram23_run96 : Option (Grid 12) := box27658_4_gram23_run96Rows.map Grid.ofRows
private theorem box27658_4_gram23_run96_eq : (box27658_4_gram23_run64.bind (run row27658Orientation.signs 6 0x6521213065ba5297b587b5a6)) = box27658_4_gram23_run96 := by decide +kernel

private theorem box27658_4_gram23_run : box27658_4_gram21_right.bind (run row27658Orientation.signs 102 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b5402130732032106097b0a5b184b084819390738073a0527632b290987084709740b540213073203210b084b0839073807380715021327091702170732073103210) = box27658_4_gram23_run96 :=
  run_from_eq row27658Orientation.signs 32 70 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b5402130732032106097b0a5b184b084819390738073a0527632b290987084709740b540213073203210b084b0839073807380715021327091702170732073103210 box27658_4_gram23_run0_eq (run_from_eq row27658Orientation.signs 32 38 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b540 box27658_4_gram23_run32_eq (run_from_eq row27658Orientation.signs 32 6 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b2815271 box27658_4_gram23_run64_eq (box27658_4_gram23_run96_eq)))

def box27658_4_gram23 : Tree 12 := .close 102 0x6521213065ba5297b587b5a6b7969576b6a561759265856376539562635276326532b621862182709740b5409540321065ba86b9b296b6a5b0a5b18490738073b152615265326132b28152718541b62198708470927082709740b540213073205310321065bab296b0a5b184b0848193907380736132b2815021b690847092708270b1709170b7409740b5402130732032106097b0a5b184b084819390738073a0527632b290987084709740b540213073203210b084b0839073807380715021327091702170732073103210
private theorem box27658_4_gram23_checked : box27658_4_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram23_run (by decide +kernel)

def box27658_4_gram21 : Tree 12 := .split 12 0x213061977632974032104051507121305074547132707310 0 7 (53242904523786) box27658_4_gram22 box27658_4_gram23
private theorem box27658_4_gram21_checked : box27658_4_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram21_run box27658_4_gram21_left_eq box27658_4_gram21_right_eq box27658_4_gram22_checked box27658_4_gram23_checked

def box27658_4_gram9 : Tree 12 := .split 4 0x3210213091743270 1 7 (-121485072722942) box27658_4_gram10 box27658_4_gram21
private theorem box27658_4_gram9_checked : box27658_4_gram9.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram9_run box27658_4_gram9_left_eq box27658_4_gram9_right_eq box27658_4_gram10_checked box27658_4_gram21_checked

def box27658_4_gram7 : Tree 12 := .split 0 0x0 0 7 (41371205271068) box27658_4_gram8 box27658_4_gram9
theorem box27658_4_gram7_checked : box27658_4_gram7.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram7_run box27658_4_gram7_left_eq box27658_4_gram7_right_eq box27658_4_gram8_checked box27658_4_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
