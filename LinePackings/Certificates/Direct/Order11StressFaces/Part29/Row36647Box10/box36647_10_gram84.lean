module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_10_gram84_run0 : Option (Grid 11) := box36647_10_gram84_run0Rows.map Grid.ofRows
private theorem box36647_10_gram84_run0_eq : (box36647_10_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_10_gram84_run0 := by decide +kernel

private theorem box36647_10_gram84_run : box36647_10_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_10_gram84_run0 :=
  box36647_10_gram84_run0_eq

private def box36647_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram84_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram84_left : Option (Grid 11) := box36647_10_gram84_leftRows.map Grid.ofRows
private theorem box36647_10_gram84_left_eq : splitChild? row36647Orientation.signs box36647_10_gram84_run0 0 0 5 6 (48642364048420) false = box36647_10_gram84_left := by decide +kernel

private def box36647_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram84_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram84_right : Option (Grid 11) := box36647_10_gram84_rightRows.map Grid.ofRows
private theorem box36647_10_gram84_right_eq : splitChild? row36647Orientation.signs box36647_10_gram84_run0 0 0 5 6 (48642364048420) true = box36647_10_gram84_right := by decide +kernel

private def box36647_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram84_left.bind (run row36647Orientation.signs 8 0x86a5856465a286a5a2652165856465a286a5a2656194915465a261a5a26595648564))).map Grid.toRows)
private def box36647_10_gram85_run0 : Option (Grid 11) := box36647_10_gram85_run0Rows.map Grid.ofRows
private theorem box36647_10_gram85_run0_eq : (box36647_10_gram84_left.bind (run row36647Orientation.signs 8 0x86a5856465a286a5a2652165856465a286a5a2656194915465a261a5a26595648564)) = box36647_10_gram85_run0 := by decide +kernel

private def box36647_10_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram85_run0.bind (run row36647Orientation.signs 8 0x86a5856465a286a5a2652165856465a286a5))).map Grid.toRows)
private def box36647_10_gram85_run8 : Option (Grid 11) := box36647_10_gram85_run8Rows.map Grid.ofRows
private theorem box36647_10_gram85_run8_eq : (box36647_10_gram85_run0.bind (run row36647Orientation.signs 8 0x86a5856465a286a5a2652165856465a286a5)) = box36647_10_gram85_run8 := by decide +kernel

private def box36647_10_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram85_run8.bind (run row36647Orientation.signs 1 0x86a5))).map Grid.toRows)
private def box36647_10_gram85_run16 : Option (Grid 11) := box36647_10_gram85_run16Rows.map Grid.ofRows
private theorem box36647_10_gram85_run16_eq : (box36647_10_gram85_run8.bind (run row36647Orientation.signs 1 0x86a5)) = box36647_10_gram85_run16 := by decide +kernel

private theorem box36647_10_gram85_run : box36647_10_gram84_left.bind (run row36647Orientation.signs 17 0x86a5856465a286a5a2652165856465a286a5a2656194915465a261a5a26595648564) = box36647_10_gram85_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x86a5856465a286a5a2652165856465a286a5a2656194915465a261a5a26595648564 box36647_10_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x86a5856465a286a5a2652165856465a286a5 box36647_10_gram85_run8_eq (box36647_10_gram85_run16_eq))

private def box36647_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram85_run16 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram85_left : Option (Grid 11) := box36647_10_gram85_leftRows.map Grid.ofRows
private theorem box36647_10_gram85_left_eq : splitChild? row36647Orientation.signs box36647_10_gram85_run16 0 0 4 6 (-123794306852361) false = box36647_10_gram85_left := by decide +kernel

private def box36647_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram85_run16 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram85_right : Option (Grid 11) := box36647_10_gram85_rightRows.map Grid.ofRows
private theorem box36647_10_gram85_right_eq : splitChild? row36647Orientation.signs box36647_10_gram85_run16 0 0 4 6 (-123794306852361) true = box36647_10_gram85_right := by decide +kernel

private def box36647_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram85_left.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062605254615021a1652165819461949164))).map Grid.toRows)
private def box36647_10_gram86_run0 : Option (Grid 11) := box36647_10_gram86_run0Rows.map Grid.ofRows
private theorem box36647_10_gram86_run0_eq : (box36647_10_gram85_left.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062605254615021a1652165819461949164)) = box36647_10_gram86_run0 := by decide +kernel

private def box36647_10_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram86_run0.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062))).map Grid.toRows)
private def box36647_10_gram86_run8 : Option (Grid 11) := box36647_10_gram86_run8Rows.map Grid.ofRows
private theorem box36647_10_gram86_run8_eq : (box36647_10_gram86_run0.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062)) = box36647_10_gram86_run8 := by decide +kernel

private def box36647_10_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram86_run8.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286))).map Grid.toRows)
private def box36647_10_gram86_run16 : Option (Grid 11) := box36647_10_gram86_run16Rows.map Grid.ofRows
private theorem box36647_10_gram86_run16_eq : (box36647_10_gram86_run8.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286)) = box36647_10_gram86_run16 := by decide +kernel

private def box36647_10_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram86_run16.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a1))).map Grid.toRows)
private def box36647_10_gram86_run24 : Option (Grid 11) := box36647_10_gram86_run24Rows.map Grid.ofRows
private theorem box36647_10_gram86_run24_eq : (box36647_10_gram86_run16.bind (run row36647Orientation.signs 8 0x7496765472547692a06260a17496765472547692a06274967654725460a1)) = box36647_10_gram86_run24 := by decide +kernel

private def box36647_10_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram86_run24.bind (run row36647Orientation.signs 7 0x7496765472547692a06260a17496))).map Grid.toRows)
private def box36647_10_gram86_run32 : Option (Grid 11) := box36647_10_gram86_run32Rows.map Grid.ofRows
private theorem box36647_10_gram86_run32_eq : (box36647_10_gram86_run24.bind (run row36647Orientation.signs 7 0x7496765472547692a06260a17496)) = box36647_10_gram86_run32 := by decide +kernel

private theorem box36647_10_gram86_run : box36647_10_gram85_left.bind (run row36647Orientation.signs 39 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062605254615021a1652165819461949164) = box36647_10_gram86_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062605254615021a1652165819461949164 box36647_10_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062 box36647_10_gram86_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286 box36647_10_gram86_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x7496765472547692a06260a17496765472547692a06274967654725460a1 box36647_10_gram86_run24_eq (box36647_10_gram86_run32_eq))))

private def box36647_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram86_run32 0 0 4 5 (22848737421320) false).map Grid.toRows)
private def box36647_10_gram86_left : Option (Grid 11) := box36647_10_gram86_leftRows.map Grid.ofRows
private theorem box36647_10_gram86_left_eq : splitChild? row36647Orientation.signs box36647_10_gram86_run32 0 0 4 5 (22848737421320) false = box36647_10_gram86_left := by decide +kernel

private def box36647_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram86_run32 0 0 4 5 (22848737421320) true).map Grid.toRows)
private def box36647_10_gram86_right : Option (Grid 11) := box36647_10_gram86_rightRows.map Grid.ofRows
private theorem box36647_10_gram86_right_eq : splitChild? row36647Orientation.signs box36647_10_gram86_run32 0 0 4 5 (22848737421320) true = box36647_10_gram86_right := by decide +kernel

private def box36647_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram86_left.bind (run row36647Orientation.signs 8 0x52105097708380738092874290417496928682a542659564856476544051))).map Grid.toRows)
private def box36647_10_gram87_run0 : Option (Grid 11) := box36647_10_gram87_run0Rows.map Grid.ofRows
private theorem box36647_10_gram87_run0_eq : (box36647_10_gram86_left.bind (run row36647Orientation.signs 8 0x52105097708380738092874290417496928682a542659564856476544051)) = box36647_10_gram87_run0 := by decide +kernel

private def box36647_10_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram87_run0.bind (run row36647Orientation.signs 7 0x5210509770838073809287429041))).map Grid.toRows)
private def box36647_10_gram87_run8 : Option (Grid 11) := box36647_10_gram87_run8Rows.map Grid.ofRows
private theorem box36647_10_gram87_run8_eq : (box36647_10_gram87_run0.bind (run row36647Orientation.signs 7 0x5210509770838073809287429041)) = box36647_10_gram87_run8 := by decide +kernel

private theorem box36647_10_gram87_run : box36647_10_gram86_left.bind (run row36647Orientation.signs 15 0x52105097708380738092874290417496928682a542659564856476544051) = box36647_10_gram87_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x52105097708380738092874290417496928682a542659564856476544051 box36647_10_gram87_run0_eq (box36647_10_gram87_run8_eq)

def box36647_10_gram87 : Tree 11 := .close 15 0x52105097708380738092874290417496928682a542659564856476544051
private theorem box36647_10_gram87_checked : box36647_10_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram87_run (by decide +kernel)

private def box36647_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram86_right.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a1652165957495649264765472547154615482737692a062874260a14251))).map Grid.toRows)
private def box36647_10_gram88_run0 : Option (Grid 11) := box36647_10_gram88_run0Rows.map Grid.ofRows
private theorem box36647_10_gram88_run0_eq : (box36647_10_gram86_right.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a1652165957495649264765472547154615482737692a062874260a14251)) = box36647_10_gram88_run0 := by decide +kernel

private def box36647_10_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram88_run0.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a165216595749564926476547254))).map Grid.toRows)
private def box36647_10_gram88_run8 : Option (Grid 11) := box36647_10_gram88_run8Rows.map Grid.ofRows
private theorem box36647_10_gram88_run8_eq : (box36647_10_gram88_run0.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a165216595749564926476547254)) = box36647_10_gram88_run8 := by decide +kernel

private def box36647_10_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram88_run8.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a465))).map Grid.toRows)
private def box36647_10_gram88_run16 : Option (Grid 11) := box36647_10_gram88_run16Rows.map Grid.ofRows
private theorem box36647_10_gram88_run16_eq : (box36647_10_gram88_run8.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a465)) = box36647_10_gram88_run16 := by decide +kernel

private def box36647_10_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram88_run16.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461))).map Grid.toRows)
private def box36647_10_gram88_run24 : Option (Grid 11) := box36647_10_gram88_run24Rows.map Grid.ofRows
private theorem box36647_10_gram88_run24_eq : (box36647_10_gram88_run16.bind (run row36647Orientation.signs 8 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461)) = box36647_10_gram88_run24 := by decide +kernel

private def box36647_10_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram88_run24.bind (run row36647Orientation.signs 7 0x50a8a098a96498648073a062a452))).map Grid.toRows)
private def box36647_10_gram88_run32 : Option (Grid 11) := box36647_10_gram88_run32Rows.map Grid.ofRows
private theorem box36647_10_gram88_run32_eq : (box36647_10_gram88_run24.bind (run row36647Orientation.signs 7 0x50a8a098a96498648073a062a452)) = box36647_10_gram88_run32 := by decide +kernel

private theorem box36647_10_gram88_run : box36647_10_gram86_right.bind (run row36647Orientation.signs 39 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a1652165957495649264765472547154615482737692a062874260a14251) = box36647_10_gram88_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a1652165957495649264765472547154615482737692a062874260a14251 box36647_10_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a165216595749564926476547254 box36647_10_gram88_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a465 box36647_10_gram88_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461 box36647_10_gram88_run24_eq (box36647_10_gram88_run32_eq))))

def box36647_10_gram88 : Tree 11 := .close 39 0x50a8a098a96498648073a062a4526052874286a190a170a160a185615461502182a980a9749671a5a965a765a4654265a1652165957495649264765472547154615482737692a062874260a14251
private theorem box36647_10_gram88_checked : box36647_10_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram86_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram88_run (by decide +kernel)

def box36647_10_gram86 : Tree 11 := .split 39 0x7496765472547692a06260a17496765472547692a06274967654725460a17496765476927492a06260a190419286986486a1405182a5426585648164a062605254615021a1652165819461949164 4 5 (22848737421320) box36647_10_gram87 box36647_10_gram88
private theorem box36647_10_gram86_checked : box36647_10_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram86_run box36647_10_gram86_left_eq box36647_10_gram86_right_eq box36647_10_gram87_checked box36647_10_gram88_checked

private def box36647_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram85_right.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a16521656194986495648564916481648154a06260525021))).map Grid.toRows)
private def box36647_10_gram89_run0 : Option (Grid 11) := box36647_10_gram89_run0Rows.map Grid.ofRows
private theorem box36647_10_gram89_run0_eq : (box36647_10_gram85_right.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a16521656194986495648564916481648154a06260525021)) = box36647_10_gram89_run0 := by decide +kernel

private def box36647_10_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram89_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a165216561949864))).map Grid.toRows)
private def box36647_10_gram89_run8 : Option (Grid 11) := box36647_10_gram89_run8Rows.map Grid.ofRows
private theorem box36647_10_gram89_run8_eq : (box36647_10_gram89_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a165216561949864)) = box36647_10_gram89_run8 := by decide +kernel

private def box36647_10_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram89_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864856470838792605286a180a150a154619251))).map Grid.toRows)
private def box36647_10_gram89_run16 : Option (Grid 11) := box36647_10_gram89_run16Rows.map Grid.ofRows
private theorem box36647_10_gram89_run16_eq : (box36647_10_gram89_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864856470838792605286a180a150a154619251)) = box36647_10_gram89_run16 := by decide +kernel

private def box36647_10_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram89_run16.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a5406598648564))).map Grid.toRows)
private def box36647_10_gram89_run24 : Option (Grid 11) := box36647_10_gram89_run24Rows.map Grid.ofRows
private theorem box36647_10_gram89_run24_eq : (box36647_10_gram89_run16.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a5406598648564)) = box36647_10_gram89_run24 := by decide +kernel

private def box36647_10_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram89_run24.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_10_gram89_run32 : Option (Grid 11) := box36647_10_gram89_run32Rows.map Grid.ofRows
private theorem box36647_10_gram89_run32_eq : (box36647_10_gram89_run24.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_10_gram89_run32 := by decide +kernel

private theorem box36647_10_gram89_run : box36647_10_gram85_right.bind (run row36647Orientation.signs 34 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a16521656194986495648564916481648154a06260525021) = box36647_10_gram89_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a16521656194986495648564916481648154a06260525021 box36647_10_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a165216561949864 box36647_10_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x80738792809270929041928682a540659864856470838792605286a180a150a154619251 box36647_10_gram89_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x80738792809270929041928682a5406598648564 box36647_10_gram89_run24_eq (box36647_10_gram89_run32_eq))))

def box36647_10_gram89 : Tree 11 := .close 34 0x80738792809270929041928682a540659864856470838792605286a180a150a15461925160518021502182a5a16521656194986495648564916481648154a06260525021
private theorem box36647_10_gram89_checked : box36647_10_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram89_run (by decide +kernel)

def box36647_10_gram85 : Tree 11 := .split 17 0x86a5856465a286a5a2652165856465a286a5a2656194915465a261a5a26595648564 4 6 (-123794306852361) box36647_10_gram86 box36647_10_gram89
private theorem box36647_10_gram85_checked : box36647_10_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram85_run box36647_10_gram85_left_eq box36647_10_gram85_right_eq box36647_10_gram86_checked box36647_10_gram89_checked

private def box36647_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram84_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_10_gram90_run0 : Option (Grid 11) := box36647_10_gram90_run0Rows.map Grid.ofRows
private theorem box36647_10_gram90_run0_eq : (box36647_10_gram84_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_10_gram90_run0 := by decide +kernel

private theorem box36647_10_gram90_run : box36647_10_gram84_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_10_gram90_run0 :=
  box36647_10_gram90_run0_eq

private def box36647_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram90_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram90_left : Option (Grid 11) := box36647_10_gram90_leftRows.map Grid.ofRows
private theorem box36647_10_gram90_left_eq : splitChild? row36647Orientation.signs box36647_10_gram90_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram90_left := by decide +kernel

private def box36647_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram90_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram90_right : Option (Grid 11) := box36647_10_gram90_rightRows.map Grid.ofRows
private theorem box36647_10_gram90_right_eq : splitChild? row36647Orientation.signs box36647_10_gram90_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram90_right := by decide +kernel

private def box36647_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram90_left.bind (run row36647Orientation.signs 8 0x3210312021a68194619491649154619498649564))).map Grid.toRows)
private def box36647_10_gram91_run0 : Option (Grid 11) := box36647_10_gram91_run0Rows.map Grid.ofRows
private theorem box36647_10_gram91_run0_eq : (box36647_10_gram90_left.bind (run row36647Orientation.signs 8 0x3210312021a68194619491649154619498649564)) = box36647_10_gram91_run0 := by decide +kernel

private def box36647_10_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram91_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_10_gram91_run8 : Option (Grid 11) := box36647_10_gram91_run8Rows.map Grid.ofRows
private theorem box36647_10_gram91_run8_eq : (box36647_10_gram91_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_10_gram91_run8 := by decide +kernel

private theorem box36647_10_gram91_run : box36647_10_gram90_left.bind (run row36647Orientation.signs 10 0x3210312021a68194619491649154619498649564) = box36647_10_gram91_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x3210312021a68194619491649154619498649564 box36647_10_gram91_run0_eq (box36647_10_gram91_run8_eq)

private def box36647_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram91_run8 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram91_left : Option (Grid 11) := box36647_10_gram91_leftRows.map Grid.ofRows
private theorem box36647_10_gram91_left_eq : splitChild? row36647Orientation.signs box36647_10_gram91_run8 0 0 5 6 (73693011649733) false = box36647_10_gram91_left := by decide +kernel

private def box36647_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram91_run8 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram91_right : Option (Grid 11) := box36647_10_gram91_rightRows.map Grid.ofRows
private theorem box36647_10_gram91_right_eq : splitChild? row36647Orientation.signs box36647_10_gram91_run8 0 0 5 6 (73693011649733) true = box36647_10_gram91_right := by decide +kernel

private def box36647_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram91_left.bind (run row36647Orientation.signs 8 0x9864a45286a1502186a5426521658194856491646152))).map Grid.toRows)
private def box36647_10_gram92_run0 : Option (Grid 11) := box36647_10_gram92_run0Rows.map Grid.ofRows
private theorem box36647_10_gram92_run0_eq : (box36647_10_gram91_left.bind (run row36647Orientation.signs 8 0x9864a45286a1502186a5426521658194856491646152)) = box36647_10_gram92_run0 := by decide +kernel

private def box36647_10_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram92_run0.bind (run row36647Orientation.signs 3 0x9864a45286a1))).map Grid.toRows)
private def box36647_10_gram92_run8 : Option (Grid 11) := box36647_10_gram92_run8Rows.map Grid.ofRows
private theorem box36647_10_gram92_run8_eq : (box36647_10_gram92_run0.bind (run row36647Orientation.signs 3 0x9864a45286a1)) = box36647_10_gram92_run8 := by decide +kernel

private theorem box36647_10_gram92_run : box36647_10_gram91_left.bind (run row36647Orientation.signs 11 0x9864a45286a1502186a5426521658194856491646152) = box36647_10_gram92_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x9864a45286a1502186a5426521658194856491646152 box36647_10_gram92_run0_eq (box36647_10_gram92_run8_eq)

private def box36647_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram92_run8 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram92_left : Option (Grid 11) := box36647_10_gram92_leftRows.map Grid.ofRows
private theorem box36647_10_gram92_left_eq : splitChild? row36647Orientation.signs box36647_10_gram92_run8 0 0 4 5 (23591716447107) false = box36647_10_gram92_left := by decide +kernel

private def box36647_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram92_run8 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram92_right : Option (Grid 11) := box36647_10_gram92_rightRows.map Grid.ofRows
private theorem box36647_10_gram92_right_eq : splitChild? row36647Orientation.signs box36647_10_gram92_run8 0 0 4 5 (23591716447107) true = box36647_10_gram92_right := by decide +kernel

private def box36647_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram92_left.bind (run row36647Orientation.signs 8 0x749676547254749676547496765474967654749676547692749676549254904182a5749542659564856440519541))).map Grid.toRows)
private def box36647_10_gram93_run0 : Option (Grid 11) := box36647_10_gram93_run0Rows.map Grid.ofRows
private theorem box36647_10_gram93_run0_eq : (box36647_10_gram92_left.bind (run row36647Orientation.signs 8 0x749676547254749676547496765474967654749676547692749676549254904182a5749542659564856440519541)) = box36647_10_gram93_run0 := by decide +kernel

private def box36647_10_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram93_run0.bind (run row36647Orientation.signs 8 0x749676547254749676547496765474967654749676547692749676549254))).map Grid.toRows)
private def box36647_10_gram93_run8 : Option (Grid 11) := box36647_10_gram93_run8Rows.map Grid.ofRows
private theorem box36647_10_gram93_run8_eq : (box36647_10_gram93_run0.bind (run row36647Orientation.signs 8 0x749676547254749676547496765474967654749676547692749676549254)) = box36647_10_gram93_run8 := by decide +kernel

private def box36647_10_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram93_run8.bind (run row36647Orientation.signs 7 0x7496765472547496765474967654))).map Grid.toRows)
private def box36647_10_gram93_run16 : Option (Grid 11) := box36647_10_gram93_run16Rows.map Grid.ofRows
private theorem box36647_10_gram93_run16_eq : (box36647_10_gram93_run8.bind (run row36647Orientation.signs 7 0x7496765472547496765474967654)) = box36647_10_gram93_run16 := by decide +kernel

private theorem box36647_10_gram93_run : box36647_10_gram92_left.bind (run row36647Orientation.signs 23 0x749676547254749676547496765474967654749676547692749676549254904182a5749542659564856440519541) = box36647_10_gram93_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x749676547254749676547496765474967654749676547692749676549254904182a5749542659564856440519541 box36647_10_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x749676547254749676547496765474967654749676547692749676549254 box36647_10_gram93_run8_eq (box36647_10_gram93_run16_eq))

private def box36647_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram93_run16 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram93_left : Option (Grid 11) := box36647_10_gram93_leftRows.map Grid.ofRows
private theorem box36647_10_gram93_left_eq : splitChild? row36647Orientation.signs box36647_10_gram93_run16 0 0 4 5 (11066392646450) false = box36647_10_gram93_left := by decide +kernel

private def box36647_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram93_run16 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram93_right : Option (Grid 11) := box36647_10_gram93_rightRows.map Grid.ofRows
private theorem box36647_10_gram93_right_eq : splitChild? row36647Orientation.signs box36647_10_gram93_run16 0 0 4 5 (11066392646450) true = box36647_10_gram93_right := by decide +kernel

private def box36647_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram93_left.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a542659564856476549254725476924051))).map Grid.toRows)
private def box36647_10_gram94_run0 : Option (Grid 11) := box36647_10_gram94_run0Rows.map Grid.ofRows
private theorem box36647_10_gram94_run0_eq : (box36647_10_gram93_left.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a542659564856476549254725476924051)) = box36647_10_gram94_run0 := by decide +kernel

private def box36647_10_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram94_run0.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a5))).map Grid.toRows)
private def box36647_10_gram94_run8 : Option (Grid 11) := box36647_10_gram94_run8Rows.map Grid.ofRows
private theorem box36647_10_gram94_run8_eq : (box36647_10_gram94_run0.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a5)) = box36647_10_gram94_run8 := by decide +kernel

private def box36647_10_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram94_run8.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496))).map Grid.toRows)
private def box36647_10_gram94_run16 : Option (Grid 11) := box36647_10_gram94_run16Rows.map Grid.ofRows
private theorem box36647_10_gram94_run16_eq : (box36647_10_gram94_run8.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496)) = box36647_10_gram94_run16 := by decide +kernel

private def box36647_10_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram94_run16.bind (run row36647Orientation.signs 8 0x9075708380738092906250628742605192704270509774969286725470838273769280929072874274969286765472547083827376928092874274969864))).map Grid.toRows)
private def box36647_10_gram94_run24 : Option (Grid 11) := box36647_10_gram94_run24Rows.map Grid.ofRows
private theorem box36647_10_gram94_run24_eq : (box36647_10_gram94_run16.bind (run row36647Orientation.signs 8 0x9075708380738092906250628742605192704270509774969286725470838273769280929072874274969286765472547083827376928092874274969864)) = box36647_10_gram94_run24 := by decide +kernel

private def box36647_10_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram94_run24.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654))).map Grid.toRows)
private def box36647_10_gram94_run32 : Option (Grid 11) := box36647_10_gram94_run32Rows.map Grid.ofRows
private theorem box36647_10_gram94_run32_eq : (box36647_10_gram94_run24.bind (run row36647Orientation.signs 8 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654)) = box36647_10_gram94_run32 := by decide +kernel

private def box36647_10_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram94_run32.bind (run row36647Orientation.signs 8 0x907570838073809290625062874260519270427050977496928672547083))).map Grid.toRows)
private def box36647_10_gram94_run40 : Option (Grid 11) := box36647_10_gram94_run40Rows.map Grid.ofRows
private theorem box36647_10_gram94_run40_eq : (box36647_10_gram94_run32.bind (run row36647Orientation.signs 8 0x907570838073809290625062874260519270427050977496928672547083)) = box36647_10_gram94_run40 := by decide +kernel

private def box36647_10_gram94_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram94_run40.bind (run row36647Orientation.signs 7 0x9075708380738092906250628742))).map Grid.toRows)
private def box36647_10_gram94_run48 : Option (Grid 11) := box36647_10_gram94_run48Rows.map Grid.ofRows
private theorem box36647_10_gram94_run48_eq : (box36647_10_gram94_run40.bind (run row36647Orientation.signs 7 0x9075708380738092906250628742)) = box36647_10_gram94_run48 := by decide +kernel

private theorem box36647_10_gram94_run : box36647_10_gram93_left.bind (run row36647Orientation.signs 55 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a542659564856476549254725476924051) = box36647_10_gram94_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a542659564856476549254725476924051 box36647_10_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a5 box36647_10_gram94_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496 box36647_10_gram94_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x9075708380738092906250628742605192704270509774969286725470838273769280929072874274969286765472547083827376928092874274969864 box36647_10_gram94_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654 box36647_10_gram94_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x907570838073809290625062874260519270427050977496928672547083 box36647_10_gram94_run40_eq (box36647_10_gram94_run48_eq))))))

def box36647_10_gram94 : Tree 11 := .close 55 0x90757083807380929062506287426051927042705097749692867254708382737692809290728742749692867654725470838273769280928742749698647654725482737692874286a190417496765492547254915481547692749682a542659564856476549254725476924051
private theorem box36647_10_gram94_checked : box36647_10_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram94_run (by decide +kernel)

private def box36647_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram93_right.bind (run row36647Orientation.signs 8 0x205121705097715470838073749280929072874290417254708382737492809287424051502174969264925472542154827376927496426595647654725487424251))).map Grid.toRows)
private def box36647_10_gram95_run0 : Option (Grid 11) := box36647_10_gram95_run0Rows.map Grid.ofRows
private theorem box36647_10_gram95_run0_eq : (box36647_10_gram93_right.bind (run row36647Orientation.signs 8 0x205121705097715470838073749280929072874290417254708382737492809287424051502174969264925472542154827376927496426595647654725487424251)) = box36647_10_gram95_run0 := by decide +kernel

private def box36647_10_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram95_run0.bind (run row36647Orientation.signs 8 0x2051217050977154708380737492809290728742904172547083827374928092874240515021749692649254725421548273))).map Grid.toRows)
private def box36647_10_gram95_run8 : Option (Grid 11) := box36647_10_gram95_run8Rows.map Grid.ofRows
private theorem box36647_10_gram95_run8_eq : (box36647_10_gram95_run0.bind (run row36647Orientation.signs 8 0x2051217050977154708380737492809290728742904172547083827374928092874240515021749692649254725421548273)) = box36647_10_gram95_run8 := by decide +kernel

private def box36647_10_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram95_run8.bind (run row36647Orientation.signs 8 0x20512170509771547083807374928092907287429041725470838273749280928742))).map Grid.toRows)
private def box36647_10_gram95_run16 : Option (Grid 11) := box36647_10_gram95_run16Rows.map Grid.ofRows
private theorem box36647_10_gram95_run16_eq : (box36647_10_gram95_run8.bind (run row36647Orientation.signs 8 0x20512170509771547083807374928092907287429041725470838273749280928742)) = box36647_10_gram95_run16 := by decide +kernel

private def box36647_10_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram95_run16.bind (run row36647Orientation.signs 8 0x205121705097715470838073749280929072))).map Grid.toRows)
private def box36647_10_gram95_run24 : Option (Grid 11) := box36647_10_gram95_run24Rows.map Grid.ofRows
private theorem box36647_10_gram95_run24_eq : (box36647_10_gram95_run16.bind (run row36647Orientation.signs 8 0x205121705097715470838073749280929072)) = box36647_10_gram95_run24 := by decide +kernel

private def box36647_10_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram95_run24.bind (run row36647Orientation.signs 1 0x2051))).map Grid.toRows)
private def box36647_10_gram95_run32 : Option (Grid 11) := box36647_10_gram95_run32Rows.map Grid.ofRows
private theorem box36647_10_gram95_run32_eq : (box36647_10_gram95_run24.bind (run row36647Orientation.signs 1 0x2051)) = box36647_10_gram95_run32 := by decide +kernel

private theorem box36647_10_gram95_run : box36647_10_gram93_right.bind (run row36647Orientation.signs 33 0x205121705097715470838073749280929072874290417254708382737492809287424051502174969264925472542154827376927496426595647654725487424251) = box36647_10_gram95_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x205121705097715470838073749280929072874290417254708382737492809287424051502174969264925472542154827376927496426595647654725487424251 box36647_10_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x2051217050977154708380737492809290728742904172547083827374928092874240515021749692649254725421548273 box36647_10_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x20512170509771547083807374928092907287429041725470838273749280928742 box36647_10_gram95_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x205121705097715470838073749280929072 box36647_10_gram95_run24_eq (box36647_10_gram95_run32_eq))))

def box36647_10_gram95 : Tree 11 := .close 33 0x205121705097715470838073749280929072874290417254708382737492809287424051502174969264925472542154827376927496426595647654725487424251
private theorem box36647_10_gram95_checked : box36647_10_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram95_run (by decide +kernel)

def box36647_10_gram93 : Tree 11 := .split 23 0x749676547254749676547496765474967654749676547692749676549254904182a5749542659564856440519541 4 5 (11066392646450) box36647_10_gram94 box36647_10_gram95
private theorem box36647_10_gram93_checked : box36647_10_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram93_run box36647_10_gram93_left_eq box36647_10_gram93_right_eq box36647_10_gram94_checked box36647_10_gram95_checked

private def box36647_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram92_right.bind (run row36647Orientation.signs 8 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a4614051502192648164426521659254615442519541))).map Grid.toRows)
private def box36647_10_gram96_run0 : Option (Grid 11) := box36647_10_gram96_run0Rows.map Grid.ofRows
private theorem box36647_10_gram96_run0_eq : (box36647_10_gram92_right.bind (run row36647Orientation.signs 8 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a4614051502192648164426521659254615442519541)) = box36647_10_gram96_run0 := by decide +kernel

private def box36647_10_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram96_run0.bind (run row36647Orientation.signs 8 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a46140515021))).map Grid.toRows)
private def box36647_10_gram96_run8 : Option (Grid 11) := box36647_10_gram96_run8Rows.map Grid.ofRows
private theorem box36647_10_gram96_run8_eq : (box36647_10_gram96_run0.bind (run row36647Orientation.signs 8 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a46140515021)) = box36647_10_gram96_run8 := by decide +kernel

private def box36647_10_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram96_run8.bind (run row36647Orientation.signs 8 0x723131203210317663843274725471547692749263724372764286a13270))).map Grid.toRows)
private def box36647_10_gram96_run16 : Option (Grid 11) := box36647_10_gram96_run16Rows.map Grid.ofRows
private theorem box36647_10_gram96_run16_eq : (box36647_10_gram96_run8.bind (run row36647Orientation.signs 8 0x723131203210317663843274725471547692749263724372764286a13270)) = box36647_10_gram96_run16 := by decide +kernel

private def box36647_10_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram96_run16.bind (run row36647Orientation.signs 7 0x7231312032103176638432747254))).map Grid.toRows)
private def box36647_10_gram96_run24 : Option (Grid 11) := box36647_10_gram96_run24Rows.map Grid.ofRows
private theorem box36647_10_gram96_run24_eq : (box36647_10_gram96_run16.bind (run row36647Orientation.signs 7 0x7231312032103176638432747254)) = box36647_10_gram96_run24 := by decide +kernel

private theorem box36647_10_gram96_run : box36647_10_gram92_right.bind (run row36647Orientation.signs 31 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a4614051502192648164426521659254615442519541) = box36647_10_gram96_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a4614051502192648164426521659254615442519541 box36647_10_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a46140515021 box36647_10_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x723131203210317663843274725471547692749263724372764286a13270 box36647_10_gram96_run16_eq (box36647_10_gram96_run24_eq)))

def box36647_10_gram96 : Tree 11 := .close 31 0x723131203210317663843274725471547692749263724372764286a1327043a87254705476927492a4614051502192648164426521659254615442519541
private theorem box36647_10_gram96_checked : box36647_10_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram96_run (by decide +kernel)

def box36647_10_gram92 : Tree 11 := .split 11 0x9864a45286a1502186a5426521658194856491646152 4 5 (23591716447107) box36647_10_gram93 box36647_10_gram96
private theorem box36647_10_gram92_checked : box36647_10_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram92_run box36647_10_gram92_left_eq box36647_10_gram92_right_eq box36647_10_gram93_checked box36647_10_gram96_checked

private def box36647_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram91_right.bind (run row36647Orientation.signs 5 0x605286a1502181646152))).map Grid.toRows)
private def box36647_10_gram97_run0 : Option (Grid 11) := box36647_10_gram97_run0Rows.map Grid.ofRows
private theorem box36647_10_gram97_run0_eq : (box36647_10_gram91_right.bind (run row36647Orientation.signs 5 0x605286a1502181646152)) = box36647_10_gram97_run0 := by decide +kernel

private theorem box36647_10_gram97_run : box36647_10_gram91_right.bind (run row36647Orientation.signs 5 0x605286a1502181646152) = box36647_10_gram97_run0 :=
  box36647_10_gram97_run0_eq

private def box36647_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram97_run0 0 0 4 5 (22750183343690) false).map Grid.toRows)
private def box36647_10_gram97_left : Option (Grid 11) := box36647_10_gram97_leftRows.map Grid.ofRows
private theorem box36647_10_gram97_left_eq : splitChild? row36647Orientation.signs box36647_10_gram97_run0 0 0 4 5 (22750183343690) false = box36647_10_gram97_left := by decide +kernel

private def box36647_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram97_run0 0 0 4 5 (22750183343690) true).map Grid.toRows)
private def box36647_10_gram97_right : Option (Grid 11) := box36647_10_gram97_rightRows.map Grid.ofRows
private theorem box36647_10_gram97_right_eq : splitChild? row36647Orientation.signs box36647_10_gram97_run0 0 0 4 5 (22750183343690) true = box36647_10_gram97_right := by decide +kernel

private def box36647_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram97_left.bind (run row36647Orientation.signs 2 0x60414051))).map Grid.toRows)
private def box36647_10_gram98_run0 : Option (Grid 11) := box36647_10_gram98_run0Rows.map Grid.ofRows
private theorem box36647_10_gram98_run0_eq : (box36647_10_gram97_left.bind (run row36647Orientation.signs 2 0x60414051)) = box36647_10_gram98_run0 := by decide +kernel

private theorem box36647_10_gram98_run : box36647_10_gram97_left.bind (run row36647Orientation.signs 2 0x60414051) = box36647_10_gram98_run0 :=
  box36647_10_gram98_run0_eq

private def box36647_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram98_run0 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram98_left : Option (Grid 11) := box36647_10_gram98_leftRows.map Grid.ofRows
private theorem box36647_10_gram98_left_eq : splitChild? row36647Orientation.signs box36647_10_gram98_run0 0 0 5 6 (86218335450390) false = box36647_10_gram98_left := by decide +kernel

private def box36647_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram98_run0 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram98_right : Option (Grid 11) := box36647_10_gram98_rightRows.map Grid.ofRows
private theorem box36647_10_gram98_right_eq : splitChild? row36647Orientation.signs box36647_10_gram98_run0 0 0 5 6 (86218335450390) true = box36647_10_gram98_right := by decide +kernel

private def box36647_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram98_left.bind (run row36647Orientation.signs 8 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a2654265a165216595648564916481646152))).map Grid.toRows)
private def box36647_10_gram99_run0 : Option (Grid 11) := box36647_10_gram99_run0Rows.map Grid.ofRows
private theorem box36647_10_gram99_run0_eq : (box36647_10_gram98_left.bind (run row36647Orientation.signs 8 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a2654265a165216595648564916481646152)) = box36647_10_gram99_run0 := by decide +kernel

private def box36647_10_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram99_run0.bind (run row36647Orientation.signs 8 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a265))).map Grid.toRows)
private def box36647_10_gram99_run8 : Option (Grid 11) := box36647_10_gram99_run8Rows.map Grid.ofRows
private theorem box36647_10_gram99_run8_eq : (box36647_10_gram99_run0.bind (run row36647Orientation.signs 8 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a265)) = box36647_10_gram99_run8 := by decide +kernel

private def box36647_10_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram99_run8.bind (run row36647Orientation.signs 8 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6))).map Grid.toRows)
private def box36647_10_gram99_run16 : Option (Grid 11) := box36647_10_gram99_run16Rows.map Grid.ofRows
private theorem box36647_10_gram99_run16_eq : (box36647_10_gram99_run8.bind (run row36647Orientation.signs 8 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6)) = box36647_10_gram99_run16 := by decide +kernel

private def box36647_10_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram99_run16.bind (run row36647Orientation.signs 8 0x70657083807370625062765160517690509780967083879280926052829071205097928690757083))).map Grid.toRows)
private def box36647_10_gram99_run24 : Option (Grid 11) := box36647_10_gram99_run24Rows.map Grid.ofRows
private theorem box36647_10_gram99_run24_eq : (box36647_10_gram99_run16.bind (run row36647Orientation.signs 8 0x70657083807370625062765160517690509780967083879280926052829071205097928690757083)) = box36647_10_gram99_run24 := by decide +kernel

private def box36647_10_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram99_run24.bind (run row36647Orientation.signs 8 0x706570838073706250627651605176905097809670838792))).map Grid.toRows)
private def box36647_10_gram99_run32 : Option (Grid 11) := box36647_10_gram99_run32Rows.map Grid.ofRows
private theorem box36647_10_gram99_run32_eq : (box36647_10_gram99_run24.bind (run row36647Orientation.signs 8 0x706570838073706250627651605176905097809670838792)) = box36647_10_gram99_run32 := by decide +kernel

private def box36647_10_gram99_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram99_run32.bind (run row36647Orientation.signs 4 0x7065708380737062))).map Grid.toRows)
private def box36647_10_gram99_run40 : Option (Grid 11) := box36647_10_gram99_run40Rows.map Grid.ofRows
private theorem box36647_10_gram99_run40_eq : (box36647_10_gram99_run32.bind (run row36647Orientation.signs 4 0x7065708380737062)) = box36647_10_gram99_run40 := by decide +kernel

private theorem box36647_10_gram99_run : box36647_10_gram98_left.bind (run row36647Orientation.signs 44 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a2654265a165216595648564916481646152) = box36647_10_gram99_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a2654265a165216595648564916481646152 box36647_10_gram99_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a265 box36647_10_gram99_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6 box36647_10_gram99_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x70657083807370625062765160517690509780967083879280926052829071205097928690757083 box36647_10_gram99_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x706570838073706250627651605176905097809670838792 box36647_10_gram99_run32_eq (box36647_10_gram99_run40_eq)))))

def box36647_10_gram99 : Tree 11 := .close 44 0x7065708380737062506276516051769050978096708387928092605282907120509792869075708387928092829080929041402182a992a6a964986486a14051502182a5a465a2654265a165216595648564916481646152
private theorem box36647_10_gram99_checked : box36647_10_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram99_run (by decide +kernel)

private def box36647_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram98_right.bind (run row36647Orientation.signs 8 0x904180614061605286a1a06150616041a465a265a165406591648164a0625062615260525061))).map Grid.toRows)
private def box36647_10_gram100_run0 : Option (Grid 11) := box36647_10_gram100_run0Rows.map Grid.ofRows
private theorem box36647_10_gram100_run0_eq : (box36647_10_gram98_right.bind (run row36647Orientation.signs 8 0x904180614061605286a1a06150616041a465a265a165406591648164a0625062615260525061)) = box36647_10_gram100_run0 := by decide +kernel

private def box36647_10_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram100_run0.bind (run row36647Orientation.signs 8 0x904180614061605286a1a06150616041a465a265a165))).map Grid.toRows)
private def box36647_10_gram100_run8 : Option (Grid 11) := box36647_10_gram100_run8Rows.map Grid.ofRows
private theorem box36647_10_gram100_run8_eq : (box36647_10_gram100_run0.bind (run row36647Orientation.signs 8 0x904180614061605286a1a06150616041a465a265a165)) = box36647_10_gram100_run8 := by decide +kernel

private def box36647_10_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram100_run8.bind (run row36647Orientation.signs 3 0x904180614061))).map Grid.toRows)
private def box36647_10_gram100_run16 : Option (Grid 11) := box36647_10_gram100_run16Rows.map Grid.ofRows
private theorem box36647_10_gram100_run16_eq : (box36647_10_gram100_run8.bind (run row36647Orientation.signs 3 0x904180614061)) = box36647_10_gram100_run16 := by decide +kernel

private theorem box36647_10_gram100_run : box36647_10_gram98_right.bind (run row36647Orientation.signs 19 0x904180614061605286a1a06150616041a465a265a165406591648164a0625062615260525061) = box36647_10_gram100_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x904180614061605286a1a06150616041a465a265a165406591648164a0625062615260525061 box36647_10_gram100_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x904180614061605286a1a06150616041a465a265a165 box36647_10_gram100_run8_eq (box36647_10_gram100_run16_eq))

private def box36647_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram100_run16 0 0 4 6 (-136319630653018) false).map Grid.toRows)
private def box36647_10_gram100_left : Option (Grid 11) := box36647_10_gram100_leftRows.map Grid.ofRows
private theorem box36647_10_gram100_left_eq : splitChild? row36647Orientation.signs box36647_10_gram100_run16 0 0 4 6 (-136319630653018) false = box36647_10_gram100_left := by decide +kernel

private def box36647_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram100_run16 0 0 4 6 (-136319630653018) true).map Grid.toRows)
private def box36647_10_gram100_right : Option (Grid 11) := box36647_10_gram100_rightRows.map Grid.ofRows
private theorem box36647_10_gram100_right_eq : splitChild? row36647Orientation.signs box36647_10_gram100_run16 0 0 4 6 (-136319630653018) true = box36647_10_gram100_right := by decide +kernel

private def box36647_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram100_left.bind (run row36647Orientation.signs 8 0x50977083807387928092506260a18290a09892a682a5a1656194a964986495648564))).map Grid.toRows)
private def box36647_10_gram101_run0 : Option (Grid 11) := box36647_10_gram101_run0Rows.map Grid.ofRows
private theorem box36647_10_gram101_run0_eq : (box36647_10_gram100_left.bind (run row36647Orientation.signs 8 0x50977083807387928092506260a18290a09892a682a5a1656194a964986495648564)) = box36647_10_gram101_run0 := by decide +kernel

private def box36647_10_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram101_run0.bind (run row36647Orientation.signs 8 0x50977083807387928092506260a18290a098))).map Grid.toRows)
private def box36647_10_gram101_run8 : Option (Grid 11) := box36647_10_gram101_run8Rows.map Grid.ofRows
private theorem box36647_10_gram101_run8_eq : (box36647_10_gram101_run0.bind (run row36647Orientation.signs 8 0x50977083807387928092506260a18290a098)) = box36647_10_gram101_run8 := by decide +kernel

private def box36647_10_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram101_run8.bind (run row36647Orientation.signs 1 0x5097))).map Grid.toRows)
private def box36647_10_gram101_run16 : Option (Grid 11) := box36647_10_gram101_run16Rows.map Grid.ofRows
private theorem box36647_10_gram101_run16_eq : (box36647_10_gram101_run8.bind (run row36647Orientation.signs 1 0x5097)) = box36647_10_gram101_run16 := by decide +kernel

private theorem box36647_10_gram101_run : box36647_10_gram100_left.bind (run row36647Orientation.signs 17 0x50977083807387928092506260a18290a09892a682a5a1656194a964986495648564) = box36647_10_gram101_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x50977083807387928092506260a18290a09892a682a5a1656194a964986495648564 box36647_10_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x50977083807387928092506260a18290a098 box36647_10_gram101_run8_eq (box36647_10_gram101_run16_eq))

def box36647_10_gram101 : Tree 11 := .close 17 0x50977083807387928092506260a18290a09892a682a5a1656194a964986495648564
private theorem box36647_10_gram101_checked : box36647_10_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram101_run (by decide +kernel)

private def box36647_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram100_right.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062904160418290421092a682a56194a964986485649164))).map Grid.toRows)
private def box36647_10_gram102_run0 : Option (Grid 11) := box36647_10_gram102_run0Rows.map Grid.ofRows
private theorem box36647_10_gram102_run0_eq : (box36647_10_gram100_right.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062904160418290421092a682a56194a964986485649164)) = box36647_10_gram102_run0 := by decide +kernel

private def box36647_10_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram102_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062904160418290))).map Grid.toRows)
private def box36647_10_gram102_run8 : Option (Grid 11) := box36647_10_gram102_run8Rows.map Grid.ofRows
private theorem box36647_10_gram102_run8_eq : (box36647_10_gram102_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062904160418290)) = box36647_10_gram102_run8 := by decide +kernel

private def box36647_10_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram102_run8.bind (run row36647Orientation.signs 3 0x705470838073))).map Grid.toRows)
private def box36647_10_gram102_run16 : Option (Grid 11) := box36647_10_gram102_run16Rows.map Grid.ofRows
private theorem box36647_10_gram102_run16_eq : (box36647_10_gram102_run8.bind (run row36647Orientation.signs 3 0x705470838073)) = box36647_10_gram102_run16 := by decide +kernel

private theorem box36647_10_gram102_run : box36647_10_gram100_right.bind (run row36647Orientation.signs 19 0x70547083807387927492809270925062904160418290421092a682a56194a964986485649164) = box36647_10_gram102_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x70547083807387927492809270925062904160418290421092a682a56194a964986485649164 box36647_10_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083807387927492809270925062904160418290 box36647_10_gram102_run8_eq (box36647_10_gram102_run16_eq))

def box36647_10_gram102 : Tree 11 := .close 19 0x70547083807387927492809270925062904160418290421092a682a56194a964986485649164
private theorem box36647_10_gram102_checked : box36647_10_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram102_run (by decide +kernel)

def box36647_10_gram100 : Tree 11 := .split 19 0x904180614061605286a1a06150616041a465a265a165406591648164a0625062615260525061 4 6 (-136319630653018) box36647_10_gram101 box36647_10_gram102
private theorem box36647_10_gram100_checked : box36647_10_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram98_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram100_run box36647_10_gram100_left_eq box36647_10_gram100_right_eq box36647_10_gram101_checked box36647_10_gram102_checked

def box36647_10_gram98 : Tree 11 := .split 2 0x60414051 5 6 (86218335450390) box36647_10_gram99 box36647_10_gram100
private theorem box36647_10_gram98_checked : box36647_10_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram98_run box36647_10_gram98_left_eq box36647_10_gram98_right_eq box36647_10_gram99_checked box36647_10_gram100_checked

private def box36647_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram97_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_10_gram103_run0 : Option (Grid 11) := box36647_10_gram103_run0Rows.map Grid.ofRows
private theorem box36647_10_gram103_run0_eq : (box36647_10_gram97_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_10_gram103_run0 := by decide +kernel

private theorem box36647_10_gram103_run : box36647_10_gram97_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_10_gram103_run0 :=
  box36647_10_gram103_run0_eq

def box36647_10_gram103 : Tree 11 := .close 1 0x6541
private theorem box36647_10_gram103_checked : box36647_10_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram97_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram103_run (by decide +kernel)

def box36647_10_gram97 : Tree 11 := .split 5 0x605286a1502181646152 4 5 (22750183343690) box36647_10_gram98 box36647_10_gram103
private theorem box36647_10_gram97_checked : box36647_10_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram97_run box36647_10_gram97_left_eq box36647_10_gram97_right_eq box36647_10_gram98_checked box36647_10_gram103_checked

def box36647_10_gram91 : Tree 11 := .split 10 0x3210312021a68194619491649154619498649564 5 6 (73693011649733) box36647_10_gram92 box36647_10_gram97
private theorem box36647_10_gram91_checked : box36647_10_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram90_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram91_run box36647_10_gram91_left_eq box36647_10_gram91_right_eq box36647_10_gram92_checked box36647_10_gram97_checked

private def box36647_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram90_right.bind (run row36647Orientation.signs 8 0x32103120986486a1816486a181644051502121a68194619491649154619498649564))).map Grid.toRows)
private def box36647_10_gram104_run0 : Option (Grid 11) := box36647_10_gram104_run0Rows.map Grid.ofRows
private theorem box36647_10_gram104_run0_eq : (box36647_10_gram90_right.bind (run row36647Orientation.signs 8 0x32103120986486a1816486a181644051502121a68194619491649154619498649564)) = box36647_10_gram104_run0 := by decide +kernel

private def box36647_10_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram104_run0.bind (run row36647Orientation.signs 8 0x32103120986486a1816486a1816440515021))).map Grid.toRows)
private def box36647_10_gram104_run8 : Option (Grid 11) := box36647_10_gram104_run8Rows.map Grid.ofRows
private theorem box36647_10_gram104_run8_eq : (box36647_10_gram104_run0.bind (run row36647Orientation.signs 8 0x32103120986486a1816486a1816440515021)) = box36647_10_gram104_run8 := by decide +kernel

private def box36647_10_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram104_run8.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_10_gram104_run16 : Option (Grid 11) := box36647_10_gram104_run16Rows.map Grid.ofRows
private theorem box36647_10_gram104_run16_eq : (box36647_10_gram104_run8.bind (run row36647Orientation.signs 1 0x3210)) = box36647_10_gram104_run16 := by decide +kernel

private theorem box36647_10_gram104_run : box36647_10_gram90_right.bind (run row36647Orientation.signs 17 0x32103120986486a1816486a181644051502121a68194619491649154619498649564) = box36647_10_gram104_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x32103120986486a1816486a181644051502121a68194619491649154619498649564 box36647_10_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x32103120986486a1816486a1816440515021 box36647_10_gram104_run8_eq (box36647_10_gram104_run16_eq))

private def box36647_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram104_run16 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram104_left : Option (Grid 11) := box36647_10_gram104_leftRows.map Grid.ofRows
private theorem box36647_10_gram104_left_eq : splitChild? row36647Orientation.signs box36647_10_gram104_run16 0 0 5 6 (73693011649733) false = box36647_10_gram104_left := by decide +kernel

private def box36647_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram104_run16 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram104_right : Option (Grid 11) := box36647_10_gram104_rightRows.map Grid.ofRows
private theorem box36647_10_gram104_right_eq : splitChild? row36647Orientation.signs box36647_10_gram104_run16 0 0 5 6 (73693011649733) true = box36647_10_gram104_right := by decide +kernel

private def box36647_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram104_left.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a1856154614251405190415021928682a5a265216591648164615285615461))).map Grid.toRows)
private def box36647_10_gram105_run0 : Option (Grid 11) := box36647_10_gram105_run0Rows.map Grid.ofRows
private theorem box36647_10_gram105_run0_eq : (box36647_10_gram104_left.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a1856154614251405190415021928682a5a265216591648164615285615461)) = box36647_10_gram105_run0 := by decide +kernel

private def box36647_10_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a18561546142514051904150219286))).map Grid.toRows)
private def box36647_10_gram105_run8 : Option (Grid 11) := box36647_10_gram105_run8Rows.map Grid.ofRows
private theorem box36647_10_gram105_run8_eq : (box36647_10_gram105_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a18561546142514051904150219286)) = box36647_10_gram105_run8 := by decide +kernel

private def box36647_10_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a5426598649564765470838792769274928092))).map Grid.toRows)
private def box36647_10_gram105_run16 : Option (Grid 11) := box36647_10_gram105_run16Rows.map Grid.ofRows
private theorem box36647_10_gram105_run16_eq : (box36647_10_gram105_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a5426598649564765470838792769274928092)) = box36647_10_gram105_run16 := by decide +kernel

private def box36647_10_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a54265))).map Grid.toRows)
private def box36647_10_gram105_run24 : Option (Grid 11) := box36647_10_gram105_run24Rows.map Grid.ofRows
private theorem box36647_10_gram105_run24_eq : (box36647_10_gram105_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a54265)) = box36647_10_gram105_run24 := by decide +kernel

private def box36647_10_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run24.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a59075507476547083827380738792769280926092))).map Grid.toRows)
private def box36647_10_gram105_run32 : Option (Grid 11) := box36647_10_gram105_run32Rows.map Grid.ofRows
private theorem box36647_10_gram105_run32_eq : (box36647_10_gram105_run24.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a59075507476547083827380738792769280926092)) = box36647_10_gram105_run32 := by decide +kernel

private def box36647_10_gram105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run32.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a590755074))).map Grid.toRows)
private def box36647_10_gram105_run40 : Option (Grid 11) := box36647_10_gram105_run40Rows.map Grid.ofRows
private theorem box36647_10_gram105_run40_eq : (box36647_10_gram105_run32.bind (run row36647Orientation.signs 8 0x70547083807387927492809270925062605190418290427050977496928682a590755074)) = box36647_10_gram105_run40 := by decide +kernel

private def box36647_10_gram105_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749280927092506260519041))).map Grid.toRows)
private def box36647_10_gram105_run48 : Option (Grid 11) := box36647_10_gram105_run48Rows.map Grid.ofRows
private theorem box36647_10_gram105_run48_eq : (box36647_10_gram105_run40.bind (run row36647Orientation.signs 8 0x7054708380738792749280927092506260519041)) = box36647_10_gram105_run48 := by decide +kernel

private def box36647_10_gram105_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram105_run48.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_10_gram105_run56 : Option (Grid 11) := box36647_10_gram105_run56Rows.map Grid.ofRows
private theorem box36647_10_gram105_run56_eq : (box36647_10_gram105_run48.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_10_gram105_run56 := by decide +kernel

private theorem box36647_10_gram105_run : box36647_10_gram104_left.bind (run row36647Orientation.signs 58 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a1856154614251405190415021928682a5a265216591648164615285615461) = box36647_10_gram105_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a1856154614251405190415021928682a5a265216591648164615285615461 box36647_10_gram105_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a18561546142514051904150219286 box36647_10_gram105_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a5426598649564765470838792769274928092 box36647_10_gram105_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a54265 box36647_10_gram105_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x70547083807387927492809270925062605190418290427050977496928682a59075507476547083827380738792769280926092 box36647_10_gram105_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083807387927492809270925062605190418290427050977496928682a590755074 box36647_10_gram105_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708380738792749280927092506260519041 box36647_10_gram105_run48_eq (box36647_10_gram105_run56_eq)))))))

def box36647_10_gram105 : Tree 11 := .close 58 0x70547083807387927492809270925062605190418290427050977496928682a5907550747654708382738073879276928092609290724072856190417496928682a542659864956476547083879276927492809286a1856154614251405190415021928682a5a265216591648164615285615461
private theorem box36647_10_gram105_checked : box36647_10_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram104_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram105_run (by decide +kernel)

private def box36647_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram104_right.bind (run row36647Orientation.signs 8 0x64959570708387928092506290416041928682a540659864605286a18561506160415021a26521659164816460546152))).map Grid.toRows)
private def box36647_10_gram106_run0 : Option (Grid 11) := box36647_10_gram106_run0Rows.map Grid.ofRows
private theorem box36647_10_gram106_run0_eq : (box36647_10_gram104_right.bind (run row36647Orientation.signs 8 0x64959570708387928092506290416041928682a540659864605286a18561506160415021a26521659164816460546152)) = box36647_10_gram106_run0 := by decide +kernel

private def box36647_10_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram106_run0.bind (run row36647Orientation.signs 8 0x64959570708387928092506290416041928682a540659864605286a185615061))).map Grid.toRows)
private def box36647_10_gram106_run8 : Option (Grid 11) := box36647_10_gram106_run8Rows.map Grid.ofRows
private theorem box36647_10_gram106_run8_eq : (box36647_10_gram106_run0.bind (run row36647Orientation.signs 8 0x64959570708387928092506290416041928682a540659864605286a185615061)) = box36647_10_gram106_run8 := by decide +kernel

private def box36647_10_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram106_run8.bind (run row36647Orientation.signs 8 0x64959570708387928092506290416041))).map Grid.toRows)
private def box36647_10_gram106_run16 : Option (Grid 11) := box36647_10_gram106_run16Rows.map Grid.ofRows
private theorem box36647_10_gram106_run16_eq : (box36647_10_gram106_run8.bind (run row36647Orientation.signs 8 0x64959570708387928092506290416041)) = box36647_10_gram106_run16 := by decide +kernel

private theorem box36647_10_gram106_run : box36647_10_gram104_right.bind (run row36647Orientation.signs 24 0x64959570708387928092506290416041928682a540659864605286a18561506160415021a26521659164816460546152) = box36647_10_gram106_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x64959570708387928092506290416041928682a540659864605286a18561506160415021a26521659164816460546152 box36647_10_gram106_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x64959570708387928092506290416041928682a540659864605286a185615061 box36647_10_gram106_run8_eq (box36647_10_gram106_run16_eq))

def box36647_10_gram106 : Tree 11 := .close 24 0x64959570708387928092506290416041928682a540659864605286a18561506160415021a26521659164816460546152
private theorem box36647_10_gram106_checked : box36647_10_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram106_run (by decide +kernel)

def box36647_10_gram104 : Tree 11 := .split 17 0x32103120986486a1816486a181644051502121a68194619491649154619498649564 5 6 (73693011649733) box36647_10_gram105 box36647_10_gram106
private theorem box36647_10_gram104_checked : box36647_10_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram90_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram104_run box36647_10_gram104_left_eq box36647_10_gram104_right_eq box36647_10_gram105_checked box36647_10_gram106_checked

def box36647_10_gram90 : Tree 11 := .split 2 0xa2656152 4 6 (-123794306852361) box36647_10_gram91 box36647_10_gram104
private theorem box36647_10_gram90_checked : box36647_10_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram90_run box36647_10_gram90_left_eq box36647_10_gram90_right_eq box36647_10_gram91_checked box36647_10_gram104_checked

def box36647_10_gram84 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (48642364048420) box36647_10_gram85 box36647_10_gram90
theorem box36647_10_gram84_checked : box36647_10_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram84_run box36647_10_gram84_left_eq box36647_10_gram84_right_eq box36647_10_gram85_checked box36647_10_gram90_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
